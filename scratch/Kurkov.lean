import KurkovStatement
import Mathlib.RingTheory.PowerSeries.Derivative

namespace KurkovScratch

open PowerSeries

noncomputable def transport (g : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | n + 1 => (g * transport g n).derivativeFun

noncomputable def jets (A : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => A.derivativeFun
  | n + 1 => (jets A n).derivativeFun

/-- The chain rule transports the iterated derivatives to one row operator. -/
theorem jets_eq (A g : PowerSeries ℚ) (hA : A.constantCoeff = 0)
    (hODE : A.derivativeFun = g.subst A) (n : ℕ) :
    jets A n = (g * transport g n).subst A := by
  have hsub := HasSubst.of_constantCoeff_zero' hA
  induction n with
  | zero =>
    simpa [jets, transport] using hODE
  | succ n ih =>
    simp only [jets, transport]
    rw [ih]
    change derivative ℚ ((g * transport g n).subst A) =
      (g * derivative ℚ (g * transport g n)).subst A
    rw [derivative_subst hsub, subst_mul hsub]
    change (derivative ℚ (g * transport g n)).subst A * A.derivativeFun =
      g.subst A * (derivative ℚ (g * transport g n)).subst A
    rw [hODE, mul_comm]

end KurkovScratch


namespace KurkovRows

open PowerSeries
open OMA.S_oeis_a006351

noncomputable def rowsC (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (A379460 n k : ℚ)

noncomputable def differences (n : ℕ) : PowerSeries ℚ :=
  (1 - X) * rowsC n

theorem differences_step (n : ℕ) :
    differences (n + 1) = ((1 + X) * rowsC n).derivativeFun := by
  ext k
  change coeff k (differences (n + 1)) = coeff k (derivative ℚ ((1 + X) * rowsC n))
  rw [coeff_derivative]
  cases k with
  | zero =>
    simp [differences, rowsC, add_mul, sub_mul, coeff_succ_X_mul, A379460]
  | succ k =>
    simp only [differences, rowsC, add_mul, sub_mul, map_sub, map_add, one_mul,
      coeff_succ_X_mul, coeff_mk]
    push_cast [A379460]
    ring

noncomputable def kernel : PowerSeries ℚ := (1 + X) * rowsC 0

theorem differences_zero : differences 0 = 1 := by
  ext k
  cases k with
  | zero => simp [differences, rowsC, sub_mul, A379460]
  | succ k =>
    simp [differences, rowsC, sub_mul, coeff_succ_X_mul, coeff_one, A379460]

theorem kernel_mul_one_sub_X : kernel * (1 - X) = 1 + X := by
  calc
    kernel * (1 - X) = (1 + X) * differences 0 := by
      unfold kernel differences
      ring
    _ = 1 + X := by rw [differences_zero, mul_one]

theorem kernel_mul_differences (n : ℕ) :
    kernel * differences n = (1 + X) * rowsC n := by
  unfold differences
  rw [← mul_assoc, kernel_mul_one_sub_X]

end KurkovRows



namespace KurkovEGF

open PowerSeries
open OMA.S_oeis_a006351

noncomputable def egf : PowerSeries ℚ :=
  PowerSeries.mk fun k => (a k : ℚ) / (k.factorial : ℚ)

theorem egf_zero : egf.constantCoeff = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [egf, a]

theorem coeff_egf_derivative (n : ℕ) :
    coeff n (derivative ℚ egf) =
      (a (n + 1) : ℚ) / (n.factorial : ℚ) := by
  rw [coeff_derivative]
  simp only [egf, coeff_mk, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hs : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem choose_scaled (m k : ℕ) (hk : k ≤ m) :
    (m.choose k : ℚ) / (m.factorial : ℚ) =
      1 / ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) := by
  have hm : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero m)
  have h₁ : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have h₂ : ((m - k).factorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (m - k))
  have h : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
      (m.factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk)
  field_simp
  simpa [mul_assoc] using h

theorem egf_differential_equation :
    derivative ℚ egf = 1 + egf + egf * derivative ℚ egf := by
  ext n
  change coeff n (derivative ℚ egf) = coeff n (1 + egf + egf * derivative ℚ egf)
  cases n with
  | zero =>
    simp [coeff_egf_derivative, egf, a, coeff_mul]
  | succ m =>
    rw [map_add, map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
      coeff_egf_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
    rw [Finset.sum_range_succ']
    simp only [egf, coeff_mk, a.eq_1, Nat.cast_zero, zero_div, zero_mul, add_zero]
    change (a (m + 2) : ℚ) / ((m + 1).factorial : ℚ) =
      (a (m + 1) : ℚ) / ((m + 1).factorial : ℚ) + _
    rw [a.eq_3, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hle : i + 1 ≤ m + 1 := by simpa using Finset.mem_range.mp hi
    have hidx : m + 1 - (i + 1) + 1 = m + 1 - i := by omega
    simp only [Nat.cast_mul, coeff_egf_derivative, egf, coeff_mk, hidx]
    calc
      _ = (a (i + 1) : ℚ) * (a (m + 1 - i) : ℚ) *
          ((m + 1).choose (i + 1) / ((m + 1).factorial : ℚ)) := by ring
      _ = _ := by
        rw [choose_scaled _ _ hle]
        ring

end KurkovEGF

