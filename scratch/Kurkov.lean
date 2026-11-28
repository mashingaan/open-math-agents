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

