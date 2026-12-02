import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Coeff

namespace Apery

/-- The equal-order coefficient comparison at a prime congruent to 3 modulo 4. -/
theorem square_products_cross_nonzero {p : ℕ} [Fact (Nat.Prime p)]
    (hp : p % 4 = 3) (a b c d u v : ZMod p)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hab : a * b = u ^ 2) (hcd : c * d = v ^ 2) :
    a * d + b * c ≠ 0 := by
  intro h
  have hc : b * c = -(a * d) := by
    linear_combination h
  have heq : (a * d) ^ 2 = -((u * v) ^ 2) := by
    calc
      (a * d) ^ 2 = -(a * d * (b * c)) := by
        rw [hc]
        ring
      _ = -((a * b) * (c * d)) := by ring
      _ = -((u * v) ^ 2) := by
        rw [hab, hcd]
        ring
  have hs : IsSquare (-1 : ZMod p) := by
    refine ⟨a * d / (u * v), ?_⟩
    rw [← pow_two, div_pow, heq, neg_div, div_self (pow_ne_zero _ (mul_ne_zero hu hv))]
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) hp

open Polynomial in
/-- The coefficient of the smaller exponent detects unequal orders over a square-zero ideal. -/
theorem coeff_mul_of_unequal_powers {R : Type*} [CommRing R] (t : R)
    (ht : t * t = 0) (U V : Polynomial R) {m n : ℕ} (hmn : m < n) :
    (((X : Polynomial R) ^ m + C t * U) * (X ^ n + C t * V)).coeff m =
      t * V.coeff 0 := by
  have hc : C t * C t = (0 : Polynomial R) := by
    rw [← map_mul (C : R →+* Polynomial R), ht, map_zero]
  have hprod :
      ((X : Polynomial R) ^ m + C t * U) * (X ^ n + C t * V) =
        X ^ (m + n) + X ^ m * (C t * V) + X ^ n * (C t * U) := by
    rw [pow_add]
    calc
      _ = X ^ m * X ^ n + X ^ m * (C t * V) + X ^ n * (C t * U) +
          (C t * C t) * (U * V) := by ring
      _ = _ := by simp [hc]
  have hpow : m ≠ m + n := by omega
  rw [hprod, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [hpow, Nat.not_le_of_lt hmn, coeff_C_mul]

open Polynomial in
/-- A pure-power product with two nonzero constant perturbations has equal exponents. -/
theorem eq_exponents_of_mul_eq_pow {R : Type*} [CommRing R] (t : R)
    (ht : t * t = 0) (U V : Polynomial R) {m n : ℕ}
    (hU : t * U.coeff 0 ≠ 0) (hV : t * V.coeff 0 ≠ 0)
    (h : ((X : Polynomial R) ^ m + C t * U) * (X ^ n + C t * V) =
      X ^ (m + n)) : m = n := by
  rcases lt_trichotomy m n with hmn | heq | hnm
  · have hc := coeff_mul_of_unequal_powers t ht U V hmn
    rw [h, coeff_X_pow, if_neg (by omega : m ≠ m + n)] at hc
    exact (hV hc.symm).elim
  · exact heq
  · have hc := coeff_mul_of_unequal_powers t ht V U hnm
    rw [mul_comm (X ^ n + C t * V), h, coeff_X_pow,
      if_neg (by omega : n ≠ m + n)] at hc
    exact (hU hc.symm).elim

end Apery


#print axioms Apery.square_products_cross_nonzero

#print axioms Apery.coeff_mul_of_unequal_powers

#print axioms Apery.eq_exponents_of_mul_eq_pow

