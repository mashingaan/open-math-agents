import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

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

end Apery


#print axioms Apery.square_products_cross_nonzero
