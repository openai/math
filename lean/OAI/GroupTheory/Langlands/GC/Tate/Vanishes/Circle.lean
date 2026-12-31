module

public import OAI.GroupTheory.Langlands.GC.Tate.Absolute
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tate splitting: circle coefficients
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Tate

variable {G : Type} [Group G] [TopologicalSpace G]

theorem Vanishes.circle (h : Vanishes G) (c : G → G → Circle)
    (lc : IsLocallyConstant (Function.uncurry c))
    (hc : ∀ x y z, c x y * c (x*y) z = c y z * c x (y*z)) :
    ∃ b : G → Circle, IsLocallyConstant b ∧ ∀ x y, b x * b y = c x y * b (x*y) := by
  have hdiv : Divisible (Additive Circle) := by
    intro n hn x
    change ∃ y : Circle, y ^ n = x.toMul
    obtain ⟨t, ht⟩ := Circle.exp_surjective x.toMul
    exact ⟨Circle.exp (t / n), by rw [← Circle.exp_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hn), ht]⟩
  exact h _ hdiv (fun x y => Additive.ofMul (c x y)) lc hc

end OAI.GroupTheory.Langlands.GC.Tate
