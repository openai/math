module

public import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Temperature as translation along a Euclidean factor

For positive rate the claim is `warm_factor`: the given
map is a bijection from flat-zero slice × a scaled real line
(`dist` alone would have used max; we state the Euclidean
product formula for distances explicitly). For zero rate use
`warm_of_rate_zero`, `lon_of_rate_zero`.
 -/

public section

namespace OAI.NumberTheory.Langlands.EN
variable {K : LabelKit} {G : Geo K} {A : Lab K}

theorem warm_factor (h : 0 < rate G A) :
    let f : {x : State G A // lon x = 0} × ℝ → State G A := fun x => warm x.1 x.2
    Function.Bijective f ∧
      (∀ x y, dist (f x) (f y) ^ 2 =
        dist x.1.val y.1.val ^ 2 + (x.2 - y.2)^2 * rate G A) ∧
      (∀ x s t, warm (f (x,s)) t = f (x,s+t)) := by
  dsimp only
  refine ⟨⟨?_,?_⟩, ?_, fun _ _ _ => warm_warm ..⟩
  · rintro ⟨⟨x,hx⟩,s⟩ ⟨⟨y,hy⟩,t⟩ e
    change warm x s = warm y t at e
    have hh := congrArg lon e
    rw [lon_warm, lon_warm, hx, hy] at hh
    have : s = t := mul_right_cancel₀ h.ne' (add_left_cancel hh)
    subst t
    exact Prod.ext (Subtype.ext ((warm_inj x y s).1 e)) rfl
  · intro x
    refine ⟨(⟨warm x (-(lon x / rate G A)),?_⟩, lon x / rate G A), warm_warm_neg ..⟩
    rw [lon_warm, neg_mul, div_mul_cancel₀ _ h.ne', add_neg_cancel]
  · intro x y
    rw [dist_warm_warm, dist_warm_sq, x.1.2, y.1.2, sub_self, mul_zero, add_zero]

end OAI.NumberTheory.Langlands.EN
