module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Strong
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank

/-!
# Shrink rank on Banach objects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Vol

variable {P : Probe} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]

instance : ShrinkRank (Ban 𝕜 P) where
  rk := Ban.rk
  zero := Ban.rk_zero
  add_le := Ban.rk_add_le
  comp_left := Ban.rk_comp_le_left
  comp_right := Ban.rk_comp_le_right
  shrink f t _ _ := Ban.ocost_shrink f t _

namespace Ban

@[simp]
theorem shrinkRank_eq {X Y : Ban 𝕜 P} (f : X ⟶ Y) :
    ShrinkRank.rk f = rk f := rfl

/-- For abstract interfaces given an upper bound for the ShrinkRank. -/
theorem shrinkRank_id_le (X : Ban 𝕜 P) :
    ShrinkRank.rk (𝟙 X) ≤ X.rank :=
  (Ban.rk_id _).le

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
