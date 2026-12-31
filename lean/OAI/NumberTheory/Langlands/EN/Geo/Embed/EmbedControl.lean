module

public import OAI.NumberTheory.Langlands.EN.Geo.Embed
public import OAI.NumberTheory.Langlands.EN.CapDefs
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Control descends (even after change of anchor) -/

public section

namespace OAI.NumberTheory.Langlands.EN.Geo.Embed

open Lab

variable {K : LabelKit} {G H : Geo K} (e : G.Embed H)

@[simp]
theorem displacement_eq {A} (f : Gate A A) (x : State G A) :
    displacement f (e x) = displacement f x := by
  rw [displacement, ← e.map_push, e.dist_eq]; rfl

include e in
theorem control [Control H] : Control G where
  bound {A} B _ f x t w := by
    have h := Control.bound B f (e (warm x (-t))) 0 w
    rw [anchor_zero, anchor_zero, disp,
      ← e.map_zero, ← e.map_tens, displacement_eq,
      ← e.map_zero, ← e.map_tens, displacement_eq] at h
    unfold disp
    have eq {C} (g : Gate (A.prod C) (A.prod C)) :
        displacement g (x ⊗ₑ anchor G C t) = displacement g (warm x (-t) ⊗ₑ 0) := by
      rw [displacement, ← dist_warm _ _ (-t), ← push_warm, warm_tens, warm_anchor,
        add_neg_cancel, anchor_zero]
      rfl
    rwa [eq, eq]

end OAI.NumberTheory.Langlands.EN.Geo.Embed
