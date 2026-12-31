module

public import OAI.NumberTheory.Langlands.EN.EmbedWorld
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.EN.WorldLaw.InduceLaw
import OAI.NumberTheory.Langlands.EN.GoodHeight.InduceHeight

/-! # Inherit world axioms -/

public section
namespace OAI.NumberTheory.Langlands.EN.World

open Geometry.Langlands

variable {K : LabelKit} {V : Type} {W X : World K V}

/-- Basic world axioms pull back along an embedding.
If the embedding recalibrates temperature, require that the new
thermal lines also have zero height. -/
theorem Embed.law (e : W.Embed X) [WorldLaw X] [IsCone W.gen]
    (ha : ∀ A t, W.height (anchor W.gen A t) = 0) : WorldLaw W := by
  refine .of_goodHeight W (fun A => ?_) ha ?_ ?_
  · let f : ∀ p, (W.geo p).Embed (X.geo p)
      | .gen => e.gen
      | .loc v => e.loc v
    have hs (p) : SimilarSq 1 ((f p).app (A := A)) :=
      fun x y => by rw [(f p).dist_eq]; exact (one_mul _).symm
    refine (X.goodHeight A).induce e.gen.app (fun p => (f p).app)
      (hs .gen) hs (e.gen.map_zero A) ?_ e.wt e.height
    intro p x
    cases p with
    | gen => rfl
    | loc v => exact (e.sun v x).symm
  · intros; rw [← e.height, e.gen.map_push, WorldLaw.height_push, e.height]
  · intros; rw [← e.height, e.gen.map_tens, WorldLaw.height_tens, e.height, e.height]

theorem Sub.law (S : W.Sub) [WorldLaw W] [IsCone S.world.gen] : WorldLaw S.world :=
  S.embed.law fun A t => (WorldLaw.height_warm (0 : State W.gen A) t).trans
    (WorldLaw.height_zero (W := W) A)

end OAI.NumberTheory.Langlands.EN.World
