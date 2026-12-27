module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.ClipExists

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Temperature clipping
-/

namespace World.Pad

variable {S : World} {I J : Span} {α : Type} [Finite α]

lemma clip_exists : ∀ (_ : J ≤ I) (x : S.Pad I α),
    ∃ y : S.Pad J α, y.val.Conv (fun n => (x.view (window α n)).clip J) := by
  exact clip_exists_Impl

/-- Clip to a subinterval, by comparators at its lower then upper endpoint. -/
def clip (h : J ≤ I) (x : S.Pad I α) : S.Pad J α :=
  (clip_exists h x).choose

lemma clip_conv (h : J ≤ I) (x : S.Pad I α) :
    (x.clip h).val.Conv (fun n => (x.view (window α n)).clip J) :=
  (clip_exists h x).choose_spec

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
