module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mask

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory TopologicalSpace

namespace BSD.P3

open P2 Log

variable {I : Type} {b : Budget I} {v : I → Place ℚ}
variable {A : ∀ i, Pane (v i)} {U : ∀ i, Clopens (PlaceOver (v i))}

lemma WidthOK.trim (ha : WidthOK b (fun i => (A i).τ))
    (U : ∀ i, Clopens (PlaceOver (v i))) :
    WidthOK b (fun i => ((A i).trim (U i)).τ) := by
  refine ha.of_mass_le (fun i => ?_)
  simpa using Pole.width_le_width ((A i).trim_depth_le (U i))

namespace Tidy

variable {R : Type*} [Ring R] {S : I → Subring R} {L : Plot R}
variable {W : ∀ i, Pole ⥤ RawOver (S i)}
variable (hW : Tidy L b W) (ha : WidthOK b (fun i => (A i).τ))
include hW ha

lemma pane_proj : L.GoodOver b (fun i => (A i).proj (W i) (U i)) :=
  hW.pane_move ha (ha.trim U) (fun i => (A i).canMove_trim (U i))

lemma pane_incl : L.GoodOver b (fun i => (A i).incl (W i) (U i)) :=
  hW.cover_inc ha (fun i => (A i).trim_cover (U i))

lemma pane_mask : L.GoodOver b (fun i => (A i).mask (W i) (U i)) :=
  (hW.pane_proj ha).comp (hW.pane_incl ha)

end Tidy
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
