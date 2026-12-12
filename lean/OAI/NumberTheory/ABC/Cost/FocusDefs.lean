module

public import OAI.NumberTheory.ABC.Cost.MarkedTensor
public import OAI.NumberTheory.ABC.Cost.FocusAct

/-!
# Matching tensor

The marked tensor with its position label copied to sites A and T. It
corresponds to the ideal output Y* in Section 12.2 of the ABC paper.
Here the one-factor decoder is postcomposed with the distinguished probe,
so a match ideally reproduces the marked tensor. Also we keep the packet
wire tensor factor separate, so this matching tensor does not depend
on the residue characteristic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor

variable {S X R : Type}

/-- Marked tensor indices and two more position indices (at A and T). -/
abbrev FocusIdx (m : ℕ) (X : Type) :=
  (Fin m × (Fin m → X)) × Fin m × Fin m

def focal (L : Layout S X) (M A T : S) (m : ℕ) : Layout S (FocusIdx m X) :=
  (wave L M m).prod (Layout.wire A T _)

def focus [CommMonoidWithZero R] (m : ℕ) (U C : X → R)
    (y : FocusIdx m X) : R :=
  if y.2.1 = y.1.1 ∧ y.2.2 = y.1.1 then markedTensor m U C y.1 else 0

lemma focus_map [CommMonoidWithZero R] {R' : Type} [CommMonoidWithZero R']
    {F : Type*} [FunLike F R R'] [MonoidWithZeroHomClass F R R']
    (f : F) (m : ℕ) (U C : X → R) :
    f ∘ focus m U C = focus m (f ∘ U) (f ∘ C) := by
  funext y
  rw [Function.comp_apply, focus, focus]
  split
  · exact congrFun (markedTensor_map ..) _
  · exact map_zero _

lemma FocusIdx.wire_supp {A T : S} {s : Set S} (hA : A ∈ s) (hT : T ∈ s) :
    (Layout.wire A T X).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hA))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)))

lemma focal_supp {L : Layout S X} {M A T : S} (m : ℕ) {s : Set S}
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hA : A ∈ s) (hT : T ∈ s) :
    (focal L M A T m).supp ⊆ s :=
  (Layout.supp_prod _ _).trans (Set.union_subset
    (wave_supp _ hL hM) (FocusIdx.wire_supp hA hT))

end OAI.NumberTheory.ABC.Cost
