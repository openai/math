module

public import OAI.NumberTheory.BSD.C14.Box.Point
public import OAI.NumberTheory.BSD.C03.TensorMaps
import OAI.NumberTheory.BSD.Central.Point.TensorCuts
import OAI.NumberTheory.BSD.C14.Dual.Tensor

/-!
# Coherence and specialization for point boxes

Completes the basic API of `OAI.NumberTheory.BSD.C14.Box.Point`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual Function

namespace OAI.NumberTheory.BSD.AC.Point

variable {A : AC} [A.Tensor] (P : A.Point)
variable (B C D : A.Bundle)

section

variable (U : (P.obj B).DCut) (V : (P.obj C).DCut) (W : (P.obj D).DCut)

private theorem id_surj (X : P.D.Obj) : Surjective X.id := fun x => ⟨x, rfl⟩

theorem dbox_assoc :
    (P.map (B.assoc C D).hom).dmap
       (P.dbox B (C ⊗ᵦ D) U (P.dbox C D V W)) =
      P.dbox (B ⊗ᵦ C) D (P.dbox B C U V) W := by
  have h := congrArg (fun f => Hom.dmap f (U ⊗ᵈ (V ⊗ᵈ W))) (P.tensIso_assoc B C D).w
  simp only [Hom.comp_dmap, dmap_assoc_tens] at h
  rw [Hom.dmap_tens_epi (id_surj P _) (P.tensIso C D).surjective, Hom.id_dmap,
    Hom.dmap_tens_epi (P.tensIso B C).surjective (id_surj P _), Hom.id_dmap] at h
  exact h

theorem dbox_braid :
    (P.map (B.braid C).hom).dmap (P.dbox C B V U) =
      P.dbox B C U V := by
  rw [dbox, dbox, ← Hom.comp_dmap, (P.tensIso_braid B C).w, Hom.comp_dmap,
    dmap_braid_tens]

private theorem unitIso_dmap_top : P.unitIso.hom.dmap ⊤ = ⊤ :=
  map_top P.unitIso.dmapIso

theorem dbox_unitLeft :
    (P.map B.unitLeft.hom).dmap U = P.dbox A.unit B ⊤ U := by
  rw [tensIso_unitLeft, Hom.comp_dmap, Hom.comp_dmap, dmap_unitLeft_tens,
    Hom.dmap_tens_epi P.unitIso.surjective (id_surj P _), Hom.id_dmap,
    unitIso_dmap_top]
  rfl

theorem dbox_unitRight :
    (P.map B.unitRight.hom).dmap U = P.dbox B A.unit U ⊤ := by
  rw [tensIso_unitRight, Hom.comp_dmap, Hom.comp_dmap, dmap_unitRight_tens,
    Hom.dmap_tens_epi (id_surj P _) P.unitIso.surjective, Hom.id_dmap,
    unitIso_dmap_top]
  rfl

end

theorem dspec_tens (X : B.DCut) (Y : C.DCut) :
    P.dspec (B ⊗ᵦ C) (X ⊗ᵈ Y) = P.dbox B C (P.dspec B X) (P.dspec C Y) := by
  have h : (P.tensIso B C).hom.dcomap (P.dspec (B ⊗ᵦ C) (X ⊗ᵈ Y)) =
      P.dspec B X ⊗ᵈ P.dspec C Y :=
    congrArg toDual (P.map_spec_cross B C (ofDual X) (ofDual Y))
  rw [dbox, ← h, Iso.dmap_dcomap]

theorem dspec_tens_top (X : B.DCut) :
    P.dspec (B ⊗ᵦ C) (X ⊗ᵈ ⊤) = P.dleft B C (P.dspec B X) := by
  rw [dspec_tens, dspec_top, dleft_apply]

theorem dspec_top_tens (Y : C.DCut) :
    P.dspec (B ⊗ᵦ C) (⊤ ⊗ᵈ Y) = P.dright B C (P.dspec C Y) := by
  rw [dspec_tens, dspec_top, dright_apply]

variable {P B C}

theorem DRigid.tens {X X' : B.DCut} {Y Y' : C.DCut}
    (hx : P.DRigid B X X') (hy : P.DRigid C Y Y') :
    P.DRigid (B ⊗ᵦ C) (X ⊗ᵈ Y) (X' ⊗ᵈ Y') := by
  rw [drigid_iff_inf, ← DCut.inf_tens_inf, dspec_tens, dspec_tens, dspec_tens,
    hx.inf, hy.inf, dbox_inf]

end OAI.NumberTheory.BSD.AC.Point
