module

public import OAI.NumberTheory.Langlands.AG.MiniEtale
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-!
# Diagonal of a mini-étale map is open
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k] {X Y U : Space k} {u : U ⟶ X} {f : X ⟶ Y}

private lemma diag_etale (hu : Etale u) (hf : Etale (u ≫ f)) :
    Etale (u ≫ diagonal f) := by
  let g := u ≫ f
  let a : pb g g ⟶ pb f g :=
    pb.lift (pb.fst _ _ ≫ u) (pb.snd _ _) (pb.condition ..)
  let b : pb f g ⟶ pb f f :=
    pb.lift (pb.fst _ _) (pb.snd _ _ ≫ u) (pb.condition ..)
  have sa : IsPullback (pb.fst _ _) a u (pb.fst _ _) :=
    IsPullback.of_bot (pb.isPullback ..) rfl (pb.isPullback ..)
  have sb : IsPullback (pb.snd _ _) b u (pb.snd _ _) :=
    IsPullback.of_bot (pb.isPullback ..).flip rfl (pb.isPullback ..).flip
  exact (hf.etale_diag.etale.comp (hu.base sa)).comp (hu.base sb)

private lemma local_lift (hf : Etale f) {A} (y : Y A)
    (hit : ∀ p, point y p ∈ Set.range (ptMap f)) :
    FLocal A (fun φ => ∃ x, f.app x = Y.map φ y) := by
  -- flat cover of the test affine, after pullback
  have sq := pb.isPullback f (ofPoint y)
  have e := (hf.base sq).smooth
  have s : FpqcJoint (fun _ : Unit => pb.snd f (ofPoint y)) :=
    .of_flat_lfp (fun _ => e.flat) (fun _ => e.locallyFinitePresentation)
      (fun t => ⟨(), by rw [sq.flip.range_ptMap]; simpa [ptMap_ofPoint] using hit (ptSpec A t)⟩)
  apply (s (𝟙 A)).mono
  rintro B φ ⟨_, z, h⟩
  exact ⟨_, z.property.trans (congrArg (ofPoint y).app h)⟩

lemma open_diag_of_comp [FpqcSheaf X] (hu : Etale u)
    (hs : Function.Surjective (ptMap u)) (hf : Etale (u ≫ f)) : OpenImm (diagonal f) := by
  have e := diag_etale hu hf
  have eq : Set.range (ptMap (diagonal f)) = Set.range (ptMap (u ≫ diagonal f)) := by
    rw [ptMap_comp', hs.range_comp]
  refine {
    mono := (Space.mono_iff_injective _).mpr fun _ _ _ e => congrArg (·.val.1) e
    isOpen := eq.symm ▸
      (e.smooth.flat.isOpenMap e.smooth.locallyFinitePresentation).isOpen_range
    exists_lift_point := ?_ }
  intro A z hz
  refine ⟨z.val.1, Subtype.ext (Prod.ext rfl (FpqcSheaf.eq
    ((local_lift e z (eq ▸ hz)).mono ?_)))⟩
  rintro B φ ⟨x,hx⟩
  exact (congrArg (·.val.1) hx).symm.trans (congrArg (·.val.2) hx)

lemma MiniEtale.diagonal {k : Type} [Field k] {X Y : Space k} {f : X ⟶ Y}
    (hf : MiniEtale f) (hx : Charted X) : OpenImm (diagonal f) := by
  obtain ⟨_,_,u,s⟩ := hx.atlas
  have := hx.fpqcSheaf
  exact open_diag_of_comp u.etale s (hf u).etale

end OAI.NumberTheory.Langlands.AG
