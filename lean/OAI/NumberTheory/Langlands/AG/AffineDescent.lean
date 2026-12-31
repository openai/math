module

public import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.Presentation

public import OAI.NumberTheory.Langlands.AG.Smooth
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.RingTheory.Etale.Descent
import OAI.NumberTheory.Langlands.AG.Partition
import OAI.NumberTheory.Langlands.AG.GammaBase
import OAI.NumberTheory.Langlands.AG.PushScheme
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Fpqc descent of affineness -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space

variable {k : Type} [CommRing k] {X : Space k} {A : CommAlgCat.{0} k}

private lemma sc [QcSepScheme X] : Nonempty (ShortCover X) :=
  shortCover_of_qc ((quasiCompact (toPt X)).isQuasiCompact IsAffine.pt.isQuasiCompact)

private lemma of_joint {I : Type} [Finite I] {U : I → Space k} [∀ i, QcSepScheme (U i)]
    {a : ∀ i, U i ⟶ X} (ha : FpqcJoint a) (hf : ∀ i, Affine (a i)) :
    Nonempty (ShortPresentation X) := by
  let C (i : I) : ShortCover (U i) := sc.some
  let d : ShortCover X :=
    { I := Σ i, (C i).I
      x := fun ⟨i, j⟩ => ⟨_, (a i).app ((C i).x j).pt⟩
      joint := by simpa only [ofPoint_comp] using ha.comp (fun i => (C i).joint) }
  have h (ij) : Affine (ofPoint (d.x ij).pt) := by
    obtain ⟨i, j⟩ := ij
    change Affine (ofPoint ((a i).app ((C i).x j).pt))
    rw [← ofPoint_comp]
    exact Affine.comp
      (.of_comp ((IsAffine.spec _).affine .pt _) (separated (toPt _))) (hf i)
  refine ⟨.ofCover d (fun i j => ?_)⟩
  have := ((h i).pb_snd (ofPoint (d.x j).pt)).qcSepScheme
  exact sc.some

lemma FlatCover.shortPresentation (c : FlatCover A) (f : X ⟶ Spec A)
    (h : ∀ i, QcSepScheme (pb f (Spec.map (c.f i)))) : Nonempty (ShortPresentation X) :=
  of_joint (c.joint.base fun _ => (pb.isPullback f _).flip) (fun _ => (affine_spec _).pb_fst _)

instance : FpqcLocal (k := k) Affine := by
  apply FpqcLocal.of_relative
  intro A X _ f h
  obtain ⟨c, hc⟩ := h.exists_cover
  obtain ⟨P⟩ := c.shortPresentation f (fun i => Affine.qcSepScheme (hc i))
  have := P.sec_small (QC.unit X)
  have hg := X.isAffinization_toGamma
  obtain ⟨g, rfl⟩ := (hg.bijective_comp (.spec A)).surjective f
  apply isIso_toGamma_iff.mp
  apply FpqcLocal.of_joint IsIso (relFpqc _) (c.joint.base fun _ => (pb.isPullback g _).flip)
  intro i
  let t := pb.isPullback g (Spec.map (c.f i))
  let s := pb.isPullback X.toGamma (pb.fst g (Spec.map (c.f i)))
  exact (hg.flat s t (c.flat i) P).isIso
    ((BaseStable.factor Affine (pb.isPullback ..) (hc i) (s.paste_vert t)
       (𝟙 _) (Category.id_comp _)).isAffine (.spec _))

instance : TargetLocal (k := k) Affine :=
  FpqcLocal.targetLocal Affine (fun _ _ _ => Affine.representable)

instance : FpqcLocal (k := k) IntegralMap where
  mk_local hz h := by
    refine UniversallyClosed.integralMap (FpqcLocal.mk_local hz ?_) (FpqcLocal.mk_local hz ?_)
    · exact fun _ y => (h y).mono fun _ hf => hf.universallyClosed
    · exact fun _ y => (h y).mono fun _ hf => hf.affine

instance : TargetLocal (k := k) IntegralMap :=
  FpqcLocal.targetLocal IntegralMap (fun _ _ _ h => h.representable)

open OpenPartition

variable {Y : Space k}

/-- Reduce a local property along an fpqc family to a single faithfully flat map. -/
lemma TargetLocal.single (P : MorProp k) [TargetLocal P] [BaseStable P]
    {f : X ⟶ Spec A} (hz : RelZariski f)
    (h : FLocal A fun φ => P (pb.snd f (Spec.map φ))) :
    ∃ (B : _) (φ : A ⟶ B), φ.hom.toRingHom.FaithfullyFlat ∧ P (pb.snd f (Spec.map φ)) := by
  obtain ⟨c, hc⟩ := h.exists_cover
  let φ : A ⟶ piAlg c.B := CommAlgCat.ofHom (AlgHom.pi (fun i => (c.f i).hom))
  have hflat : Flat (Spec.map φ) := by
    apply Locally.of_local (representable _)
    intro p
    obtain ⟨i, hp⟩ := (specPi c.B).cover p
    exact ⟨_, _, (specPi c.B).openImm i, hp, (locally_spec (φ := c.f i)).mpr (c.flat i)⟩
  refine ⟨_, φ, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ?_, ?_⟩
  · refine ⟨hflat.spec, fun p => ?_⟩
    obtain ⟨i, q, rfl⟩ := c.cover p
    exact ⟨primeMap (eval c.B i) q, rfl⟩
  · apply TargetLocal.of_joint P (hz.base (pb.isPullback ..)) (specPi c.B).joint
    intro i
    exact BaseStable.factor P (pb.isPullback ..) (hc i)
      ((pb.isPullback ..).paste_horiz (pb.isPullback ..)) (𝟙 _) (Category.id_comp _)

class FlatCodescent (P : RingProperty) : Prop where
  ok : RingHom.CodescendsAlong P RingHom.FaithfullyFlat

variable {B C D : CommAlgCat.{0} k}

lemma RingProperty.of_ff (P : RingProperty) [FlatCodescent P]
    {f : A ⟶ B} {φ : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPushout f φ i j) (hφ : φ.hom.toRingHom.FaithfullyFlat) (hj : P.holds j) :
    P.holds f := by
  let := f.hom.toRingHom.toAlgebra
  let := φ.hom.toRingHom.toAlgebra
  let := i.hom.toRingHom.toAlgebra
  let := j.hom.toRingHom.toAlgebra
  let := (f ≫ i).hom.toRingHom.toAlgebra
  have : IsScalarTower A B D := .of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A C D := .of_algebraMap_eq
    (fun a => congrArg (fun t => t a) sq.w)
  have : Algebra.IsPushout A B C D := CommRingCat.isPushout_iff_isPushout.mp sq.cr
  exact FlatCodescent.ok (P := P) (R := A) (R' := C) (S := B) (S' := D) hφ hj

open Limits

variable {P : RingProperty} [LocalRingProperty P] [FlatCodescent P]
variable {f : X ⟶ Y}

lemma Locally.of_fpqc (r : Representable f) (h : HoldsFpqc (Locally P) f) : Locally P f := by
  refine ⟨r, ?_⟩
  intro A Z i g j sq B x hx
  obtain ⟨C, φ, hφ, hpb⟩ := TargetLocal.single (Locally P) (r.base sq).relZariski (h.test sq)
  let t := IsPushout.of_hasPushout (g.app x) φ
  refine P.of_ff t hφ (locally_spec.mp ?_)
  have s := t.spec
  have e : Spec.map (g.app x) = ofPoint x ≫ g := (ofPoint_comp ..).symm
  rw [e] at s
  let u := s.of_bot' (pb.isPullback g (Spec.map φ))
  convert ((hx.base u).locally P).comp hpb
  simp

lemma Locally.of_fpqcJoint (r : Representable f) {I : Type*} {U : I → Space k}
    {a : ∀ i, U i ⟶ Y} (ha : FpqcJoint a)
    (h : ∀ i, Locally P (pb.snd f (a i))) : Locally P f := by
  apply of_fpqc r
  intro A y
  refine (ha y).mono ?_
  rintro B φ ⟨i, x, e⟩
  exact BaseStable.pb_factor (Locally P) (h i) (ofPoint x) (by rw [ofPoint_comp, e])

instance : FlatCodescent RingHom.FiniteType :=
  ⟨RingHom.FiniteType.codescendsAlong_faithfullyFlat⟩

instance : FlatCodescent RingHom.FinitePresentation :=
  ⟨RingHom.FinitePresentation.codescendsAlong_faithfullyFlat⟩

instance : FlatCodescent RingHom.Smooth :=
  ⟨RingHom.Smooth.codescendsAlong_faithfullyFlat⟩

instance : FlatCodescent RingHom.FormallyUnramified :=
  ⟨RingHom.FormallyUnramified.codescendsAlong_faithfullyFlat⟩

instance : FlatCodescent RingHom.Etale :=
  ⟨RingHom.Etale.codescendsAlong_faithfullyFlat⟩

instance : FpqcLocal (k := k) FiniteMap where
  mk_local {X Y f} hz h := by
    have hi : IntegralMap f :=
      FpqcLocal.mk_local hz (fun _ y => (h y).mono fun _ hf => hf.integralMap)
    exact hi.finiteMap_of (.of_fpqc hi.representable
      (fun _ y => (h y).mono fun _ hf => hf.proper.finiteType.locallyFiniteType))

instance : TargetLocal (k := k) FiniteMap :=
  FpqcLocal.targetLocal FiniteMap (fun _ _ _ h => h.representable)

instance : FpqcLocal (k := k) (fun f => FiniteMap f ∧ Etale f) where
  mk_local {X Y f} hz h := by
    have hf : FiniteMap f := FpqcLocal.mk_local hz (fun _ y => (h y).mono fun _ hi => hi.1)
    exact ⟨hf, Locally.of_fpqc hf.representable (fun _ y => (h y).mono fun _ hi => hi.2)⟩

end OAI.NumberTheory.Langlands.AG
