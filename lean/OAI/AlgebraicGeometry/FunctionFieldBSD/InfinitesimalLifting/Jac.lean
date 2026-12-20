module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Hilbert
public import OAI.NumberTheory.Transcendence.Geo.Point.Residue
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! # Reduction along a Jacobson surjection. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function
open CategoryTheory.Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

variable {R S : Type} [CommRing R] [CommRing S]

structure Jac (p : R →+* S) : Prop where
  surj : Function.Surjective p
  jac : RingHom.ker p ≤ Ideal.jacobson ⊥

variable {p : R →+* S}

lemma Hensel.toJac (h : Hensel p) : Jac p := ⟨h.surj, h.jac⟩

namespace Jac


lemma closed (h : Jac p) : IsClosedImmersion (Sp.map p) :=
  IsClosedImmersion.spec_of_surjective _ h.surj

lemma factor (h : Jac p) {k : Type} [CommRing k] (f : R →+* k)
    (hf : (RingHom.ker f).IsMaximal) : ∃ g : S →+* k, f = g.comp p :=
  ⟨p.liftOfSurjective h.surj ⟨f, h.jac.trans (sInf_le ⟨bot_le,hf⟩)⟩,
    by rw [RingHom.liftOfSurjective_comp]⟩

lemma of_local [IsLocalRing R] [Nontrivial S] (hp : Function.Surjective p) : Jac p :=
  ⟨hp,(IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top p)).trans
    (IsLocalRing.maximalIdeal_le_jacobson _)⟩

lemma closed_iff (x : Sp R) : IsClosed {x} ↔ (x.asIdeal : Ideal R).IsMaximal :=
  x.isClosed_singleton_iff_isMaximal

lemma factorPt (h : Jac p) {k : Type} [Field k] (x : (Sp R).pt k)
    (hx : IsClosed {x.support}) : ∃ y, x = (Sp.map p).pt y := by
  rw [closed_iff, Sp.support_asIdeal_field] at hx
  obtain ⟨g,e⟩ := h.factor _ hx
  use Sp.pt g
  apply Sp.ptEquiv.injective
  change x.toRingHom = Scheme.pt.toRingHom _
  simpa using e

variable {X : Scheme.{0}}

lemma open_test (π : X ⟶ Sp R) [UniversallyClosed π] {U : Set X} (ho : IsOpen U)
    (h : ∀ x, IsClosed {π x} → x ∈ U) (x : X) : x ∈ U := by
  by_contra hx
  obtain ⟨m,hm,hxm⟩ := Ideal.exists_le_maximal (π x).asIdeal (π x).isPrime.ne_top
  let y : Sp R := ⟨m,hm.isPrime⟩
  have hspec : π x ⤳ y := (PrimeSpectrum.le_iff_specializes ..).mp hxm
  obtain ⟨z,hz,he⟩ := hspec.mem_closed (π.isClosedMap _ ho.isClosed_compl)
    ⟨x,hx,rfl⟩
  exact hz (h z (by rw [he, closed_iff]; exact hm))

lemma smoothAt_algebraMap [Algebra R S] [Algebra.FinitePresentation R S]
    (x : Sp S) (h : letI := (show PrimeSpectrum S from x).isPrime;
      Algebra.IsSmoothAt R (x.asIdeal : Ideal S)) :
    (Sp.map (algebraMap R S)).SmoothAt x := by
  have : (x.asIdeal : Ideal S).IsPrime := (show PrimeSpectrum S from x).isPrime
  obtain ⟨f,hf,hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R (x.asIdeal : Ideal S)
  let j := Sp.map (algebraMap S (Localization.Away f))
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization f
  obtain ⟨y,rfl⟩ : x ∈ Set.range j := by
    change (x : PrimeSpectrum S) ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away f)))
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact hf
  have : Smooth (j ≫ Sp.map (algebraMap R S)) := by
    rw [← Sp.map_comp, ← IsScalarTower.algebraMap_eq]
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hs)
  exact ((j ≫ Sp.map (algebraMap R S)).smoothAt y).of_open

private lemma smoothAt_fiber_Alg [Algebra R S]
    (fp : LocallyOfFinitePresentation (Sp.map (algebraMap R S)))
    (fl : Flat (Sp.map (algebraMap R S))) (x : Sp S)
    (sm : Smooth ((Sp.map (algebraMap R S)).fiberToSpecResidueField (Sp.map (algebraMap R S) x))) :
    (Sp.map (algebraMap R S)).SmoothAt x := by
  let y : PrimeSpectrum R := Sp.map (algebraMap R S) x
  have lies : (x.asIdeal : Ideal S).LiesOver y.asIdeal := ⟨rfl⟩
  have fp' : Algebra.FinitePresentation R S :=
    RingHom.finitePresentation_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp fp)
  have fl' : Module.Flat R S :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp fl)
  have : MorphismProperty.RespectsIso @Smooth.{0} :=
    MorphismProperty.RespectsIso.mk _ (fun _ _ _ => inferInstance) (fun _ _ _ => inferInstance)
  have : Algebra.Smooth y.asIdeal.ResidueField (y.asIdeal.Fiber S) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
      ((MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
        (Spec.fiberToSpecResidueFieldIso R S y)).mp sm))
  have : (x.asIdeal : Ideal S).IsPrime := (show PrimeSpectrum S from x).isPrime
  exact smoothAt_algebraMap x (Algebra.IsSmoothAt.of_formallySmooth_fiber y.asIdeal _)

/-- Local version of Mathlib's smooth fiber criterion, following
`Mathlib/AlgebraicGeometry/Morphisms/SmoothFiber.lean`
(Copyright (c) 2026 Christian Merten, Apache 2.0). -/
lemma smoothAt_fiber (f : X ⟶ Sp R) [fp : LocallyOfFinitePresentation f] [fl : Flat f]
    (x : X) (sm : Smooth (f.fiberToSpecResidueField (f x))) : f.SmoothAt x := by
  wlog h : ∃ S, X = Spec S generalizing X
  · obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
    refine (this (X.affineCover.f i ≫ f) y ?_ ⟨_,rfl⟩).of_open
    change Smooth (pullback.snd (_ ≫ f) ((Sp R).fromSpecResidueField ((_ ≫ f) y)))
    rw [Scheme.Hom.comp_apply, ← pullbackRightPullbackFstIso_inv_snd_snd]
    change Smooth (pullback.snd f _) at sm
    infer_instance
  obtain ⟨S,rfl⟩ := h
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  let : Algebra R S := RingHom.toAlgebra φ.hom
  exact smoothAt_fiber_Alg (R := R) (S := S) fp fl x sm

lemma smooth (h : Jac p)
    {π : X ⟶ Sp R} [UniversallyClosed π] [LocallyOfFinitePresentation π] [Flat π]
    {X' : Scheme.{0}} {i : X' ⟶ X} {π' : X' ⟶ Sp S} [Smooth π']
    (sq : IsPullback i π' π (Sp.map p)) : Smooth π := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  refine open_test π (U := {x | π.SmoothAt x})
    (isOpen_iff_mem_nhds.mpr fun x hx => Scheme.Hom.SmoothAt.eventually hx) ?_
  intro x hx
  apply smoothAt_fiber
  let k := (Sp R).residueField (π x)
  let y : (Sp R).pt k := ⟨(Sp R).fromSpecResidueField (π x)⟩
  obtain ⟨y',e⟩ := h.factorPt y (by
    rw [show y.support = _ from Scheme.fromSpecResidueField_apply (π x) (IsLocalRing.closedPoint k)]
    exact hx)
  have e' : _ = y'.hom ≫ Sp.map p := congrArg Scheme.pt.hom e
  change Smooth (pullback.snd π y.hom)
  rw [e']
  exact MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback π _).of_right' sq) inferInstance

end Jac
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
