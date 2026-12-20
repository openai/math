/-
This file adapts arguments from Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
(original: Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the Mathlib file LICENSE.).
-/
module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.SmoothFiberCriterion

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine

namespace AlgebraicGeometry.Scheme.Hom

universe u

private lemma spSmooth {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FinitePresentation R S] (x : Sp S)
    (h : Smooth ((Sp.map (algebraMap R S)).fiberToSpecResidueField
      ((Sp.map (algebraMap R S)) x))) :
    (Sp.map (algebraMap R S)).SmoothAt x := by
  have : LocallyOfFinitePresentation (Sp.map (algebraMap R S)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have hs : Smooth ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberToSpecResidueField
      (x.comap (algebraMap R S))) := h
  refine smoothAt_affine_iff.mpr ⟨fpAt _ _, ?_⟩
  rw [Sp.toRingHom_pt_ptOs]
  have hstalk : ((Sp.map (algebraMap R S)).mapOs x).FormallySmooth :=
    SmoothFiberCriterion.spec_stalk_formallySmooth_of_smooth_fiber (C := R) (A := S) x
  let p : Sp R := (Sp.map (algebraMap R S)) x
  have hbase : ((Sp R).ptOs p).toRingHom.FormallySmooth := by
    let : Algebra R ((Sp R).Os p) := ((Sp R).ptOs p).toRingHom.toAlgebra
    have : (p.asIdeal : Ideal R).IsPrime := p.isPrime
    have : IsLocalization.AtPrime ((Sp R).Os p) p.asIdeal := Sp.isLocalization_ptOs p
    exact RingHom.formallySmooth_algebraMap.mpr
      (Algebra.FormallySmooth.of_isLocalization p.asIdeal.primeCompl)
  exact hbase.comp hstalk

variable {X Y Z S : Scheme.{u}}

private lemma preFiber (f : X ⟶ Y) (g : Z ⟶ X) [Smooth g] (y : Y)
    (h : Smooth (f.fiberToSpecResidueField y)) : Smooth ((g ≫ f).fiberToSpecResidueField y) := by
  change Smooth (pullback.snd (g ≫ f) (Y.fromSpecResidueField y))
  rw [← pullbackRightPullbackFstIso_inv_snd_snd]
  have : Smooth (pullback.snd f (Y.fromSpecResidueField y)) := h
  infer_instance

/-- Pointwise version of Mathlib's `Smooth.of_smooth_fiberToSpecResidueField`,
via the same affine reductions (cf. C. Merten, SmoothFiber). -/
lemma smoothAt_of_smooth_fiber (f : X ⟶ Y) [LocallyOfFinitePresentation f] [Flat f]
    (x : X) (h : Smooth (f.fiberToSpecResidueField (f x))) :
    f.SmoothAt x := by
  wlog hY : ∃ R, Y = Spec R
  · obtain ⟨i,y,e⟩ := Y.affineCover.exists_eq (f x)
    let g := Y.affineCover.f i
    obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback (g := g) x y e.symm
    subst x
    have hs : Smooth ((pullback.snd f g).fiberToSpecResidueField ((pullback.snd f g) z)) := by
      apply MorphismProperty.of_isPullback (P := @Smooth)
        (isPullback_fiberToSpecResidueField_of_isPullback (.of_hasPullback f g) _)
      rwa [← comp_apply, ← pullback.condition, comp_apply]
    apply SmoothAt.of_open
    rw [pullback.condition]
    exact (this _ _ hs ⟨_,rfl⟩).comp (g.smoothAt _)
  obtain ⟨R,rfl⟩ := hY
  wlog hX : ∃ S, X = Spec S generalizing X
  · obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
    apply SmoothAt.of_open
    refine this y (X.affineCover.f i ≫ f) ?_ ⟨_,rfl⟩
    exact preFiber f _ _ h

  obtain ⟨S,rfl⟩ := hX
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  let : Algebra R S := φ.hom.toAlgebra
  have : Algebra.FinitePresentation R S :=
    RingHom.finitePresentation_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp inferInstance)
  have : Module.Flat R S :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp inferInstance)
  exact spSmooth (R := R) x h

lemma smoothAt_of_closed {f : X ⟶ Y} {i : Z ⟶ Y} {j : S ⟶ X} {g : S ⟶ Z}
    [IsClosedImmersion i] (sq : IsPullback j g f i)
    [LocallyOfFinitePresentation f] [Flat f] [Smooth g]
    (x : X) (h : f x ∈ Set.range i) : f.SmoothAt x := by
  apply smoothAt_of_smooth_fiber
  let p := Y.fromSpecResidueField (f x)
  obtain ⟨k,e⟩ := IsClosedImmersion.exists_lift_of_reduced p i (by
    rintro _ ⟨y,rfl⟩
    simpa only [p,fromSpecResidueField_apply] using h)
  obtain ⟨a,h1,h2⟩ := sq.exists_lift (pullback.fst f p) (pullback.snd f p ≫ k)
    (by rw [Category.assoc,e,pullback.condition])
  have t : IsPullback (a ≫ j) (pullback.snd f p) f (k ≫ i) := by
    rw [h1,e]; exact .of_hasPullback ..
  exact MorphismProperty.of_isPullback (P := @Smooth) (t.of_right h2 sq) inferInstance

end AlgebraicGeometry.Scheme.Hom
