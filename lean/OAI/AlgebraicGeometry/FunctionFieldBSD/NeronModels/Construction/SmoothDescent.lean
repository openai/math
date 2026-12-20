module
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Deep.Frob.LocalizedStalk
import Mathlib.RingTheory.Etale.Descent
import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift

/-!
Reflection of smoothness-at-a-point along flat base change.

We follow the idea of Mathlib's
`Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat`;
we also account for localization in the base change.
Credit `reflect_aux` as adaptation (modified), cf. that proof in
`Mathlib/RingTheory/Etale/Descent.lean`; original notice there:

Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/

noncomputable section

namespace Algebra

open _root_.TensorProduct

variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
variable [Module.Flat R T]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "D" => T ⊗[R] S

private def h1Equiv : (D) ⊗[S] H1Cotangent R S ≃ₗ[D] H1Cotangent T (D) := by
  refine LinearEquiv.ofBijective ((H1Cotangent.map R T S (D)).liftBaseChange (D)) ?_
  rw [← Function.Bijective.of_comp_iff _
    (IsPushout.cancelBaseChange R T S (D) (H1Cotangent R S)).symm.bijective]
  convert (tensorH1CotangentOfFlat R S T).bijective using 1
  funext z
  induction z with
  | add _ _ hx hy =>
    simp only [Function.comp_apply] at *
    rw [map_add,map_add,map_add,hx,hy]
  | tmul =>
    rw [Function.comp_apply, IsPushout.cancelBaseChange_symm_tmul,
      LinearMap.liftBaseChange_tmul, tensorH1CotangentOfFlat_tmul,
      IsScalarTower.algebraMap_smul]

private theorem reflect_aux (P : Type*) [CommRing P] [Algebra T P] [Algebra S P]
    [Algebra (D) P] [IsScalarTower T (D) P] [IsScalarTower S (D) P]
    (M : Submonoid (D)) [IsLocalization M P] [Module.FaithfullyFlat S P]
    [IsLocalRing S] [EssFiniteType R S] [FormallySmooth T P] :
    FormallySmooth R S := by
  have : FormallyEtale (D) P := .of_isLocalization M
  rw [formallySmooth_iff]
  constructor
  · let e : P ⊗[S] Ω[S⁄R] ≃ₗ[P] Ω[P⁄T] :=
      (AlgebraTensorModule.cancelBaseChange S (D) P P _).symm ≪≫ₗ
      (KaehlerDifferential.tensorKaehlerEquiv R T S (D)).baseChange _ P _ _ ≪≫ₗ
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale T (D) P
    have : Module.Flat P (P ⊗[S] Ω[S⁄R]) := Module.Flat.of_linearEquiv e
    have := Module.Flat.of_flat_tensorProduct S Ω[S⁄R] P
    have : Module.Free S Ω[S⁄R] := Module.free_of_flat_of_isLocalRing
    infer_instance
  · let e : P ⊗[S] H1Cotangent R S ≃ₗ[P] H1Cotangent T P :=
      (AlgebraTensorModule.cancelBaseChange S (D) P P _).symm ≪≫ₗ
      (h1Equiv R S T).baseChange _ P _ _ ≪≫ₗ
      tensorH1CotangentOfIsLocalization T P M
    have := e.subsingleton
    exact Module.FaithfullyFlat.lTensor_reflects_triviality S P _

end Algebra

namespace RingHom

open TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

lemma LocalizedPushout.formallySmooth
    {R S T P : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing P]
    [IsLocalRing S] {f : R →+* S} {g : R →+* T}
    {i : S →+* P} {j : T →+* P}
    (sq : LocalizedPushout f g i j)
    (a : f.EssFiniteType) (b : g.Flat) (c : i.FaithfullyFlat)
    (h : j.FormallySmooth) : f.FormallySmooth := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := i.toAlgebra
  let := j.toAlgebra
  let := (tensorDesc (R := R) j i sq.flip.comm).toAlgebra
  obtain ⟨M,hM⟩ := sq.flip.localization
  have : IsScalarTower T (T ⊗[R] S) P :=
    .of_algebraMap_eq' (tensorDesc_inl _).symm
  have : IsScalarTower S (T ⊗[R] S) P :=
    .of_algebraMap_eq' (tensorDesc_inr _).symm
  have : Algebra.EssFiniteType R S := a
  have : Module.Flat R T := b
  have : Module.FaithfullyFlat S P := c
  have : Algebra.FormallySmooth T P := h
  exact Algebra.reflect_aux R S T P M

end RingHom

open CategoryTheory _root_.AlgebraicGeometry

namespace CategoryTheory.IsPullback

/-- Smoothness reflected at a point by flat base change. -/
public lemma smoothAt_of_flat {X Y P S : Scheme} {f : X ⟶ S} {g : Y ⟶ S}
    {i : P ⟶ X} {j : P ⟶ Y}
    (sq : IsPullback i j f g) [Flat g] {p : P}
    (fp : f.FPAt (i p)) (sm : j.SmoothAt p) : f.SmoothAt (i p) := by
  have : Flat i := MorphismProperty.of_isPullback sq.flip inferInstance
  refine ⟨fp,(sq.localizedPushout_mapOs p).formallySmooth fp.essFiniteType ?_ ?_ sm.formal⟩
  · suffices ∀ y z (e : g y = z), (g.mapOs' y z e).Flat from this _ _ _
    rintro y _ rfl
    exact Flat.stalkMap g y
  · let := (i.mapOs p).toAlgebra
    have : IsLocalHom (algebraMap (X.Os (i p)) (P.Os p)) :=
      inferInstanceAs (IsLocalHom (i.mapOs p))
    have : Module.Flat (X.Os (i p)) (P.Os p) := Flat.stalkMap i p
    exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.Scheme.Hom

/-- Smoothness also descends to a local retract. -/
public lemma smoothAt_of_ptOs {X Y S : Scheme} {f : X ⟶ S}
    (g : Y ⟶ X) [Smooth (g ≫ f)] {x : X} (fp : f.FPAt x)
    (y : Y.pt (X.Os x)) (hy : g.pt y = X.ptOs x) : f.SmoothAt x := by
  refine Coord.smoothAt (Coord.of_lift Empty.elim fp ?_)
  intro _ _ _ _ _ _ p _ sur sq r a ha e _ _
  have b : g.pt (y.map (a.evalOs' x ha)) = a := by rw [pt.pt_map,hy,a.ptOs_map_evalOs']
  obtain ⟨z,hz,k⟩ := ((g ≫ f).smoothAt _).lift sur ⟨2, sq⟩ (a := y.map (a.evalOs' x ha))
    (r := r) rfl (by rw [pt.pt_comp,b,e])
  exact ⟨g.pt z,by rw [← pt.pt_map,hz,b],by rw [← pt.pt_comp,k],fun i => i.elim⟩

end AlgebraicGeometry.Scheme.Hom
