module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.EulerLift
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Loc
import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PBEtale
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Completion
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Closed
import OAI.NumberTheory.Transcendence.Deep.Et.LocFlat
import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogAxes

/-!
# Existence of probes

Given a probe, we can lift the coefficients along étale maps
and strict localizations.

Étale neighborhood: take an étale lift over the probe coefficient ring,
then p-adically complete. Stalk: use the strict localization of
that ring, then p-adically complete.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
open OAI.NumberTheory.Transcendence Syn CategoryTheory _root_.AlgebraicGeometry
open CommRingCat (ofHom)

variable {p : ℕ}

private lemma Reduction.ker_eq_span_here {A B : Type} [CommRing A] [CommRing B]
    {f : A →+* B} (h : Reduction p f) :
    RingHom.ker f = Ideal.span {(p : A)} := by
  ext; rw [RingHom.mem_ker, Ideal.mem_span_singleton, h.eq_zero]

private lemma Reduction.basechange {A B C D : CommRingCat}
    {f : A ⟶ B} {u : A ⟶ C} {v : B ⟶ D} {g : C ⟶ D}
    (h : Reduction p f.hom) (sq : IsPushout f u v g) : Reduction p g.hom where
  surjective := sq.surjective_of_surjective h.surjective
  eq_zero := by
    intro x
    rw [← RingHom.mem_ker, sq.ker_map_of_surjective h.surjective,
      h.ker_eq_span_here, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton]

private lemma Reduction.post {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} (h : Reduction p f) (g : B →+* C) (e : Function.Bijective g) :
    Reduction p (g.comp f) :=
  ⟨e.surjective.comp h.surjective, by intro; rw [RingHom.comp_apply,
    map_eq_zero_iff _ e.injective, h.eq_zero]⟩

variable {A B : Type} [CommRing A] [CommRing B]

private lemma Reduction.app {f : A →+* B} (h : Reduction p f) :
    Reduction p ((Sp.map f).app ⊤).hom := by
  have sq : IsPushout (ofHom f) (Scheme.ΓSpecIso _).inv (Scheme.ΓSpecIso _).inv (Sp.map f).appTop :=
    .of_vert_isIso ⟨ConcreteCategory.hom_ext _ _ fun x => (Sp.appTop_map_global f x).symm⟩
  exact Reduction.basechange h sq

private lemma flat_cast_reg {f : A →+* B} (hf : f.Flat) (h : IsRegular (p : A)) :
    IsRegular (p : B) := by
  let := f.toAlgebra
  have : Module.Flat A B := hf
  rw [← map_natCast (algebraMap A B), ← isLeftRegular_iff_isRegular]
  exact IsSMulRegular.of_flat h.left

namespace EulerLift

variable [Fact p.Prime] {R k S : Type} [CommRing R] [CommRing k] [CommRing S]
  {π : R →+* k} {L : CoordBase p π} {r : k →+* S} (X : EulerLift L r)

private lemma closed : IsClosedImmersion (Sp.map X.ρ) :=
  IsClosedImmersion.spec_of_surjective (ofHom X.ρ) X.reduction.surjective

include X in
lemma etale (i : S →+* B) [Etale (Sp.map i)] :
    Nonempty (EulerLift L (i.comp r)) := by
  have := X.closed
  obtain ⟨Y,g,j,_,_,sq⟩ := OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.etale_affine_lift (Sp.map i) (Sp.map X.ρ)
  have red := Reduction.basechange X.reduction.app
    (isPushout_appTop_of_isPullback sq.flip)
  have reg : IsRegular (p : Γ(Y, ⊤)) := flat_cast_reg g.flat_appTop
    (flat_cast_reg (RingHom.Flat.of_bijective (f := Sp.global.toRingHom) Sp.global.bijective) X.regular)
  exact exists_of_lift (X.pb.etaleSp i) (La.CP.regular p reg)
    (La.CP.reduction_red1 p (red.post (Sp.global (R := B)).symm.toRingHom Sp.global.symm.bijective))

include X in
lemma stalk [EtIntegralBC.{0}] (x : (Sp S).GeomPt) :
    Nonempty (EulerLift L (x.locPoint.toRingHom.comp r)) := by
  let f := Sp.map X.ρ
  have : IsClosedImmersion f := X.closed
  let y := x.push f
  have red := Reduction.basechange X.reduction.app
    (y.pushout_fiber f (isAffineOpen_top _) trivial)
  let ev : y.FiberRing f →+* x.O := Pi.evalRingHom _ (x.taut f)
  let : Unique (y.Lift f) := ⟨⟨x.taut f⟩, fun _ => Subsingleton.elim ..⟩
  have bij : Function.Bijective ev :=
    (Equiv.piUnique (fun t : y.Lift f => t.up.O)).bijective
  have flat : (Sp.pre y.locMap).Flat :=
    (HasRingHomProperty.Spec_iff (P := @Flat) (φ := ofHom (Sp.pre y.locMap))).mp (by
      change Flat (Sp.map _)
      rw [Sp.map_pre]; infer_instance)
  exact exists_of_lift (X.pb.stalk x)
    (La.CP.regular p (flat_cast_reg flat X.regular))
    (La.CP.reduction_red1 p (red.post ev bij))

end EulerLift
end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
