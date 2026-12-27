module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Stable

/-!
# The additive and multiplicative groups; split tori
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace GS

private lemma affineProperties (G : GS R) (m : G.Model)
    [Smooth m.obj.hom] [IsAffine m.obj.left] :
    G.IsSmooth ∧ G.FiniteType ∧ G.Separated :=
  ⟨⟨m,inferInstance⟩,⟨m,inferInstance,inferInstance⟩,⟨m,inferInstance⟩⟩

private lemma spSmooth [Algebra R S] [Algebra.Smooth R S] :
    Smooth (spMap (algebraMap R S)) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)

local instance : Algebra.Smooth R (Polynomial R) := {}

private lemma ga_props : (Ga R).IsSmooth ∧ (Ga R).FiniteType ∧ (Ga R).Separated := by
  have : IsAffine (Ga.model R).obj.left := inferInstanceAs (IsAffine (Spec (.of (Polynomial R))))
  have : Smooth (Ga.model R).obj.hom := spSmooth (S := Polynomial R)
  exact affineProperties (Ga R) (Ga.model R)

private lemma gm_props : (Gm R).IsSmooth ∧ (Gm R).FiniteType ∧ (Gm R).Separated := by
  have : IsAffine (Gm.model R).obj.left :=
    inferInstanceAs (IsAffine (Spec (.of (LaurentPolynomial R))))
  have : Algebra.Smooth (Polynomial R) (LaurentPolynomial R) :=
    .of_isLocalization_Away Polynomial.X
  have : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    .of_algebraMap_eq fun r => by
      rw [LaurentPolynomial.algebraMap_eq_toLaurent]
      exact (Polynomial.toLaurent_C r).symm
  have := Algebra.Smooth.comp R (Polynomial R) (LaurentPolynomial R)
  have : Smooth (Gm.model R).obj.hom := spSmooth (S := LaurentPolynomial R)
  exact affineProperties (Gm R) (Gm.model R)

lemma geomInt_of_models (G : GS R)
    (h : ∀ {K : Type} [Field K] (a : R →+* K),
      ∃ m : (G.bc a).Model, AlgebraicGeometry.IsIntegral m.obj.left) :
    GeometricallyIntegral G.scheme.hom := by
  constructor
  have : ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0} :=
    ⟨fun e h => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
  refine geometrically_iff_of_isClosedUnderIsomorphisms.mpr (fun K _ x => ?_)
  obtain ⟨a,rfl⟩ : ∃ a, spMap a = x := ⟨_, spMap_spPreimage _⟩
  obtain ⟨m,hm⟩ := h a
  change AlgebraicGeometry.IsIntegral (G.model.bc a).obj.left
  exact AlgebraicGeometry.IsIntegral.of_isIso
    (Sch.compareModel m (G.model.bc a)).hom.left

instance : (Ga R).IsSmooth := ga_props.1
instance : (Ga R).FiniteType := ga_props.2.1
instance : (Ga R).Separated := ga_props.2.2

lemma Ga.geomInt : GeometricallyIntegral (Ga R).scheme.hom := by
  apply geomInt_of_models
  intro K _ a
  refine ⟨Ga.model K, ?_⟩
  change AlgebraicGeometry.IsIntegral (Spec (.of (Polynomial K)))
  infer_instance

instance : (Ga R).GeomConnected := by
  have := Ga.geomInt (R := R)
  exact ⟨(Ga R).model, geomConn_of_geomInt _⟩

instance : (Gm R).IsSmooth := gm_props.1
instance : (Gm R).FiniteType := gm_props.2.1
instance : (Gm R).Separated := gm_props.2.2

lemma Gm.geomInt : GeometricallyIntegral (Gm R).scheme.hom := by
  apply geomInt_of_models
  intro K _ a
  refine ⟨Gm.model K, ?_⟩
  change AlgebraicGeometry.IsIntegral (Spec (.of (LaurentPolynomial K)))
  infer_instance

instance : (Gm R).GeomConnected := by
  have := Gm.geomInt (R := R)
  exact ⟨(Gm R).model, geomConn_of_geomInt _⟩

def prodIso {G H G' H' : GS R} (e : G ≅ G') (f : H ≅ H') :
    G.prod H ≅ G'.prod H' :=
  isoOfBijective (prodMap e.hom f.hom) (fun a =>
    ((isoPt e a).toEquiv.prodCongr (isoPt f a).toEquiv).bijective)

def piUnit (G : GS R) : G ≅ pi (fun _ : Unit => G) :=
  isoOfBijective (piLift fun _ => 𝟙 G) (fun _ =>
    ⟨fun _ _ h => congrFun h (), fun y => ⟨y (),rfl⟩⟩)

lemma Split.prod {G H : GS R} (h : G.Split) (h' : H.Split) : (G.prod H).Split := by
  obtain ⟨m,⟨e⟩⟩ := h
  obtain ⟨n,⟨f⟩⟩ := h'
  let u : splitTorus R (Fin m ⊕ Fin n) ⟶ GS.prod (splitTorus R (Fin m)) (splitTorus R (Fin n)) :=
    prodLift (piLift fun i => piπ (fun _ : Fin m ⊕ Fin n => Gm R) (.inl i)) (piLift fun i => piπ (fun _ : Fin m ⊕ Fin n => Gm R) (.inr i))
  have hu : ∀ {S} [CommRing S] (a : R →+* S), Function.Bijective (u.app a) := by
    intro S _ a
    exact (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) ((Gm R).pt a)).bijective
  exact Split.of_pi (prodIso e f ≪≫ (isoOfBijective u hu).symm)

lemma Split.of_iso {G H : GS R} (e : G ≅ H) (h : H.Split) : G.Split := by
  obtain ⟨m,⟨f⟩⟩ := h
  exact ⟨m, ⟨e ≪≫ f⟩⟩

variable {K : Type} [Field K]

lemma IsTorus.of_iso {G H : GS K} (e : G ≅ H) [h : H.IsTorus] : G.IsTorus where
  smooth := .of_iso e
  finiteType := .of_iso e
  geomConnected := .of_iso e
  geometric_split a := .of_iso ((baseChange a).mapIso e) (h.geometric_split a)

lemma IsSplitTorus.of_iso {G H : GS K} (e : G ≅ H) [h : H.IsSplitTorus] :
    G.IsSplitTorus :=
  { toIsTorus := .of_iso e, split := .of_iso e h.split }

instance : (Gm K).IsSplitTorus :=
  .of_split _ (.of_pi (piUnit _))

instance (G H : GS K) [hg : G.IsTorus] [hh : H.IsTorus] : (G.prod H).IsTorus where
  smooth := inferInstance
  finiteType := inferInstance
  geomConnected := inferInstance
  geometric_split a := .prod (hg.geometric_split a) (hh.geometric_split a)

instance (G H : GS K) [hg : G.IsSplitTorus] [hh : H.IsSplitTorus] :
    (G.prod H).IsSplitTorus where
  split := hg.split.prod hh.split

instance {ι : Type} [Finite ι] (G : ι → GS K) [h : ∀ i, (G i).IsTorus] :
    (pi G).IsTorus :=
  pi_property IsTorus (fun e _ => .of_iso e) inferInstance
    (fun _ _ => by infer_instance) G h

instance {ι : Type} [Finite ι] (G : ι → GS K) [h : ∀ i, (G i).IsSplitTorus] :
    (pi G).IsSplitTorus :=
  pi_property IsSplitTorus (fun e _ => .of_iso e) inferInstance
    (fun _ _ => by infer_instance) G h

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
