module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Spread.Line.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Complement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadSmooth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback
import Mathlib.RingTheory.Etale.Field

/-!
# Filling the punctures

After shrinking base, the closed reduced complement of a principal open
in the line is étale. Thus on a smooth family the preimage is again smooth.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry BSD.Common BSD.Plate
open Polynomial
open scoped TensorProduct nonZeroDivisors

namespace BSD.Weight.Spread.Line

variable {A : Type} [CommRing A]

section Ring

variable {K : Type} [Field K] {B : Type} [CommRing B]

-- As in Algebra.FormallyEtale.of_formallyUnramified_of_field.
attribute [local instance] Ideal.Quotient.field in
private theorem finite_etale [CharZero K] [Algebra K B] [Module.Finite K B] [IsReduced B] :
    Algebra.Etale K B := by
  have : IsArtinianRing B := .of_finite K B
  have (I : MaximalSpectrum B) : Algebra.FormallyEtale K (B ⧸ I.asIdeal) := by
    rw [Algebra.FormallyEtale.iff_isSeparable]
    infer_instance
  exact ⟨.of_equiv ((IsArtinianRing.equivPi B).restrictScalars K).symm,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem generic_etale [IsDomain A] [Algebra A K] [IsFractionRing A K] [CharZero K]
    [Algebra A B] [IsReduced B]
    {x : B} (hx : Algebra.adjoin A {x} = ⊤) (P : A[X]) (hp : P ≠ 0) (h : aeval x P = 0) :
    Algebra.Etale K (K ⊗[A] B) := by
  let i : B →ₐ[A] K ⊗[A] B := Algebra.TensorProduct.includeRight
  have ha : Algebra.adjoin K {i x} = ⊤ := by
    simpa [i] using Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) _ hx
  have hi : IsAlgebraic K (i x) := by
    refine ⟨P.map (algebraMap A K), (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).mpr hp, ?_⟩
    rw [aeval_map_algebraMap, aeval_algHom_apply, h, map_zero]
  have : Module.Finite K (K ⊗[A] B) := by
    have hh := hi.isIntegral.fg_adjoin_singleton
    rw [ha] at hh
    exact ⟨hh⟩
  have := isReduced_localizationPreserves (Algebra.algebraMapSubmonoid B A⁰) (K ⊗[A] B) inferInstance
  exact finite_etale


private theorem generic_spec [IsDomain A] [Algebra A K] [IsFractionRing A K] [CharZero K]
    [Algebra A B] [IsReduced B]
    {x : B} (hx : Algebra.adjoin A {x} = ⊤) (P : A[X]) (hp : P ≠ 0) (h : aeval x P = 0) :
    Etale ((Sch.spec (algebraMap A B)).bc (algebraMap A K)).scheme.hom := by
  let e := Sch.specBcTensor (AlgEquiv.refl (R := K) (A₁ := K ⊗[A] B))
  have := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
  rw [← Over.w e.hom.scheme,
    MorphismProperty.cancel_left_of_respectsIso (P := @Etale)]
  exact (Sch.prop_model_iff (@Etale) (Sch.specModel _) _).mp
    (HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr (generic_etale hx P hp h)))

end Ring

variable [IsDomain A] [CharZero A]

private theorem cap (P : A[X]) (hp : P ≠ 0) :
    ∃ (Z : Sch A) (i : Z ⟶ (base A).space), IsClosedImmersion i.scheme.left ∧
      (∀ {F : Type} [Field F] {a : A →+* F} (x : (base A).space.pt a),
        x ∈ Set.range ((notch P).hom.app a) ↔ x ∉ Set.range (i.app a)) ∧
      Etale (Z.bc (algebraMap A (FractionRing A))).scheme.hom := by
  let J := (Ideal.span {P}).radical
  let j := Ideal.Quotient.mkₐ A J
  have hj : j.toRingHom.comp C = algebraMap _ _ := j.comp_algebraMap
  have hjp : j P = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.le_radical (Ideal.subset_span rfl))
  have : _root_.IsReduced (A[X] ⧸ J) :=
    J.isRadical_iff_quotient_reduced.mp (Ideal.radical_isRadical _)
  refine ⟨Sch.spec (algebraMap A (A[X] ⧸ J)), Sch.specMap _ hj,
    (Sch.prop_specMap _ hj).mpr (IsClosedImmersion.spec_of_surjective _
      Ideal.Quotient.mk_surjective), ?_, generic_spec (x := j X) ?_ P hp ?_⟩
  · intro F _ a x
    rw [range_notch, isUnit_iff_ne_zero]
    apply not_congr
    constructor
    · intro h
      let y := Ideal.Quotient.lift J x.1 (by
        rintro Q ⟨n,hn⟩
        obtain ⟨R,e⟩ := Ideal.mem_span_singleton.mp hn
        have : x.1 Q ^ n = 0 := by rw [← map_pow,e,map_mul,h,zero_mul]
        exact eq_zero_of_pow_eq_zero this)
      exact ⟨⟨y, by rw [← hj, ← RingHom.comp_assoc]; exact x.property⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      change z.1 (j P) = _
      rw [hjp,map_zero]
  · rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine top_unique fun z _ => ?_
    obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Q, show aeval (j X) Q = _ by rw [aeval_algHom_apply, aeval_X_left]; rfl⟩
  · rw [aeval_algHom_apply, aeval_X_left]
    exact hjp

variable [IsNoetherianRing A]

private theorem shrinkCap (P : A[X]) (hp : P ≠ 0) :
    ∃ x : A, x ≠ 0 ∧
      let a := algebraMap A (Localization.Away x)
      ∃ (Y : QP (Localization.Away x)) (i : Y ⟶ (base A).bc a),
        Y.Dim 0 ∧ QP.Complement i ((notch P).bc a) := by
  obtain ⟨Z,i,hi,hr,he⟩ := cap P hp
  have : QuasiCompact Z.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  have : LocallyOfFiniteType Z.scheme.hom := by rw [← Over.w i.scheme]; infer_instance
  obtain ⟨⟨x,hx⟩,hx'⟩ :=
    (spreadable_etale.obj (RingNet.locBase _ A⁰) Z.fp_of_ft he).exists
  refine ⟨x, nonZeroDivisors.ne_zero hx, ?_⟩
  intro a
  change Etale (Z.bc a).scheme.hom at hx'
  have hj := Sch.prop_bc _ i hi a
  have hq : QuasiCompact (Z.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (Z.isPullback_bc a) inferInstance
  exact ⟨⟨Z.bc a, inferInstance, hq, ((base A).bc a).qp.of_immersion (i.bc a)⟩, ⟨i.bc a⟩,
    (Etale.iff_smoothOfRelativeDimension_zero _).mp hx',
    hj, (notch P).prop_bc (@IsOpenImmersion) inferInstance a,
    fun {_} _ {s} x => hr (a := s.comp a) x⟩

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

/-- Fill back punctures: the difference `total Y` minus `rayTotal` is smooth
of relative dimension one less, after localizing at some nonzero `x`. -/
public theorem fill (P : A[X]) (hp : P ≠ 0) {Y : QP A[X]} {n : ℕ} (h : Y.Dim n) :
    ∃ x : A, x ≠ 0 ∧
      let a := algebraMap A (Localization.Away x)
      ∃ (Z : QP (Localization.Away x)) (i : Z ⟶ (total Y).bc a),
        Z.Dim n ∧ QP.Complement i ((rayIncl P Y).bc a) := by
  obtain ⟨x,hx,hc⟩ := shrinkCap P hp
  refine ⟨x,hx,?_⟩
  intro a
  obtain ⟨B,j,hb,hj⟩ := hc
  let f := (proj Y).bc a
  have hf : SmoothOfRelativeDimension n f.hom.scheme.left :=
    (proj Y).prop_bc _ (Y.prop_projAlong _ _ h) _
  have s := QP.fiberSmooth f j (SmoothOfRelativeDimension.smooth n _)
  refine ⟨_,QP.fiberFst s,?_,
    hj.of_pb (QP.fiberSquare s).flip ((ray_pb P Y).bc a).flip⟩
  have := (QP.fiberSquare s).prop _ hf
  rw [QP.Dim, ← Over.w (QP.fiberSnd s).hom.scheme]
  change SmoothOfRelativeDimension (n + 0) _
  infer_instance

end BSD.Weight.Spread.Line

end OAI.NumberTheory.BirchSwinnertonDyer
