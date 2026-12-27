module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph.GraphCover.Cover
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph.GraphCover.Radial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Locus
import Mathlib.Topology.Algebra.Polynomial
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Loops of a complex affine curve via Noether normalization
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph
open Common TruncPath Set AlgebraicGeometry CategoryTheory

open scoped Common.Analytic nonZeroDivisors

namespace GraphCover

/-- Generic étaleness. -/
theorem generic (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [IsDomain A] [IsDomain B] [FaithfulSMul A B]
    [IsNoetherianRing A] [CharZero A] :
    ∃ s : B, s ≠ 0 ∧ Algebra.Etale A (Localization.Away s) := by
  have : Algebra.IsEtaleAt A (⊥ : Ideal B) := by
    change Algebra.FormallyEtale A (Localization (⊥ : Ideal B).primeCompl)
    rw [show (⊥ : Ideal B).primeCompl = B⁰ by
      ext x; exact mem_nonZeroDivisors_iff_ne_zero.symm]
    change Algebra.FormallyEtale A (FractionRing B)
    let := FractionRing.liftAlgebra A (FractionRing B)
    have := FractionRing.isScalarTower_liftAlgebra A (FractionRing B)
    have : FiniteDimensional (FractionRing A) (FractionRing B) := inferInstance
    have : Algebra.FormallyEtale (FractionRing A) (FractionRing B) := .of_isSeparable ..
    have : Algebra.FormallyEtale A (FractionRing A) := .of_isLocalization A⁰
    exact .comp A (FractionRing A) (FractionRing B)
  have : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.exists_etale_of_isEtaleAt (R:=A) (⊥ : Ideal B)

open Sch

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B]

abbrev obj (A : Type) [CommRing A] [Algebra ℂ A] := spec (algebraMap ℂ A)
abbrev pts (A : Type) [CommRing A] [Algebra ℂ A] := (obj A).pt (.id ℂ)

variable (A B) in
def res : obj B ⟶ obj A :=
  specMap (algebraMap A B) (IsScalarTower.algebraMap_eq ℂ A B).symm

def π (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] : pts B → pts A :=
  (res A B).app _

variable (A B)

theorem local_π [Algebra.Etale A B] : IsLocalHomeomorph (π A B) := by
  have : Etale (res A B).scheme.left :=
    (prop_specMap (@Etale) _).mpr
      (HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance))
  exact (res A B).isLocalHomeomorph_app _

theorem good_π (s : B) [Algebra.Etale A (Localization.Away s)] :
    IsLocalHomeomorphOn (π A B) {x | x.val s ≠ 0} := by
  let L := Localization.Away s
  have e : π A B ∘ π B L = π A L := by
    funext x
    apply Subtype.ext
    change (x.val.comp _).comp _ = x.val.comp (algebraMap A L)
    rw [RingHom.comp_assoc,← IsScalarTower.algebraMap_eq]
  have : Algebra.Etale B L := .of_isLocalizationAway s
  have h := IsLocalHomeomorphOn.of_comp_right (s:=univ)
    (e.symm ▸ (local_π A L).isLocalHomeomorphOn)
    (local_π B L).isLocalHomeomorphOn
  intro x (hx : x.val s ≠ 0)
  let f : L →+* ℂ := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hx)
  have m : f.comp (algebraMap B L) = x.val := RingHom.ext (IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hx))
  have w : f.comp (algebraMap ℂ L) = RingHom.id ℂ := by
    rw [IsScalarTower.algebraMap_eq ℂ B L, ← RingHom.comp_assoc,m,x.prop]
  exact h x ⟨⟨f,w⟩,trivial,Subtype.ext m⟩

theorem finite_π [LocallyOfFiniteType (obj B).scheme.hom] [Module.Finite A B] :
    IsProperMap (π A B) ∧ ∀ x, (π A B ⁻¹' {x}).Finite := by
  let f := res A B
  have : IsFinite f.scheme.left :=
    (prop_specMap (@IsFinite) _).mpr
      ((IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance))
  refine ⟨f.isProperMap_app _,fun x ↦ ?_⟩
  refine ((f.scheme.left.finite_preimage_singleton ((obj A).support x)).preimage
    (support_injective (X:=obj B)).injOn).subset ?_
  intro z (hz : f.app _ z = x)
  change f.scheme.left _ = (obj A).support x
  rw [← support_app,hz]

abbrev R := Polynomial ℂ

def plane : pts R ≃ₜ ℂ where
  toFun x := x.val Polynomial.X
  invFun z := ⟨Polynomial.evalRingHom z,RingHom.ext fun _ ↦ Polynomial.eval_C⟩
  left_inv x := Subtype.ext (Polynomial.ringHom_ext
    (fun a ↦ Polynomial.eval_C.trans (RingHom.congr_fun x.prop a).symm)
    Polynomial.eval_X)
  right_inv _ := Polynomial.eval_X
  continuous_toFun := continuous_spec_iff.mp continuous_id _
  continuous_invFun := continuous_spec_iff.mpr fun _ ↦ Polynomial.continuous _

/-- If a space is homeomorphic to points of a finite algebra domain
over the line, produce a finite branched cover of the plane. -/
theorem affine {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [LocallyOfFiniteType (obj B).scheme.hom] [IsDomain B]
    [Algebra R B] [IsScalarTower ℂ R B]
    [Module.Finite R B] [FaithfulSMul R B] (e : Y ≃ₜ pts B) :
    ∃ (p : Y → ℂ) (D : Set ℂ), D.Finite ∧ FiniteCover p D := by
  let p := plane ∘ π R B ∘ e
  obtain ⟨hp,hf⟩ := finite_π R B
  have proper : IsProperMap p := plane.isProperMap.comp (hp.comp e.isProperMap)
  have fin z : (p ⁻¹' {z}).Finite :=
    ((hf (plane.symm z)).preimage e.injective.injOn).subset
      fun _ h ↦ plane.eq_symm_apply.mpr h
  obtain ⟨s,ns,_⟩ := generic R B
  obtain ⟨b,d,nd,h⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul R (1:B) ns
  rw [Algebra.smul_def,mul_one] at h
  refine ⟨p,_,_root_.Polynomial.finite_setOfPred_isRoot nd,proper,fin,
    (proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun z _ ↦ fin z) ?_).isCoveringMap_restrictPreimage⟩
  refine plane.isLocalHomeomorph.isLocalHomeomorphOn.comp
    ((good_π R B s).comp e.isLocalHomeomorph.isLocalHomeomorphOn ?_) (mapsTo_univ ..)
  intro y hy bad
  apply hy
  change (plane.symm (plane (π R B (e y)))).val d = 0
  rw [plane.symm_apply_apply]
  change (e y).val (algebraMap R B d) = 0
  rw [h,map_mul,bad,zero_mul]

theorem dim_one {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [LocallyOfFiniteType (obj B).scheme.hom] [Algebra.FiniteType ℂ B] [IsDomain B]
    (dim : ringKrullDim B = 1) (e : Y ≃ₜ pts B) :
    ∃ (p : Y → ℂ) (D : Set ℂ), D.Finite ∧ FiniteCover p D := by
  obtain ⟨n,u,inj,fin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  have d := (Dimension.normalization ℂ n u.toRingHom inj fin).symm.trans dim
  have : n = 1 := by exact_mod_cast d
  subst n
  let iso := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
  let f := u.comp iso.toAlgHom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ R B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (inj.comp iso.injective)
  have : Module.Finite R B := fin.comp iso.toRingEquiv.finite
  exact affine B e

/-- Strip cover of a smooth connected complex affine curve. -/
public theorem curve_strips (X : Sch ℂ) [X.IsAffineCurve] :
    HasStrips (X.pts ℂ) := by
  have := GeometricallyConnected.connectedSpace X.scheme.hom X.scheme.hom.isOpenMap
  have := SmoothIntegral.integral X.scheme.hom
  have := isAffine_of_isAffineHom X.scheme.hom
  have := X.t2Space_pt (.id ℂ)
  have := X.connected_pt (.id ℂ)
  obtain ⟨a⟩ : Nonempty (X.pt (.id ℂ)) := inferInstance
  obtain ⟨c,hc⟩ := exists_affChart_opens (X:=X) ⊤ (isAffineOpen_top _)
  let := c.a.toAlgebra
  have := c.nontrivial (p:=X.support a) (by rw [hc]; trivial)
  have : Algebra.FiniteType ℂ c.S := c.finiteType
  have : LocallyOfFiniteType (obj c.S).scheme.hom := by
    change LocallyOfFiniteType (spec c.a).scheme.hom
    rw [← Over.w c.hom.scheme]
    infer_instance
  have d : ringKrullDim c.S = 1 := by rw [c.dim,X.dim_eq 1]; norm_num
  let e := (c.isOpenEmbedding (.id ℂ)).isEmbedding.toHomeomorphOfSurjective
    (fun x ↦ (c.contains_iff_range x).mp
      ((c.contains_iff x).mpr (by rw [hc]; trivial)))
  obtain ⟨p,D,fin,P⟩ := dim_one c.S d e.symm
  exact finite_strips P fin

/-- The topological fundamental group of a smooth connected
complex affine curve is free of finite rank. -/
public theorem loop_free (X : Sch ℂ) [X.IsAffineCurve] (a : X.pts ℂ) :
    ∃ n, Nonempty (FreeGroup (Fin n) ≃* Loop a) := by
  have := GeometricallyConnected.connectedSpace X.scheme.hom X.scheme.hom.isOpenMap
  have := X.connected_pt (.id ℂ)
  have := X.pathConnected_pt (.id ℂ)
  have := X.t2Space_pt (.id ℂ)
  exact (curve_strips X).free a

end GraphCover

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CommonGraph
