module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Unramified.Field

/-!
# Compactification

Use a generically étale projection to P¹, extended globally. Zariski's
main theorem factors it via an open immersion into the relative
normalization. The latter is the normalization in the function field,
hence finite and Dedekind (via separability); thus again smooth.

Also proves geomIntAC: locally FT integral over AC ⇒ geometrically integral.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


namespace CurveNormalization

variable {X Y : Scheme.{0}}

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

theorem normal_sections (h : ∀ p, IsIntegrallyClosed (X.presheaf.stalk p))
    (U : X.Opens) [nen : Nonempty U] :
    IsIntegrallyClosedIn Γ(X,U) X.functionField := by
  refine isIntegrallyClosedIn_iff.mpr
    ⟨X.germToFunctionField_injective U, fun {x} hx => ?_⟩
  have a (i : U) :
      ∃ (V : X.Opens) (_ : V ≤ U) (_ : i.val ∈ V) (s : Γ(X,V))
        (m : genericPoint X ∈ V), X.presheaf.germ _ _ m s = x := by
    have := functionField_isScalarTower X U i
    obtain ⟨t,e⟩ := (isIntegrallyClosed_iff _).mp (h i) hx.tower_top
    obtain ⟨W,hi,t,rfl⟩ := X.presheaf.exists_germ_eq t
    refine ⟨W ⊓ U, inf_le_right, ⟨hi,i.2⟩, X.presheaf.map
        (homOfLE inf_le_left).op t,
      (genericPoint_specializes i.val).mem_open (W ⊓ U).isOpen ⟨hi,i.2⟩, ?_⟩
    have : Nonempty W := ⟨⟨_,hi⟩⟩
    rw [X.algebraMap_germ_eq_germToFunctionField] at e
    exact (X.presheaf.germ_res_apply ..).trans e
  choose V le mem s m eq using a
  have cover : U ≤ iSup V := fun p hp => TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨p,hp⟩,mem _⟩
  have comp : TopCat.Presheaf.IsCompatible X.presheaf V s := by
    intro i j
    apply germ_injective_of_isIntegral X (U := V i ⊓ V j) (genericPoint X) ⟨m i,m j⟩
    rw [X.presheaf.germ_res_apply,X.presheaf.germ_res_apply,eq,eq]
  obtain ⟨t,r,-⟩ := X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (le i)) cover s comp
  let i : U := nen.some
  refine ⟨t,(X.presheaf.germ_res_apply (homOfLE (le i)) _ (m i) t).symm.trans ?_⟩
  exact (congrArg _ (r i)).trans (eq i)

def DV (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] : Prop :=
  ∀ p : X, p ≠ genericPoint X → IsDiscreteValuationRing (X.presheaf.stalk p)

theorem dedekind_sections [IsLocallyNoetherian X] (h : DV X) (U : X.Opens)
    [Nonempty U] (hU : IsAffineOpen U) :
    IsDedekindDomain Γ(X,U) := by
  have hn : IsNoetherianRing Γ(X,U) :=
    IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
    ⟨hn, fun P hP hp => ?_⟩
  let p : Spec Γ(X,U) := ⟨P,hp⟩
  have ne : p ≠ genericPoint (Spec Γ(X,U)) := by
    rw [genericPoint_eq_bot_of_affine]
    exact fun e => hP (congrArg PrimeSpectrum.asIdeal e)
  have := h (hU.fromSpec p) (by
    rw [← genericPoint_eq_of_isOpenImmersion hU.fromSpec]
    exact (hU.fromSpec.isOpenEmbedding.injective.ne ne))
  let e := (asIso (hU.fromSpec.stalkMap p) ≪≫ Spec.stalkIso _ p).commRingCatIsoToRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e


private theorem algebra (A B F L : Type) [CommRing A] [CommRing B]
    [IsDedekindDomain A] [IsDomain B] [Algebra A B]
    [Field F] [Field L] [Algebra A F] [Algebra A L] [Algebra F L]
    [IsScalarTower A F L] [IsFractionRing A F] [Algebra B L] [IsScalarTower A B L]
    [IsIntegrallyClosedIn B L] [Algebra.FormallyUnramified F L] [Algebra.EssFiniteType F L] :
    let C := integralClosure A B
    Module.Finite A C ∧ IsDedekindDomain C := by
  intro C
  have := Algebra.FormallyUnramified.isSeparable F L
  have : Module.Finite F L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn A C B L
  exact ⟨IsIntegralClosure.finite A F L C, IsIntegralClosure.isDedekindDomain A F L C⟩


variable (f : X ⟶ Y) [IsLocallyNoetherian Y] [LocallyOfFiniteType f]
include f

structure Good : Prop where
  normal : ∀ p, IsIntegrallyClosed (X.presheaf.stalk p)
  dv : DV Y
  generic : f (genericPoint X) = genericPoint Y
  unram : (f.stalkMap (genericPoint X)).hom.FormallyUnramified

theorem good_affine (h : Good f)
    (U : Y.Opens) [hne : Nonempty U] (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    let C := integralClosure Γ(Y,U) Γ(X,f ⁻¹ᵁ U)
    Module.Finite Γ(Y,U) C ∧ IsDedekindDomain C := by
  have mem : genericPoint Y ∈ U := (genericPoint_specializes
    hne.some.val).mem_open U.isOpen hne.some.prop
  have pre : genericPoint X ∈ f ⁻¹ᵁ U := show f (genericPoint X) ∈ U from h.generic.symm ▸ mem
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨_,pre⟩⟩
  let := (f.app U).hom.toAlgebra
  let : Algebra Γ(Y,U) X.functionField := ((f.app U) ≫ X.germToFunctionField _).hom.toAlgebra
  have : IsScalarTower Γ(Y,U) Γ(X,f ⁻¹ᵁ U) X.functionField := .of_algebraMap_eq' rfl
  have lift (p : Y) (e : f (genericPoint X) = p) (hp : p ∈ U) :
      ∃ i : Y.presheaf.stalk p →+* X.functionField,
        i.FormallyUnramified ∧ i.EssFiniteType ∧
        algebraMap Γ(Y,U) X.functionField = i.comp (Y.presheaf.germ _ _ hp).hom := by
    subst p
    exact ⟨_,h.unram,LocallyOfFiniteType.stalkMap ..,
      congrArg CommRingCat.Hom.hom (f.germ_stalkMap U _ hp).symm⟩
  obtain ⟨i,un,ft,comm⟩ := lift _ h.generic mem
  let : Algebra Y.functionField X.functionField := i.toAlgebra
  have : IsScalarTower Γ(Y,U) Y.functionField X.functionField := .of_algebraMap_eq' comm
  have := dedekind_sections h.dv U hU
  have := normal_sections h.normal (f ⁻¹ᵁ U)
  have := functionField_isFractionRing_of_isAffineOpen Y U hU
  have : Algebra.FormallyUnramified Y.functionField X.functionField := un
  have : Algebra.EssFiniteType Y.functionField X.functionField := ft
  exact algebra _ _ Y.functionField X.functionField


variable [QuasiCompact f] [QuasiSeparated f]

theorem finite (h : Good f) : IsFinite f.fromNormalization where
  finite_app U hU := by
    rcases isEmpty_or_nonempty U with he|hne
    · have : U = ⊥ := le_bot_iff.mp fun x hx => (he.false ⟨x,hx⟩).elim
      subst U
      have : Subsingleton Γ(Y,⊥) := by infer_instance
      have := (f.fromNormalization.app ⊥).hom.codomain_trivial
      exact RingHom.Finite.of_surjective _
        (fun y => ⟨0,Subsingleton.elim ..⟩)
    let := (f.app U).hom.toAlgebra
    rw [f.fromNormalization_app hU,CommRingCat.hom_comp]
    exact RingHom.finite_respectsIso.1
      _ (f.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv
      (RingHom.finite_algebraMap.mpr (good_affine f h U hU).1)


omit f in
private theorem dv_basic {A : Type} [CommRing A] [IsDedekindDomain A]
    (i : Spec (.of A) ⟶ X) [IsOpenImmersion i] {x : X} (hx : x ≠ genericPoint X)
    (mem : x ∈ Set.range i) : IsDiscreteValuationRing (X.presheaf.stalk x) := by
  obtain ⟨p,rfl⟩ := mem
  have ne : p ≠ genericPoint _ :=
    fun e => hx ((congrArg i e).trans (genericPoint_eq_of_isOpenImmersion i))
  rw [genericPoint_eq_bot_of_affine] at ne
  have h : p.asIdeal ≠ ⊥ := fun e => ne (PrimeSpectrum.ext e)
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A h
    (Localization.AtPrime p.asIdeal)
  let e := (asIso (i.stalkMap p) ≪≫ Spec.stalkIso _ p).commRingCatIsoToRingEquiv
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

theorem dv_normalization (h : Good f) : DV f.normalization := by
  intro p hp
  obtain ⟨_,⟨U,hU,rfl⟩,hm,-⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f.fromNormalization p)) isOpen_univ
  have : Nonempty U := ⟨⟨_,hm⟩⟩
  let := (f.app U).hom.toAlgebra
  let A := integralClosure Γ(Y,U) Γ(X,f ⁻¹ᵁ U)
  have : IsDedekindDomain A := (good_affine f h U hU).2
  let i : Spec (.of A) ⟶ f.normalization := f.normalizationOpenCover.f ⟨U,hU⟩
  have : IsOpenImmersion i := inferInstanceAs
    (IsOpenImmersion (f.normalizationOpenCover.f ⟨U,hU⟩))
  have hp' : p ∈ f.fromNormalization ⁻¹ᵁ (⟨U,hU⟩ : Y.affineOpens) := hm
  rw [f.fromNormalization_preimage] at hp'
  exact dv_basic i hp hp'


end CurveNormalization

namespace CurveNormalization

theorem generically_unramified {X Y Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [Nonempty Z] [IrreducibleSpace Y]
    (f : X ⟶ Y) (j : Z ⟶ X) [IsOpenImmersion j] [Etale (j ≫ f)] :
    (f.stalkMap (genericPoint X)).hom.FormallyUnramified ∧ IsDominant f := by
  have : AlgebraicGeometry.IsIntegral Z := isIntegral_of_isOpenImmersion j
  constructor
  · rw [← genericPoint_eq_of_isOpenImmersion j]
    have h := FormallyUnramified.stalkMap (j ≫ f) (genericPoint Z)
    rw [Scheme.Hom.stalkMap_comp,CommRingCat.hom_comp] at h
    exact (RingHom.FormallyUnramified.respectsIso.cancel_right_isIso _ _).mp h
  · have : IsDominant (j ≫ f) :=
      ⟨(j ≫ f).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
    exact .of_comp j f

theorem dv_openIso {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsOpenImmersion f]
    (h : DV Y) : DV X := by
  intro p hp
  have := h (f p) (by
    rw [← genericPoint_eq_of_isOpenImmersion f]
    exact f.isOpenEmbedding.injective.ne hp)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (asIso (f.stalkMap p)).commRingCatIsoToRingEquiv

end CurveNormalization

namespace Sch
open CurveNormalization

variable {K : Type} [Field K] [IsAlgClosed K]



section
open TensorProduct


variable (K)

theorem domainTensor (A T : Type) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] [CommRing T] [IsDomain T] [Algebra K T] :
    IsDomain (A ⊗[K] T) := by
  let b := Module.Free.chooseBasis K T
  let g (f : A →ₐ[K] K) : A ⊗[K] T →ₐ[K] T := Algebra.TensorProduct.lift
    ((Algebra.ofId K T).comp f) (AlgHom.id _ _) (fun _ _ => Commute.all ..)
  have aux (x : A ⊗[K] T) (hx : x ≠ 0) :
      ∃ a : A, a ≠ 0 ∧ ∀ f : A →ₐ[K] K, f a ≠ 0 → g f x ≠ 0 := by
    obtain ⟨c,rfl⟩ := eq_repr_basis_right b x
    have : c ≠ 0 := by rintro rfl; simp at hx
    obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp this
    refine ⟨c i,hi, fun f hf e => hf ?_⟩
    have := congrArg (b.coord i) e
    have hi : i ∈ c.support := Finsupp.mem_support_iff.mpr hi
    simpa [g,Finsupp.sum,← Algebra.smul_def, Finsupp.single_apply,hi] using this
  suffices NoZeroDivisors (A ⊗[K] T) from NoZeroDivisors.to_isDomain _
  constructor
  intro x y e
  contrapose! e
  obtain ⟨a,ha,p⟩ := aux x e.1
  obtain ⟨b,hb,q⟩ := aux y e.2
  let L := Localization.Away (a*b)
  have : Nontrivial L := (IsLocalization.injective L
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero ha hb))).nontrivial
  have : Algebra.FiniteType K L := .trans (S := A) inferInstance inferInstance
  obtain ⟨m,hm⟩ := Ideal.exists_maximal L
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (L ⧸ m)


  let f' : L →ₐ[K] K := IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K m)
  let f := f'.comp (IsScalarTower.toAlgHom K A L)
  have : f (a*b) ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit (a*b)).map f').ne_zero
  rw [map_mul,mul_ne_zero_iff] at this
  exact ne_zero_of_map (show (g f) (x*y) ≠ 0 by
    rw [map_mul]; exact mul_ne_zero (p f this.1) (q f this.2))

end

open Limits

private theorem int_of_dom {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [AlgebraicGeometry.IsIntegral X] :
    AlgebraicGeometry.IsIntegral Y := by
  have := IsSchemeTheoreticallyDominant.isReduced f
  have : IrreducibleSpace Y := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← f.denseRange.closure_range, ← Set.image_univ]
    exact (((irreducibleSpace_def X).mp inferInstance).image f f.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

theorem geomIntAC (X : Sch K) [AlgebraicGeometry.IsIntegral X.scheme.left]
    [LocallyOfFiniteType X.scheme.hom] : GeometricallyIntegral X.scheme.hom := by
  obtain ⟨c,hc⟩ := exists_affChart_nontrivial X
  let j := X.probe c.pt
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty j)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  constructor
  intro L _ g W p q h
  obtain ⟨g,rfl⟩ := Spec.map_surjective g
  let := g.hom.toAlgebra
  let := c.a.toAlgebra
  have : Algebra.FiniteType K c.S := c.finiteType
  have := domainTensor K c.S L
  have : Flat p := MorphismProperty.of_isPullback h.flip inferInstance
  have t := (IsPullback.of_hasPullback j p).paste_vert h
  rw [probe_over] at t
  have := AlgebraicGeometry.IsIntegral.of_isIso (t.isoPullback ≪≫
    pullbackSpecIso K c.S L).inv
  exact int_of_dom (pullback.snd j p)

attribute [local instance] integral_curve proper_curve smooth_dim_curve

section

variable (X : Sch K) [AlgebraicGeometry.IsIntegral X.scheme.left]
    [SmoothOfRelativeDimension 1 X.scheme.hom]

theorem dv_curve : DV X.scheme.left := by
  intro p hp
  obtain ⟨x,rfl⟩ := exists_support_nongeneric hp
  exact inferInstanceAs (IsDiscreteValuationRing (X.stalk (X.support x)))

theorem extend_open_proper_curve {Y Z : Sch K} [IsProper Z.scheme.hom]
    (j : Y ⟶ X) [IsOpenImmersion j.scheme.left] [Nonempty Y.scheme.left]
    (g : Y ⟶ Z) :
    ∃ f : X ⟶ Z, j ≫ f = g := by
  have := isIntegral_of_isOpenImmersion j.scheme.left
  have : IsDominant j.scheme.left :=
    ⟨j.scheme.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let e := AlgEquiv.ofBijective j.ffMap j.ffMap_bijective_of_open
  obtain ⟨f,h⟩ := extend_proper_curve
    (Z.mapPts e.symm.toAlgHom (g.onPts _ Y.eta))
  refine ⟨f,hom_ext_eta ?_⟩
  change f.onPts _ (j.onPts _ Y.eta) = _
  rw [← j.map_ffMap]
  trans Z.mapPts j.ffMap (f.onPts _ X.eta)
  · exact f.naturality ..
  rw [h,Z.mapPts_mapPts]
  have : j.ffMap.comp e.symm.toAlgHom = AlgHom.id K Y.ff :=
    AlgHom.ext fun x => e.apply_symm_apply x
  rw [this]
  exact Z.map_id _


theorem good_map :
    ∃ f : X ⟶ PLine K, Good f.scheme.left := by
  obtain ⟨c,q,h,he⟩ := exists_ga_chart X X.eta
  have : Nonempty (spec c.a).scheme.left := by
    have : X.support X.eta ∈ Set.range c.hom.scheme.left := by
      rw [c.range_hom]
      exact (c.contains_iff _).mp h
    exact ⟨this.choose⟩
  obtain ⟨f,e⟩ := extend_open_proper_curve X c.hom (q ≫ PLine.stdHom K true)
  have : Etale (c.hom.scheme.left ≫ f.scheme.left) := by
    rw [← Over.comp_left, ← scheme_comp,e,scheme_comp,Over.comp_left]
    infer_instance
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  obtain ⟨un,d⟩ := generically_unramified f.scheme.left c.hom.scheme.left
  exact ⟨f, fun p => (SmoothIntegral.normal_stalk X.scheme.hom p).2,
    dv_curve (PLine K), (dominant_iff_generic _).mp d, un⟩


private theorem package {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K))
    [AlgebraicGeometry.IsIntegral Z] (dy : DV Z) (py : IsProper g)
    (j : X.scheme.left ⟶ Z) [IsOpenImmersion j]
    (hj : j ≫ g = X.scheme.hom) :
    ∃ (B : Curve K) (j : X ⟶ B.toSch), IsOpenImmersion j.scheme.left := by
  let Y := Over.mk g
  have : IsProper Y.hom := py
  have : AlgebraicGeometry.IsIntegral Y.left := ‹AlgebraicGeometry.IsIntegral Z›
  obtain ⟨B,⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := toOver K) Y
  change B.scheme ≅ Y at e
  have : IsProper B.scheme.hom := by
    rw [← Over.w e.hom]
    infer_instance
  have := AlgebraicGeometry.IsIntegral.of_isIso e.inv.left
  have d := dv_openIso e.hom.left dy
  let j' := Over.homMk j hj ≫ e.inv
  have jo : IsOpenImmersion j'.left := inferInstanceAs (IsOpenImmersion (j ≫ e.inv.left))
  have sm := smooth_of_dvr B (by
    intro p hp
    apply d
    rintro rfl
    have := infinite_points_smooth (X := X)
    let x : X.pts K := Classical.ofNonempty
    exact support_ne_generic_curve x (j'.left.isOpenEmbedding.injective (by
      rw [genericPoint_eq_of_isOpenImmersion j'.left]
      change _ ∈ ({_} : Set B.scheme.left)
      exact (genericPoint_specializes _).mem_closed hp rfl)))
  obtain ⟨j'',ej⟩ := (toOver K).map_surjective (X := X) (Y := B) j'
  refine ⟨⟨B,⟨B.model,sm,‹IsProper B.scheme.hom›, geomIntAC B⟩⟩,j'',?_⟩
  rw [show j''.scheme = j' from ej]
  exact jo


private theorem finish [IsSeparated X.scheme.hom] [QuasiCompact X.scheme.hom]
    {Y : Sch K} [Y.IsCurve] (f : X ⟶ Y) (h : Good f.scheme.left) :
    ∃ (B : Curve K) (j : X ⟶ B.toSch), IsOpenImmersion j.scheme.left := by
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  have := (quasiCompact_iff_compactSpace X.scheme.hom).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian Y.scheme.hom
  let g := f.scheme.left
  have : IsSeparated g :=
    have : IsSeparated (g ≫ Y.scheme.hom) := by rw [Over.w]; infer_instance
    .of_comp g Y.scheme.hom
  have : LocallyOfFiniteType g :=
    have : LocallyOfFiniteType (g ≫ Y.scheme.hom) := by rw [Over.w]; infer_instance
    locallyOfFiniteType_of_comp _ Y.scheme.hom
  have : LocallyQuasiFinite g := .of_finite_preimage_singleton _ (by
    intro q
    by_cases e : q = genericPoint _
    · subst q
      refine (Set.finite_singleton (genericPoint _)).subset (fun p hp => ?_)
      by_contra hn
      obtain ⟨x,rfl⟩ := exists_support_nongeneric hn
      exact support_ne_generic_curve (f.onPts K x) ((support_app ..).trans hp)
    · exact finite_of_closed ((closed_of_ne_generic e).preimage g.continuous)
        (fun u => e ((show g (genericPoint _) = q from
          u.ge (Set.mem_univ _)).symm.trans h.generic)))
  have := CurveNormalization.finite g h
  exact package X (g.fromNormalization ≫ Y.scheme.hom) (dv_normalization g h)
    inferInstance g.toNormalization (by simp [g])

end

theorem exists_compactification_impl
    (X : Sch K)
    (smooth : SmoothOfRelativeDimension 1 X.scheme.hom)
    (sep : IsSeparated X.scheme.hom)
    (qc : QuasiCompact X.scheme.hom)
    (conn : ConnectedSpace X.scheme.left) :
    ∃ (B : Curve K) (j : X ⟶ B.toSch), IsOpenImmersion j.scheme.left := by
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  have := SmoothIntegral.integral X.scheme.hom
  obtain ⟨f,h⟩ := good_map X
  exact finish X f h

end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
