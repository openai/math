module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.CoverCompact
public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.NoetherianDefs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Absolute
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.AG.QcqsMap

/-! # Approximating an algebraic geometric generic field by finite refinements -/

open CategoryTheory
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory
open NumberTheory.Langlands.AG Space

namespace FiniteRefinement

def admissible {X S : Space ℤ} (w : X ⟶ S) : Prop :=
  ∃ (U : Space ℤ) (i : U ⟶ S) (v : X ⟶ U), OpenImm i ∧ DenseRange (ptMap i) ∧
    FiniteMap v ∧ Function.Surjective (ptMap v) ∧ v ≫ i = w

variable {A B K : Type} [CommRing A] [CommRing B]

lemma dense_sp (f : A →+* B) (hf : Function.Injective f) : DenseRange (ptMap (sp f)) := by
  suffices DenseRange (ptMap (sp f) ∘ (ptSpec _).symm) from this.of_comp
  rw [show ptMap (sp f) ∘ (ptSpec _).symm = (ptSpec (aff A)).symm ∘ PrimeSpectrum.comap f from
    funext (ptMap_ptSpec_symm (ofRingMap (A := aff A) (B := aff B) f))]
  have : DenseRange (PrimeSpectrum.comap f) := by
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot f).mp hf]
    exact bot_le
  exact DenseRange.comp (ptSpec _).symm.surjective.denseRange this (ptSpec _).symm.continuous

lemma admissible_mk {X U S : Space ℤ} {v : X ⟶ U} (hv : FiniteMap v) {i : U ⟶ S}
    (hi : OpenImm i) (hd : DenseRange (ptMap (v ≫ i))) : admissible (v ≫ i) := by
  have h : DenseRange (ptMap i ∘ ptMap v) := by
    simpa only [show ptMap (v ≫ i) = ptMap i ∘ ptMap v from funext (ptMap_comp _ _)] using hd
  refine ⟨_,_,_,hi,h.of_comp,hv,fun x => ?_,rfl⟩
  change x ∈ Set.range (ptMap v)
  rw [← hv.proper.universallyClosed.isClosedMap.isClosed_range.closure_eq,
    hi.pt.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact h _

lemma admissible_factor (w : A →+* B) (hinj : Function.Injective w)
    {C : CommAlgCat.{0} ℤ} {t : aff A ⟶ C} (ho : OpenImm (Spec.map t))
    (f : C →+* B) (hf : f.Finite) (e : w = f.comp t.hom.toRingHom) : admissible (sp w) := by
  let φ : C ⟶ aff B := ofRingMap f
  have he : sp w = Spec.map φ ≫ Spec.map t := (congrArg sp e).trans (Spec.map_comp t φ)
  rw [he]
  exact admissible_mk ((finiteMap_spec φ).mpr hf) ho (he ▸ dense_sp w hinj)

lemma admissible_away [Algebra A B] (hinj : Function.Injective (algebraMap A B))
    (d : A) [Algebra (Localization.Away d) B] [IsScalarTower A (Localization.Away d) B]
    [Module.Finite (Localization.Away d) B] : admissible (sp (algebraMap A B)) := by
  exact admissible_factor _ hinj (openImm_toAway (A := aff A) d) (algebraMap (Localization.Away d) B)
    (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite (Localization.Away d) B))
    (IsScalarTower.algebraMap_eq A (Localization.Away d) B)

variable [Field K] [Algebra A K]

variable (A K) in
abbrev Index :=
  {B : Subalgebra A K // B.FG ∧ admissible (sp (algebraMap A B))}

lemma cofinal [IsDomain A] [Algebra.IsAlgebraic A K]
    (h : Function.Injective (algebraMap A K)) (s : Finset K) :
    ∃ i : Index A K, (s : Set K) ⊆ i.val := by
  obtain ⟨d,hd,hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples A s
  have hu : IsUnit (algebraMap A K d) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ h).mpr hd)
  let R := Localization.Away d
  let : Algebra R K := (IsLocalization.Away.lift d hu).toAlgebra
  have : IsScalarTower A R K :=
    .of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq d hu x).symm
  have hint' (x : K) (hx : x ∈ s) : IsIntegral R x := by
    obtain ⟨u,e⟩ : IsUnit (algebraMap A R d) := IsLocalization.Away.algebraMap_isUnit d
    have g : IsIntegral R (d • x) := (hint x hx).tower_top
    simpa [← algebraMap_smul R d x, ← e, ← mul_smul] using g.smul (↑(u⁻¹) : R)
  let B := Algebra.adjoin R (s : Set K)
  have : Module.Finite R B := Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet hint'
  have g : Algebra.FiniteType A R := by dsimp [R]; infer_instance
  have : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply A R K x)
  have hB : Algebra.FiniteType A B := g.trans inferInstance
  have hw : admissible (sp (algebraMap A B)) :=
    admissible_away (B := B) (fun _ _ e => h (congrArg Subtype.val e)) d
  exact ⟨⟨B.restrictScalars A, (Subalgebra.fg_iff_finiteType _).mpr hB, hw⟩,
    Algebra.subset_adjoin⟩

def sys : InvSystem ℤ (Index A K) where
  obj i := spec i.val
  map e := sp (Subalgebra.inclusion e).toRingHom
  map_refl _ := rfl
  map_trans _ _ := rfl

lemma limiting [IsDirectedOrder (Index A K)]
    (hc : ∀ x : K, ∃ i : Index A K, x ∈ i.val) :
    sys.IsAffineLimit (fun i : Index A K => sp i.val.val.toRingHom) where
  stage i := (IsAffine.spec _).qcqs
  transition _ := affine_spec _
  comm _ := rfl
  uniq {R} f g h := by
    change aff K ⟶ R at f g
    change (f : aff K ⟶ R) = g
    ext x
    obtain ⟨i,hi⟩ := hc x
    have eq : ofRingMap (A := aff i.val) i.val.val.toRingHom ≫ f =
        ofRingMap _ ≫ g := h i
    exact ConcreteCategory.congr_hom eq ⟨x, hi⟩
  lift {R} f h := by
    change (i : Index A K) → (aff i.val ⟶ R) at f
    choose j hj using hc
    have mono {i k : Index A K} (e : i ≤ k) (x : i.val) :
        f k ⟨x, e x.2⟩ = f i x := by
      have t : ofRingMap _ ≫ f k = f i := h e
      exact ConcreteCategory.congr_hom t x
    let g (x : K) : R := f (j x) ⟨x,hj x⟩
    have gg (i : Index A K) (x : i.val) : g x = f i x := by
      obtain ⟨k,hk,hi⟩ := exists_ge_ge (j x) i
      exact (mono hk _).symm.trans (mono hi x)
    have bin (x y : K) : ∃ (i : Index A K) (a b : i.val), a.val = x ∧ b.val = y := by
      obtain ⟨k,hx,hy⟩ := exists_ge_ge (j x) (j y)
      exact ⟨k,⟨x,hx (hj x)⟩,⟨y,hy (hj y)⟩,rfl,rfl⟩
    let φ : K →+* R := {
      toFun := g
      map_zero' := (gg (j 0) 0).trans (map_zero _)
      map_one' := (gg (j 0) 1).trans (map_one _)
      map_add' x y := by
        obtain ⟨i,a,b,rfl,rfl⟩ := bin x y
        rw [gg i a, gg i b]
        exact (gg i (a+b)).trans (map_add ..)
      map_mul' x y := by
        obtain ⟨i,a,b,rfl,rfl⟩ := bin x y
        rw [gg i a, gg i b]
        exact (gg i (a*b)).trans (map_mul ..)
    }
    exact ⟨ofRingMap φ, fun i => ConcreteCategory.hom_ext _ (f i) (gg i)⟩

public theorem exists_stage [IsDomain A] [IsNoetherianRing A]
    (P : ∀ {X : Space ℤ}, (X ⟶ spec A) → Prop)
    (h : ∀ {L : Type} [Field L] [IsAlgClosed L]
      {ι : Type} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      {s : InvSystem ℤ ι} {π : (i : ι) → spec L ⟶ s.obj i},
      s.IsAffineLimit π → (∀ i, NoetherianScheme (s.obj i)) →
      (∀ i, DenseRange (ptMap (π i))) →
      ∀ (i : ι) (w : s.obj i ⟶ spec A), DenseRange (ptMap (π i ≫ w)) →
        ∃ (j : ι) (e : i ≤ j), P (s.map e ≫ w)) :
    ∃ b : FiniteRefinement (spec A), P (b.v ≫ b.i) := by
  let L := AlgebraicClosure (FractionRing A)
  suffices ∃ (K : Type) (_ : Field K) (_ : Algebra A K), IsAlgClosed K ∧
      Algebra.IsAlgebraic A K ∧ Function.Injective (algebraMap A K) by
    classical
    obtain ⟨K',_,_,_,_,inj⟩ := this
    obtain ⟨i,_⟩ := cofinal inj ∅
    have : Nonempty (Index A K') := ⟨i⟩
    have : IsDirectedOrder (Index A K') := by
      refine ⟨?_⟩
      intro a b
      obtain ⟨x,hx⟩ := a.2.1
      obtain ⟨y,hy⟩ := b.2.1
      obtain ⟨z,hz⟩ := cofinal inj (x ∪ y)
      rw [Finset.coe_union, Set.union_subset_iff, ← Algebra.adjoin_le_iff,
        ← Algebra.adjoin_le_iff, hx, hy] at hz
      exact ⟨z,hz⟩
    have hc (x : K') : ∃ i : Index A K', x ∈ i.val := by simpa using cofinal inj {x}
    have (i : Index A K') : IsNoetherianRing i.val :=
      letI := (Subalgebra.fg_iff_finiteType _).mp i.2.1
      Algebra.FiniteType.isNoetherianRing A _
    obtain ⟨j,e,p⟩ := h (limiting hc) (fun i => inferInstanceAs (NoetherianScheme (spec i.val)))
      (fun i => dense_sp _ Subtype.val_injective) i (sp (algebraMap A i.val)) (dense_sp _ inj)
    obtain ⟨U,u,v,ho,hd,hf,hs,w⟩ := j.2.2
    exact ⟨⟨U,u,ho,hd,_,v,hf,hs⟩, by rw [w]; exact p⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact ⟨fun x => (IsFractionRing.isAlgebraic_iff A (FractionRing A) L).mpr
      (Algebra.IsAlgebraic.isAlgebraic x)⟩
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
  exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A (FractionRing A))

end FiniteRefinement
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
