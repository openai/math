module

public import Mathlib.Analysis.Normed.Field.Approximation
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Dense, relatively separably closed subfields

A field completion base-changed along a separable closure is a separably
closed field, provided one started relatively separably closed in one's
completion. Proof by density of algebraic elements.
-/

noncomputable section

open Module Polynomial Filter Topology

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
namespace Dense

section Approx
variable {K L : Type*} [Field K] [NontriviallyNormedField L] [Algebra K L]

/-- The relative algebraic closure stays dense after taking algebraic
closures (cf. Mathlib.Analysis.Normed.Field.Dense). -/
lemma dense_algebraic
    {A : Type*} [NormedField A] [NormedAlgebra L A] [Algebra K A] [IsScalarTower K L A]
    [IsAlgClosure L A] (h : DenseRange (algebraMap K L)) :
    Dense {x : A | IsAlgebraic K x} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro r hr
  have hx := Algebra.IsIntegral.isIntegral (R := L) x
  let d : ℝ := (minpoly L x).natDegree
  have hd : 0 < d := by unfold d; exact_mod_cast minpoly.natDegree_pos hx
  let e (t : ℝ) := ((d + 1) * t) ^ d⁻¹ * max ‖x‖ 1
  have hc : Continuous e := by
    exact (Continuous.rpow_const (continuous_const.mul continuous_id')
      fun _ => Or.inr (by positivity)).mul continuous_const
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), e t < r :=
    (hc.continuousWithinAt (x := 0)).eventually (gt_mem_nhds
      (by simpa [e, Real.zero_rpow (inv_ne_zero hd.ne')] using hr))
  obtain ⟨t, htr, ht : 0 < _⟩ := (he.and self_mem_nhdsWithin).exists
  obtain ⟨f, hf, hd', hcoeff⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt h (minpoly.monic hx) ht
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed L
  obtain ⟨y, hy, hxy⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt ht (minpoly.aeval L x)
    (minpoly.monic hx) (hf.map _) ((hf.natDegree_map _).trans hd'.symm) hcoeff (IsAlgClosed.splits _)
  refine ⟨y, ⟨f, hf.ne_zero, ?_⟩, by rw [dist_eq_norm]; exact hxy.trans htr⟩
  rw [aroots_def, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hy
  exact (eval_map_algebraMap _ _).symm.trans (mem_roots'.mp hy).2


open IntermediateField

lemma fix_algebraic
    {F A : Type*} [Field F] [Field A] [IsSepClosed F] [Algebra F A]
    (f : A →ₐ[F] A) (x : A) (hx : IsAlgebraic F x) :
    f x = x := by
  have := adjoin.finiteDimensional hx.isIntegral
  exact AlgHom.congr_fun (Subsingleton.elim (f.comp F⟮x⟯.val) F⟮x⟯.val) ⟨x, mem_adjoin_simple_self F x⟩

variable [CompleteSpace L] [IsUltrametricDist L]

lemma hom_eq
    (F : Type*) [Field F] [IsSepClosed F] [Algebra K F]
    {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
    [Algebra K Ω] [IsScalarTower K L Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    (h : DenseRange (algebraMap K L)) (σ : Gal(Ω/L))
    (hσ : ∀ x, σ (algebraMap F Ω x) = algebraMap F Ω x) :
    σ = 1 := by
  let A := AlgebraicClosure Ω
  have : Algebra.IsAlgebraic L A := .trans L Ω A
  let : NormedField A := spectralNorm.normedField L A
  let : NormedAlgebra L A := spectralNorm.normedAlgebra L A
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  let τ := σ.liftNormal A
  have isom : Isometry τ := isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (spectralNorm_eq_of_equiv τ (x-y)).symm
  have hd : Dense {x : A | IsAlgebraic K x} := dense_algebraic h
  have ht : ∀ x, τ (algebraMap F A x) = algebraMap F A x := by
    intro x
    rw [IsScalarTower.algebraMap_apply F Ω A x, σ.liftNormal_commutes, hσ]
  have he (y : A) : τ y = y := by
    refine closure_minimal ?_ (isClosed_eq isom.continuous continuous_id') (hd y)
    intro x (hx : IsAlgebraic K x)
    exact fix_algebraic (F := F) { τ.toAlgHom with commutes' := ht } x (hx.tower_top F)
  ext x
  exact (algebraMap Ω A).injective ((σ.liftNormal_commutes A x).symm.trans (he _))

end Approx


lemma li_invariants
    {K F Ω : Type*} [Field K] [Field F] [Field Ω]
    [Algebra K F] [Algebra K Ω] [Algebra F Ω] [IsScalarTower K F Ω]
    {S I : Type*} (f : S → Ω →+* Ω) (g : S → F →+* F)
    (comm : ∀ s x, f s (algebraMap F Ω x) = algebraMap F Ω (g s x))
    (hg : ∀ x, (∀ s, g s x = x) → x ∈ Set.range (algebraMap K F))
    (v : I → Ω) (hv : ∀ s i, f s (v i) = v i) (li : LinearIndependent K v) :
    LinearIndependent F v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro c hc
    rw [Finset.sum_insert hi] at hc
    by_cases h : c i = 0
    · rw [h, zero_smul, zero_add] at hc
      simpa only [Finset.forall_mem_insert, h, true_and] using ih c hc
    exfalso
    let d j := (c i)⁻¹ * c j
    have hd : ∑ j ∈ s, d j • v j = -v i := by
      apply eq_neg_of_add_eq_zero_right
      simpa [smul_add, Finset.smul_sum, smul_smul, d, h] using
        congrArg ((c i)⁻¹ • ·) hc
    have fixed (j : I) (hj : j ∈ s) : d j ∈ Set.range (algebraMap K F) := by
      apply hg
      intro t
      apply sub_eq_zero.mp
      refine ih (fun j => g t (d j) - d j) ?_ j hj
      simp only [sub_smul, Finset.sum_sub_distrib, hd, sub_eq_zero]
      simpa only [map_sum, Algebra.smul_def, map_mul, map_neg, comm, hv] using congrArg (f t) hd
    apply li.notMem_span_image (s := ↑s) hi
    rw [← Submodule.neg_mem_iff, ← hd]
    refine Submodule.sum_mem _ fun j hj => ?_
    obtain ⟨x,e⟩ := fixed j hj
    rw [← e, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)

open Function IntermediateField
open scoped TensorProduct

public theorem pushout
    {K L F Ω : Type*} [Field K] [NontriviallyNormedField L] [CompleteSpace L]
    [IsUltrametricDist L] [Field F] [Field Ω]
    [Algebra K L] [Algebra K F] [Algebra F Ω] [Algebra L Ω] [Algebra K Ω]
    [IsScalarTower K L Ω] [IsScalarTower K F Ω]
    [IsSepClosure K F] [IsSepClosure L Ω]
    (h : DenseRange (algebraMap K L))
    (hsep : ∀ y : L, IsSeparable K y → ∃ z : K, algebraMap K L z = y) :
    Algebra.IsPushout K F L Ω := by
  let i := IsScalarTower.toAlgHom K L Ω
  let j := IsScalarTower.toAlgHom K F Ω
  let r (σ : Gal(Ω/L)) := (σ.restrictScalars K).restrictNormal F
  have fix (x : F) (hx : ∀ σ, r σ x = x) : ∃ z : K, algebraMap K F z = x := by
    have hx' (σ : Gal(Ω/L)) : σ (j x) = j x :=
      ((σ.restrictScalars K).restrictNormal_commutes F x).symm.trans (congrArg j (hx σ))
    obtain ⟨y, hy : i _ = _⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hx'
    obtain ⟨z, rfl⟩ := hsep y (IsSeparable.of_algHom K i
      (hy.symm ▸ IsSeparable.map j j.injective (Algebra.IsSeparable.isSeparable K x)))
    exact ⟨z, j.injective ((j.commutes z).trans ((i.commutes z).symm.trans hy))⟩
  let m : F ⊗[K] L →ₐ[F] Ω :=
    Algebra.TensorProduct.lift (Algebra.ofId F Ω) i (fun _ _ => Commute.all ..)
  have mt (x : L) : m (1 ⊗ₜ x) = i x := by simp [m]
  have inj : Injective m.toLinearMap := by
    let b := Module.Free.chooseBasis K L
    have li : LinearIndependent K (fun s => i (b s)) :=
      b.linearIndependent.map' i.toLinearMap (LinearMap.ker_eq_bot.mpr i.injective)
    have li' : LinearIndependent F (fun s => i (b s)) :=
      li_invariants (fun σ : Gal(Ω/L) => σ.toAlgHom.toRingHom)
        (fun σ => (r σ).toAlgHom.toRingHom)
        (fun σ x => ((σ.restrictScalars K).restrictNormal_commutes F x).symm)
        fix _ (fun σ s => σ.commutes _) li
    rw [← (b.baseChange F).constr_self F m.toLinearMap]
    exact (b.baseChange F).injective_constr_of_linearIndependent (by
      simpa [Basis.baseChange_apply, mt])
  let S : Subalgebra L Ω := { m.range with
    algebraMap_mem' := fun x => ⟨_, mt x⟩ }

  let T := S.toIntermediateField' S.isField_of_algebraic
  have surj : Surjective m := by
    intro x
    change x ∈ T
    rw [← InfiniteGalois.fixedField_fixingSubgroup T, mem_fixedField_iff]
    intro σ hσ
    have : IsSepClosed F := IsSepClosure.sep_closed K
    rw [hom_eq F h σ (fun y =>
      (T.mem_fixingSubgroup_iff σ).mp hσ _ (m.range.algebraMap_mem y))]
    rfl
  exact ⟨IsBaseChange.of_equiv (.ofBijective m.toLinearMap ⟨inj,surj⟩) mt⟩

end Dense
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
