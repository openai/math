module

public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.AutoApprox
public import OAI.NumberTheory.Langlands.HilbRep.DiscreteSum
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Compact smoothing of cusp representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL


open scoped InnerProductSpace ComplexConjugate

section HS

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] in
private lemma hs {ι : Type*} (b : HilbertBasis ι ℂ E)
    (T : E →L[ℂ] F) (h : Summable fun i => ‖T (b i)‖ ^ 2) :
    IsCompactOperator T := by
  classical
  let r (i : ι) := (innerSL ℂ (b i)).smulRight (T (b i))
  have rb (s : Finset ι) :
      ‖∑ i ∈ s, r i‖ ≤ √(∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    rw [sum_apply, mul_comm]
    calc
      _ ≤ ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ * ‖T (b i)‖ := by
        simp_rw [← norm_smul]
        exact norm_sum_le ..
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt ..).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr
          ⟨norm_nonneg _, b.orthonormal.sum_inner_products_le x⟩) (Real.sqrt_nonneg _))
  have hr : Summable r := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp h) (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => (rb t).trans_lt ?_⟩
    exact (Real.sqrt_lt' hε).mpr ((Real.le_norm_self _).trans_lt (hs _ ht))
  have he : (∑' i, r i) = T := by
    ext x
    have h1 := (ContinuousLinearMap.apply ℂ F x).hasSum hr.hasSum
    apply h1.unique
    simpa only [map_smul, b.repr_apply_apply] using! T.hasSum (b.hasSum_repr x)
  rw [← he]
  refine isClosed_setOfPred_isCompactOperator.mem_of_tendsto hr.hasSum
    (.of_forall fun s => ?_)
  change IsCompactOperator (∑ i ∈ s, r i : E →L[ℂ] F)
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    have h0 : IsCompactOperator (id : ℂ → ℂ) :=
      isCompactOperator_id_iff_locallyCompactSpace.mpr inferInstance
    have hci : IsCompactOperator (r i) :=
      (h0.comp_clm (innerSL ℂ (b i))).clm_comp
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (T (b i)))
    rw [Finset.sum_insert hi]
    exact hci.add ih

/-- If a Hilbert-domain operator is isometrically represented by functions
with uniformly bounded evaluations on a finite measure space, it is compact. -/
lemma compact_of_eval {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (T : E →L[ℂ] F) (ℓ : X → E →ₗ[ℂ] ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x v, ‖ℓ x v‖ ≤ C * ‖v‖)
    (hi : ∀ v, Integrable (fun x => ‖ℓ x v‖ ^ 2) μ)
    (he : ∀ v, ‖T v‖ ^ 2 = ∫ x, ‖ℓ x v‖ ^ 2 ∂μ) :
    IsCompactOperator T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ E
  apply hs b
  refine summable_of_sum_le (c := ∫ _ : X, C^2 ∂μ) (fun i => sq_nonneg _) ?_
  intro s
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi (b i))]
  refine integral_mono (integrable_finsetSum _ (fun i _ => hi _))
    (integrable_const _) fun x => ?_
  let L := (ℓ x).mkContinuous C (hb x)
  let y := (InnerProductSpace.toDual ℂ E).symm L
  have hy : ‖y‖ ≤ C := by
    rw [show ‖y‖ = ‖L‖ from LinearIsometryEquiv.norm_map _ _]
    exact L.opNorm_le_bound hC (hb x)
  calc
    ∑ i ∈ s, ‖L (b i)‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, y⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_inner_symm, show ⟪y, b i⟫_ℂ = L (b i) from InnerProductSpace.toDual_symm_apply]
    _ ≤ ‖y‖ ^ 2 := b.orthonormal.sum_inner_products_le y
    _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy _

end HS

open HilbRep

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))}

lemma CuspRealization.norm_sq (r : CuspRealization π) (v : π.ASmooth) :
    ‖π.aVal v‖ ^ 2 = ∫ g, ‖r.form v g‖ ^ 2 ∂autoMeasure n F := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  trans ⟪π.aVal v, π.aVal v⟫_ℂ
  · symm; exact inner_self_eq_norm_sq_to_K _
  rw [r.inner]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]

/-- Any cuspidal operator bounded into smooth vectors of fixed level
is compact as a Hilbert-space operator. -/
lemma CuspRealization.compact [CuspDecay] [NeZero n] [IsFiniteMeasure (autoMeasure n F)]
    (r : CuspRealization π) (hu : π.Unitary)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : E →L[ℂ] π.ASmooth) {m : ℕ} (hm : 0 < m) (h : ∀ x, U x ∈ π.aLevel m) :
    IsCompactOperator (π.aVal.comp U) := by
  obtain ⟨d, C, hC, hb⟩ := r.toAutoRealization.cusp_bound hu r.cusp hm
  obtain ⟨B, hB, hb'⟩ :=
    ((π.aSemi d).comp U.toLinearMap).bound_of_continuous_normedSpace
      ((π.continuous_aSemi d).comp U.continuous)
  refine compact_of_eval (autoMeasure n F) _
    (fun g => (LinearMap.proj g).comp (r.form.comp U.toLinearMap))
    (mul_nonneg hC.le hB.le) ?_ ?_ (fun x => r.norm_sq (U x))
  · intro g x
    rw [mul_assoc]
    exact (hb _ (h x) g).trans (mul_le_mul_of_nonneg_left (hb' x) hC.le)
  · intro x
    have hx := r.memLp (U x)
    exact MemLp.integrable_norm_pow (by simpa using hx) (by decide)

/-- Approximation operators preserve subrepresentations. -/
lemma AutoApprox.preservesSubreps (s : AutoApprox n F)
    (π : HilbRep (MGL n (Adele F))) (i : ℕ) :
    PreservesSubreps (π.aVal.comp (s.op π i)) := by
  intro A x hx
  rw [ContinuousLinearMap.comp_apply, s.aVal_op]
  by_cases hi : Integrable (fun g => π.ρ g x) (s.μ i)
  · rw [← A.S.orthogonal_orthogonal]
    intro y hy
    rw [← integral_inner hi]
    have h g : ⟪y, π.ρ g x⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (hy _ (A.stable g hx))
    simp [h]
  · rw [integral_undef hi]
    exact A.S.zero_mem

lemma CuspRealization.discreteSum [HaveAutoApprox] [CuspDecay]
    [NeZero n] [IsFiniteMeasure (autoMeasure n F)]
    (r : CuspRealization π) (hu : π.Unitary) :
    Nonempty (DiscreteSum π) := by
  obtain ⟨s⟩ := HaveAutoApprox.exists_data n F
  apply discreteSum_of_compact hu
  intro A hnt
  obtain ⟨x, hx⟩ := exists_ne (0 : A.rep)
  obtain ⟨i, hi⟩ := ((s.tendsto A.rep x).eventually (isOpen_ne_fun continuous_id
    continuous_const |>.mem_nhds hx)).exists
  let T := A.rep.aVal.comp (s.op A.rep i)
  have hne : T ≠ 0 := fun h => hi (show T x = 0 from by rw [h]; rfl)
  refine ⟨T, s.preservesSubreps A.rep i, ?_, hne⟩
  let L := aMap A.emb.toContinuousLinearMap A.intertwines_emb
  have hc := r.compact hu (L.comp (s.op A.rep i)) (s.m_pos i)
    (fun y => aMap_mem A.emb.toContinuousLinearMap A.intertwines_emb (s.mem A.rep i y))
  have e : T = A.proj.comp (π.aVal.comp (L.comp (s.op A.rep i))) := by
    ext y
    change T y = A.proj (A.emb (T y))
    apply ext_inner_left ℂ
    intro z
    rw [A.inner_proj_right, LinearIsometry.inner_map_map]
  rw [e]
  exact hc.clm_comp A.proj

end OAI.NumberTheory.Langlands
