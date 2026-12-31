module

public import OAI.Probability.Langlands.GridSpectrum.Features
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Reconstructing one bridge edge by spectral expansion

Write `z(k,b)` for a represented bit, `F k` for its row feature.
Use many comparison rows `l`. Suppose a bounded measurable test `d` (of
the whole array) averages to zero against

`⟪F l, P c (F k)⟫ * z(l,b)`,

for every comparison row and every eigenspace with nonzero eigenvalue `c` of the
second moment operator. Here `P c` projects to the eigenspace. Then the same
test averages to zero against `z(k,b)` itself.

Proof: replace `d * z(l,b)` by its average over column latents. So we
just apply a random bounded linear functional to `F l`. Take an empirical
mean over `l` and pass to the limit; this applies the functional to the
second moment operator at `P c (F k)`. Thus it kills this mode (in
expectation). Now sum over modes and return to the column-space reading.
In fact this calculation computes the expectation for arbitrary values
of those mode moments: see `edge_series`.
The `Averages` lemmas below handle passing to limits of such tests.
-/

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
open Filter _root_.MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

/-! ### Means and orthogonal expansion -/

section Expansion

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def Averages (μ : Measure X) (f : X → ℝ) (v : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = v

namespace Averages

lemma sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} {a : ι → ℝ}
    (h : ∀ i, Averages μ (f i) (a i)) :
    Averages μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  refine ⟨integrable_finsetSum s fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum s fun i _ => (h i).1]
  exact Finset.sum_congr rfl fun i _ => (h i).2

lemma const_mul {f : X → ℝ} {a} (h : Averages μ f a) (c : ℝ) :
    Averages μ (fun x => c * f x) (c * a) := by
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

lemma limit [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot]
    {f : ι → X → ℝ} {g : X → ℝ} {a : ι → ℝ}
    (h : ∀ i, Averages μ (f i) (a i))
    (C : ℝ) (hb : ∀ i x, ‖f i x‖ ≤ C)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Integrable g μ ∧ Tendsto a l (𝓝 (∫ x, g x ∂μ)) := by
  have hm : ∀ i, AEStronglyMeasurable (f i) μ :=
    fun i => (h i).1.aestronglyMeasurable
  constructor
  · refine Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae l hm hg) C ?_
    filter_upwards [hg] with x hx
    exact le_of_tendsto' hx.norm fun i => hb i x
  · exact (tendsto_integral_filter_of_dominated_convergence
      (fun _ => C) (.of_forall hm) (.of_forall fun i => .of_forall (hb i))
      (integrable_const _) hg).congr fun i => (h i).2

lemma mean [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g : X → ℝ}
    {a : ℕ → ℝ} (h : ∀ n, Averages μ (f n) (a n))
    (C : ℝ) (hb : ∀ n x, ‖f n x‖ ≤ C)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f i x)
      atTop (𝓝 (g x))) :
    Averages μ g (limUnder atTop (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i)) := by
  suffices k : Integrable g μ ∧ Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a i)
      atTop (𝓝 (∫ x, g x ∂μ)) from ⟨k.1, k.2.limUnder_eq.symm⟩
  refine limit (fun n => (sum (Finset.range n) h).const_mul _) C ?_ hg
  intro n x
  rw [norm_mul, norm_inv, Real.norm_natCast]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact (norm_nonneg _).trans (hb 0 x)
  rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range n, C := Finset.sum_le_sum fun i _ => hb i x
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Averages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type*} (E : ι → Submodule ℝ H) [∀ i, CompleteSpace (E i)]

variable (orth : OrthogonalFamily ℝ (fun i => E i) (fun i => (E i).subtypeₗᵢ))

include orth

lemma projection_bound (S : Finset ι) (x : H) :
    ‖∑ i ∈ S, (E i).starProjection x‖ ≤ ‖x‖ := by
  let a (i : ι) := (E i).orthogonalProjectionOnto x
  let y := ∑ i ∈ S, (E i).starProjection x
  have h : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := calc
    _ = ⟪y, y⟫ := (real_inner_self_eq_norm_sq y).symm
    _ = ∑ i ∈ S, ⟪a i, a i⟫ := orth.inner_sum a a S
    _ = ⟪y, x⟫ := by
      unfold y
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ =>
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (a i) x
    _ ≤ _ := real_inner_le_norm ..
  change ‖y‖ ≤ ‖x‖
  rw [sq] at h
  by_cases hy : 0 < ‖y‖
  · exact le_of_mul_le_mul_left h hy
  · exact (not_lt.mp hy).trans (norm_nonneg _)

variable [CompleteSpace H] (dense : (⨆ i, E i)ᗮ = ⊥)
include dense

lemma series (x : H) : HasSum (fun i => (E i).starProjection x) x := by
  let a (i : ι) := (E i).orthogonalProjectionOnto x
  obtain ⟨y, hy⟩ : Summable (fun i => (E i).starProjection x) := by
    apply (orth.summable_iff_norm_sq_summable a).mpr
    apply summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ => sq_nonneg _)
    intro S
    rw [← orth.norm_sum a S]
    exact pow_le_pow_left₀ (norm_nonneg _) (projection_bound E orth S x) _
  have h : y - x ∈ (⨆ i, E i)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro i z hz
    rw [inner_sub_right, sub_eq_zero]
    apply ((innerSL ℝ z).hasSum hy).unique
    let t : E i := ⟨z, hz⟩
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left t x]
    exact hasSum_single i fun j h => orth h.symm t (a j)
  rw [dense, Submodule.mem_bot, sub_eq_zero] at h
  exact h ▸ hy

open TopologicalSpace

lemma Averages.expand [SeparableSpace H] [IsFiniteMeasure μ]
    (F : X → H) (hF : ∀ x, ‖F x‖ ≤ 1)
    (T : X → H →L[ℝ] ℝ) (C : ℝ) (hT : ∀ x, ‖T x‖ ≤ C)
    {a : ι → ℝ} (h : ∀ i, Averages μ (fun x => T x ((E i).starProjection (F x))) (a i)) :
    HasSum a (∫ x, T x (F x) ∂μ) := by
  classical
  -- Extract a common countable index set.
  let S := ⋃ n, Function.support (fun i => (E i).starProjection (denseSeq H n))
  have hs : S.Countable :=
    Set.countable_iUnion fun n => (series E orth dense _).summable.countable_support
  have hsupp (x : H) : Function.support (fun i => (E i).starProjection x) ⊆ S := by
    intro i hi
    by_contra hout
    apply hi
    exact congrFun ((denseRange_denseSeq H).equalizer (E i).starProjection.continuous
      continuous_const (funext fun n => not_ne_iff.mp fun h' =>
        hout (Set.mem_iUnion.mpr ⟨n, h'⟩))) x
  let := hs.to_subtype

  have hsupp' : Function.support a ⊆ S := by
    intro i hi
    by_contra hout
    have zero (x) : (E i).starProjection x = 0 :=
      not_ne_iff.mp fun h => hout (hsupp x h)
    exact hi (by simp [← (h i).2, zero])
  rw [← hasSum_subtype_iff_of_support_subset hsupp']

  -- Dominated convergence along finite sums.
  let p (s : Finset S) (x : X) := ∑ i ∈ s, T x ((E i).starProjection (F x))
  refine (Averages.limit (f := p) (l := atTop)
    (fun s => Averages.sum s fun i => h i) C ?_ ?_).2
  · intro s x
    dsimp [p]
    rw [← map_sum]
    apply (T x).le_of_opNorm_le (hT x) _ |>.trans
    apply mul_le_of_le_one_right ((norm_nonneg _).trans (hT x))
    exact (projection_bound (fun i : S => E i) (orth.comp Subtype.val_injective) s _).trans (hF x)
  exact .of_forall fun x =>
    (T x).hasSum ((hasSum_subtype_iff_of_support_subset (hsupp _)).mpr
      (series E orth dense (F x)))

end Expansion

/-! ### Testing column-space features -/

lemma split_integral {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {y : X → Y} {z : X → Z} (ind : IndepFun y z μ)
    (my : Measurable y) (mz : Measurable z) {f : Y × Z → ℝ} (mf : Measurable f)
    (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    Integrable (fun s => ∫ t, f (y s, z t) ∂μ) μ ∧
      (∫ s, ∫ t, f (y s, z t) ∂μ ∂μ) = ∫ s, f (y s, z s) ∂μ := by
  have hi : Integrable (fun p => f (Prod.map y z p)) (μ.prod μ) :=
    Integrable.of_bound (mf.comp (my.prodMap mz)).aestronglyMeasurable C
      (.of_forall fun _ => hb _)
  refine ⟨hi.integral_prod_left, ?_⟩
  refine (integral_prod _ hi).symm.trans ?_
  rw [← integral_map (my.prodMap mz).aemeasurable mf.aestronglyMeasurable,
    ← integral_map (my.prodMk mz).aemeasurable mf.aestronglyMeasurable,
    ind.map_prod_eq_prod_map_map my.aemeasurable mz.aemeasurable,
    Measure.map_prod_map _ _ my mz]

lemma paired {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} {Y' : X → Y}
    (mp : MeasurePreserving Y' μ ν) {d : X → ℝ} (md : Measurable d)
    (C : ℝ) (bd : ∀ x, ‖d x‖ ≤ C) :
    ∃ T : Lp ℝ 2 ν →L[ℝ] ℝ, ‖T‖ ≤ C ∧
      ∀ (f : Y → ℝ) (hf : MemLp f 2 ν),
        T (hf.toLp f) = ∫ x, d x * f (Y' x) ∂μ := by
  have C0 : 0 ≤ C := by
    obtain ⟨x⟩ := μ.nonempty_of_neZero
    exact (norm_nonneg _).trans (bd x)
  have h : MemLp d 2 μ := MemLp.of_bound md.aestronglyMeasurable C (.of_forall bd)
  let pull := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ Y' mp
  refine ⟨(innerSL ℝ (h.toLp d)).comp pull.toContinuousLinearMap, ?_, ?_⟩
  · have hd : ‖h.toLp d‖ ≤ C := by
      rw [Lp.norm_toLp]
      apply ENNReal.toReal_le_of_le_ofReal C0
      exact (eLpNorm_le_of_ae_bound md.aestronglyMeasurable (.of_forall bd)).trans (by simp)
    refine ContinuousLinearMap.opNorm_le_bound _ C0 fun a => ?_
    apply (norm_inner_le_norm _ (pull a)).trans
    rw [pull.norm_map]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  · intro f hf
    change ⟪h.toLp d, (hf.comp_measurePreserving mp).toLp (f ∘ Y')⟫ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp, (hf.comp_measurePreserving mp).coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    simp [mul_comm]

open Probability.Langlands.GridSpectrum
open scoped Rep

attribute [local fun_prop] Rep.mb

variable (r : Rep)

/-- With rows held fixed, pair the test with a column-space feature.
This computes our correlations with bits, by independence. -/
lemma fiber_test (d : Square Bool → ℝ) (md : Measurable d)
    (C : ℝ) (bd : ∀ z, ‖d z‖ ≤ C) (b : ℕ) :
    ∃ T : Ω → r.H →L[ℝ] ℝ, (∀ s, ‖T s‖ ≤ C) ∧
      ∀ (l : ℕ) (g : (ℕ → Label) → ℝ), Measurable g → (∀ x, ‖g x‖ ≤ 1) →
        Averages r.P (fun s => g (rows s) * T s (r.row l s))
          (∫ s, g (rows s) * (d (bitsOf r.b s) * num (bitsOf r.b s l b)) ∂r.P) := by
  let z (p : (ℕ → Label) × (ℕ → Label)) (i j : ℕ) := r.b (p.1 i, p.2 j)
  have mz : Measurable z := by unfold z; fun_prop
  have mp : MeasurePreserving (Y b) r.P r.ν := ⟨mY _, r.ey b⟩
  -- With rows from s, T s pairs the test into a function of column b.
  -- No need for measurability of T s itself as a function of s here.
  choose T bT hT using fun (s : Ω) => paired mp
    (d := fun t => d (z (rows s, cols t))) (by fun_prop) C (fun t => bd _)
  refine ⟨T, bT, ?_⟩
  intro l g mg bg
  let f (p : (ℕ → Label) × (ℕ → Label)) := g p.1 * (d (z p) * num (z p l b))
  have ib (p) : ‖f p‖ ≤ C := by
    unfold f
    rw [norm_mul, norm_mul]
    apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (bg _)).trans
    exact (mul_le_of_le_one_right (norm_nonneg _) (Rep.num_bound _)).trans (bd _)
  obtain ⟨hi, he⟩ := split_integral r.indep mrows mcols (f := f) (by unfold f; fun_prop) C ib
  have eq (s : Ω) : g (rows s) * T s (r.row l s) =
      ∫ t, f (rows s, cols t) ∂r.P := by
    unfold f
    simp only
    rw [integral_const_mul]
    exact congrArg (g (rows s) * ·) (hT s _ (r.mem_feature (X l s)))
  simp_rw [Averages, eq]
  exact ⟨hi, he⟩

/-! ### Reconstructing via empirical mode kernels -/

lemma row_zero (k : ℕ) :
    ∀ᵐ s ∂r.P, (eig r.Q 0).starProjection (r.row k s) = 0 := by
  refine (r.mp k).quasiMeasurePreserving.ae
    (p := fun x => (eig r.Q 0).starProjection x = 0) ?_
  filter_upwards [Measure.support_mem_ae (μ := r.ρ)] with x hx
  rw [Submodule.starProjection_apply_eq_zero_iff]
  intro v hv
  exact Measure.support_subset_of_isClosed
    (t := {y | ⟪v, y⟫ = 0}) (isClosed_eq (by fun_prop) continuous_const)
    (null_dir r.int_outer v hv) hx

public lemma kernel_bound (c : ℝ) (x y : Label) :
    ‖⟪r.F x, (eig r.Q c).starProjection (r.F y)⟫‖ ≤ 1 := by
  exact (norm_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (r.norm_F x)).trans (((eig r.Q c).norm_starProjection_apply_le _).trans (r.norm_F y)))

open InnerProductSpace

@[expose] public noncomputable def meanTerm (a : ℝ → ℕ → ℝ) (c : ℝ) :=
  c⁻¹ * limUnder atTop (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a c i)

lemma expand_feature (a : ℝ → ℕ → ℝ)
    (left : ℕ ↪ ℕ) (k : ℕ)
    (T : Ω → r.H →L[ℝ] ℝ) (C : ℝ) (bT : ∀ s, ‖T s‖ ≤ C)
    (h : ∀ c : ℝ, c ≠ 0 → ∀ l, Averages r.P (fun s =>
      ⟪r.row (left l) s, (eig r.Q c).starProjection (r.row k s)⟫ * T s (r.row (left l) s)) (a c l)) :
    HasSum (meanTerm a) (∫ s, T s (r.row k s) ∂r.P) := by
  have hs : r.Q.toLinearMap.IsSymmetric := symmetric r.int_outer
  refine Averages.expand (eig r.Q) hs.orthogonalFamily_eigenspaces
    (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot r.compact_Q hs)
    (r.row k) (r.norm_row k) T C bT ?_
  intro c
  let v (s) := (eig r.Q c).starProjection (r.row k s)
  by_cases hc : c = 0
  · subst c
    rw [meanTerm, inv_zero, zero_mul]
    have hv : (fun s => T s (v s)) =ᵐ[r.P] (fun _ => (0 : ℝ)) := by
      filter_upwards [row_zero r k] with s e
      unfold v
      rw [e, map_zero]
    exact ⟨(integrable_congr hv).mpr (integrable_const _),
      (integral_congr_ae hv).trans (integral_zero ..)⟩
  suffices h' : Averages r.P (fun s => c * T s (v s))
      (limUnder atTop (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, a c i)) by
    simpa only [inv_mul_cancel_left₀ hc, meanTerm] using h'.const_mul c⁻¹
  -- For v in this eigenspace, left-row empirical second moments recover
  -- c • v; apply the fiber functional and bounded convergence.
  refine Averages.mean (h c hc) C ?_ ?_
  · intro l s
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (kernel_bound r c _ _)).trans
    exact ((T s).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (r.norm_row _ _)).trans (bT _))
  · filter_upwards [r.empirical left] with s hem
    have ev : r.Q (v s) = c • v s :=
      Module.End.mem_eigenspace_iff.mp ((eig r.Q c).starProjection_apply_mem _)
    have hm : Continuous fun R : r.H →L[ℝ] r.H => T s (R (v s)) := by fun_prop
    simpa only [Function.comp_def, sum_apply, smul_apply,
      map_smul, smul_eq_mul, ev, map_sum, outer, rankOne_apply] using
      (hm.tendsto _).comp hem

/-- Reconstruct an edge moment. For each c≠0, take the Cesàro limit (the
proof shows convergence) of these mode Gram × comparison edge moments.
Divide by c and sum. -/
public lemma edge_series
    (d : Square Bool → ℝ) (md : Measurable d) (C : ℝ) (bd : ∀ z, ‖d z‖ ≤ C)
    (left : ℕ ↪ ℕ) (k b : ℕ) (a : ℝ → ℕ → ℝ)
    (h : ∀ c : ℝ, c ≠ 0 → ∀ l,
      (∫ s, ⟪r.row (left l) s, (eig r.Q c).starProjection (r.row k s)⟫ *
        (d (bitsOf r.b s) * num (bitsOf r.b s (left l) b)) ∂r.P) = a c l) :
    HasSum (meanTerm a) (∫ z, d z * num (z k b) ∂r.law) := by
  obtain ⟨T, bT, ht⟩ := fiber_test r d md C bd b
  -- Use `ht` for both sides: the target bit (weight 1) and each
  -- comparison bit (mode Gram weight).
  have hm : Measurable (fun z => d z * num (z k b)) := by fun_prop
  rw [Rep.law, integral_map (measurable_bitsOf r.mb).aemeasurable hm.aestronglyMeasurable]
  have e := ht k (fun _ => 1) measurable_const (by simp)
  simp only [one_mul] at e
  rw [← e.2]
  apply expand_feature r a left k T C bT
  intro c hc l
  rw [← h c hc l]
  exact ht (left l)
    (fun x => ⟪r.F (x (left l)), (eig r.Q c).starProjection (r.F (x k))⟫)
    (by fun_prop) (fun _ => kernel_bound r c _ _)

public lemma reconstruct
    (d : Square Bool → ℝ) (md : Measurable d) (C : ℝ) (bd : ∀ z, ‖d z‖ ≤ C)
    (left : ℕ ↪ ℕ) (k b : ℕ)
    (h : ∀ c : ℝ, c ≠ 0 → ∀ l,
      (∫ s, ⟪r.row (left l) s, (eig r.Q c).starProjection (r.row k s)⟫ *
        (d (bitsOf r.b s) * num (bitsOf r.b s (left l) b)) ∂r.P) = 0) :
    (∫ z, d z * num (z k b) ∂r.law) = 0 := by
  have hs := edge_series r d md C bd left k b (fun _ _ => 0) h
  have hz : meanTerm (fun _ _ => 0) = fun _ => 0 := by
    funext c
    rw [meanTerm]
    simp only [Finset.sum_const_zero, mul_zero]
    rw [tendsto_const_nhds.limUnder_eq, mul_zero]
  rw [hz] at hs
  exact hs.unique hasSum_zero

end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda
