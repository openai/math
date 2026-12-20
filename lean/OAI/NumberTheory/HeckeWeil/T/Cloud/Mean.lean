module
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# A stationary mean by separation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open MeasureTheory Filter Topology
open scoped Classical

namespace Mean

universe u

variable {X : Type u} [TopologicalSpace X]
variable {E : Type} [AddCommMonoid E]

/-- Action by continuous maps. -/
structure Action (E X : Type*) [AddCommMonoid E] [TopologicalSpace X] where
  τ : E → C(X, X)
  zero (x) : τ 0 x = x
  add (a b x) : τ (a + b) x = τ a (τ b x)

variable (A : Action E X) (S : AddSubmonoid C(X, ℝ))

/-- Positivity desiderata closed under shift/addition, and feasible singly. -/
structure Good : Prop where
  pos {f} : 0 ≤ f → f ∈ S
  feasible {f} : f ∈ S → ∃ x, 0 ≤ f x
  stable {f} : f ∈ S → ∀ a, f.comp (A.τ a) ∈ S

/-- Saturate by admitting any function with a sum of translates in `S`. -/
def sat : Set C(X, ℝ) :=
  {f | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (a : I → E), (∑ i, f.comp (A.τ (a i))) ∈ S}

lemma sat_of_mem {f} (hf : f ∈ S) : f ∈ sat A S := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, ?_⟩
  dsimp only
  rw [show f.comp (A.τ 0) = f by ext; simp [A.zero]]
  simpa

lemma sat_scale {f} (hf : f ∈ sat A S) (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ((m : ℝ) / n) • f ∈ sat A S := by
  obtain ⟨I, _, _, a, ha⟩ := hf
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine ⟨Fin n × I, inferInstance, inferInstance, fun i => a i.2, ?_⟩
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [show ∀ i, (((m : ℝ) / n) • f).comp (A.τ (a i)) = ((m : ℝ) / n) • f.comp (A.τ (a i))
    from fun _ => rfl]
  rw [← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ n, smul_smul,
    mul_div_cancel₀ _ (by positivity),
    Nat.cast_smul_eq_nsmul]
  exact S.nsmul_mem ha _

lemma scale_cl {f} (hf : f ∈ closure (sat A S)) {r : ℝ} (hr : 0 ≤ r) :
    r • f ∈ closure (sat A S) := by
  have h := (tendsto_nat_floor_mul_div_atTop hr).comp tendsto_natCast_atTop_atTop
  apply isClosed_closure.mem_of_tendsto (h.smul (tendsto_const_nhds (x := f)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact map_mem_closure (continuous_const_smul _) hf fun g hg =>
    sat_scale A S hg _ hn

variable {A S} (h : Good A S)
include h

lemma add_sat {f g} (hf : f ∈ sat A S) (hg : g ∈ sat A S) : f + g ∈ sat A S := by
  obtain ⟨I, _, _, a, u⟩ := hf
  obtain ⟨J, _, _, b, v⟩ := hg
  refine ⟨I × J, inferInstance, inferInstance, fun i => a i.1 + b i.2, ?_⟩
  have h1 := S.sum_mem (t := Finset.univ) fun j _ => h.stable u (b j)
  have h2 := S.sum_mem (t := Finset.univ) fun i _ => h.stable v (a i)
  convert S.add_mem h1 h2 using 1
  ext x
  simp only [Fintype.sum_prod_type, ContinuousMap.sum_apply, ContinuousMap.add_apply,
    ContinuousMap.comp_apply, Finset.sum_add_distrib, ← A.add]
  rw [Finset.sum_comm]
  simp [add_comm]

lemma convex : Convex ℝ (closure (sat A S)) :=
  fun _ hx _ hy _ _ ha hb _ =>
    map_mem_closure₂ continuous_add (scale_cl A S hx ha) (scale_cl A S hy hb)
      (fun _ h₁ _ h₂ => add_sat h h₁ h₂)

variable [CompactSpace X]

lemma disj : (-1 : C(X, ℝ)) ∉ closure (sat A S) := by
  intro bad
  obtain ⟨f, hf, ⟨I, _, _, a, ha⟩⟩ := mem_closure_iff.mp bad (Metric.ball (-1) 1)
    Metric.isOpen_ball (Metric.mem_ball_self one_pos)
  have g (x : X) : f x < 0 := by
    have k : dist (f x) (-1) < 1 :=
      (ContinuousMap.dist_apply_le_dist (x := x) (f := f) (g := -1)).trans_lt hf
    rw [Real.dist_eq, abs_lt] at k
    linarith only [k.2]
  obtain ⟨x, hx⟩ := h.feasible ha
  rw [ContinuousMap.sum_apply] at hx
  exact hx.not_gt (Finset.sum_neg (fun _ _ => g _) Finset.univ_nonempty)

lemma coboundary (f : C(X, ℝ)) (a : E) :
    f.comp (A.τ a) - f ∈ closure (sat A S) := by
  let g := f.comp (A.τ a) - f
  have hg : Tendsto (fun r : ℝ => g + r • (1 : C(X, ℝ))) (𝓝[>] 0) (𝓝 g) := by
    nth_rw 2 [show g = g + (0 : ℝ) • (1 : C(X, ℝ)) by simp]
    exact tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.smul tendsto_const_nhds))
  apply mem_closure_of_tendsto hg
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖f‖ / r)
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by
    exact_mod_cast (show (0 : ℝ) < n from lt_of_le_of_lt (by positivity) hn))
  refine ⟨Fin n, inferInstance, inferInstance, fun i => i.val • a, h.pos ?_⟩
  intro x
  change 0 ≤ (∑ i : Fin n, (g + r • 1).comp (A.τ (i.val • a))) x
  simp only [ContinuousMap.sum_apply, ContinuousMap.comp_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one, g,
    ContinuousMap.sub_apply, ← A.add,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have tel := Finset.sum_range_sub (fun i => f (A.τ (i • a) x)) n
  rw [← Fin.sum_univ_eq_sum_range] at tel
  simp only [succ_nsmul'] at tel
  rw [tel]
  have g1 (y) : |f y| ≤ ‖f‖ := f.norm_coe_le_norm y
  linarith only [(abs_le.mp (g1 (A.τ (n • a) x))).1, (abs_le.mp (g1 (A.τ (0 • a) x))).2,
    (div_lt_iff₀ hr).mp hn]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- A stationary Radon probability simultaneously meeting those desiderata. -/
theorem stationary :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ a, μ.map (A.τ a) = μ) ∧
      ∀ f ∈ S, 0 ≤ ∫ x, f x ∂μ := by
  obtain ⟨L, b, hb, hL⟩ := geometric_hahn_banach_point_closed (convex h) isClosed_closure (disj h)
  have inc {f} (hf : f ∈ S) := subset_closure (sat_of_mem A S hf)
  have b0 := hL 0 (inc S.zero_mem)
  rw [map_neg] at hb
  rw [map_zero] at b0
  have L1 : 0 < L 1 := by linarith
  let l := (L 1)⁻¹ • L
  have pos {f} (hf : f ∈ closure (sat A S)) : 0 ≤ l f := by
    apply mul_nonneg (inv_nonneg.mpr L1.le)
    by_contra! neg
    change L f < 0 at neg
    have k := hL _ (scale_cl _ _ hf (div_nonneg_of_nonpos b0.le neg.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ neg.ne] at k
    exact k.false
  have mono : Monotone l := by
    intro f g le
    rw [← sub_nonneg, ← map_sub]
    exact pos (inc (h.pos (fun x => sub_nonneg.mpr (le x))))
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ := {
    toFun := fun f => l f.toContinuousMap
    map_add' := fun _ _ => map_add l _ _
    map_smul' := fun _ _ => map_smul l _ _
    monotone' := fun _ _ e => mono e }
  let μ := RealRMK.rieszMeasure Λ
  have int (f : C(X, ℝ)) : ∫ x, f x ∂μ = l f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  have reg : μ.Regular := by dsimp [μ]; infer_instance
  have prob : IsProbabilityMeasure μ := by
    have t := int 1
    rw [show l 1 = 1 from inv_mul_cancel₀ L1.ne'] at t
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] at t
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← Measure.real_def, t, ENNReal.ofReal_one]
  refine ⟨μ, prob, reg, ?_, fun f hf => (int f).symm ▸ pos (inc hf)⟩
  intro a
  have ir : (μ.map (A.τ a)).InnerRegular := .map_of_continuous (A.τ a).continuous
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  change (∫ x, f.toContinuousMap x ∂_) = _
  rw [integral_map (A.τ a).continuous.measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let g := f.toContinuousMap
  change (∫ x, g.comp (A.τ a) x ∂μ) = ∫ x, g x ∂μ
  rw [int, int]
  have lo := pos (coboundary h g a)
  have hi := pos (coboundary h (-g) a)
  rw [show (-g).comp (A.τ a) = -(g.comp (A.τ a)) from rfl, map_sub, map_neg, map_neg] at hi
  rw [map_sub] at lo
  linarith only [hi, lo]

end Mean

end OAI.NumberTheory.HeckeWeil.T
