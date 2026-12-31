module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Unit periodicity and integration

Part of the Fourier foundations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open Extensions

open _root_.Filter
open scoped Topology ComplexConjugate

open MeasureTheory _root_.Set

variable {n : ℕ} {E : Type*} {f : V n → E}

instance : IsProbabilityMeasure (tvol (n := n)) := by
  constructor
  simp [tvol, Real.volume_Icc_pi]

/-- Unit lattice cell (basepoint is excluded corner). -/
def gridCell (a : V n) : Set (V n) :=
  univ.pi fun i => Ioc (a i) ((a+1) i)

theorem gridCell_ae_eq (a : V n) :
    gridCell a =ᵐ[volume] Icc a (a+1) :=
  Measure.univ_pi_Ioc_ae_eq_Icc

theorem tvol_cell : tvol = volume.restrict (gridCell (0 : V n)) := by
  simpa only [tvol, zero_add] using (Measure.restrict_congr_set (gridCell_ae_eq (0 : V n))).symm

theorem measurableSet_gridCell (a : V n) : MeasurableSet (gridCell a) :=
  MeasurableSet.pi (countable_univ) fun _ _ => measurableSet_Ioc

local instance : AddAction (Λ n) (V n) where
  vadd k x := x + grid k
  zero_vadd x := by change x + grid 0 = _; simp
  add_vadd k l x := by change x + grid (k+l) = x + grid l + grid k; rw [grid_add]; abel

local instance : MeasurableConstVAdd (Λ n) (V n) where
  measurable_const_vadd _ := measurable_id.add_const _

local instance : VAddInvariantMeasure (Λ n) (V n) volume where
  measure_preimage_vadd k _ hs :=
    (measurePreserving_add_right volume (grid k)).measure_preimage hs.nullMeasurableSet

theorem existsUnique_gridCell (a x : V n) : ∃! k, x + grid k ∈ gridCell a := by
  have hi (i : Fin n) : ∃! z : ℤ, x i + z ∈ Ioc (a i) ((a+1) i) := by
    simpa [zsmul_eq_mul] using existsUnique_add_zsmul_mem_Ioc one_pos (x i) (a i)
  choose k hk using fun i => (hi i).exists
  refine ⟨k, mem_univ_pi.mpr hk, fun l hl => funext fun i => (hi i).unique ?_ (hk i)⟩
  exact mem_univ_pi.mp hl i

theorem exists_grid_Icc (a x : V n) : ∃ k, x + grid k ∈ Icc a (a+1) := by
  obtain ⟨k,hk⟩ := (existsUnique_gridCell a x).exists
  exact ⟨k, fun i => (mem_univ_pi.mp hk i).1.le, fun i => (mem_univ_pi.mp hk i).2⟩

private theorem fundamental (a : V n) : IsAddFundamentalDomain (Λ n) (gridCell a) volume :=
  .mk' (measurableSet_gridCell a).nullMeasurableSet (existsUnique_gridCell a)

theorem tvol_add_measurePreserving (a : V n) :
    MeasurePreserving (· + a) tvol (volume.restrict (Icc a (a+1))) := by
  have h := (measurePreserving_add_right volume a).restrict_preimage
    (measurableSet_Icc (a := a) (b := a+1))
  rwa [preimage_add_const_Icc, sub_self, add_sub_cancel_left] at h

open Metric

theorem exists_closedBall_eq_Icc (x : V n) :
    ∃ a, closedBall x (1/2) = Icc a (a+1) := by
  refine ⟨fun i => x i - 1/2, ?_⟩
  rw [closedBall_pi _ (by norm_num), ← pi_univ_Icc]
  refine congrArg _ (funext fun i => ?_)
  simp only [Real.closedBall_eq_Icc, Pi.add_apply, Pi.one_apply]
  ring_nf

/-! ## Periodic functions -/

theorem ball_ae_eq_closedBall (x : V n) {r : ℝ} (hr : 0 < r) :
    ball x r =ᵐ[volume] closedBall x r := by
  simp only [ball_pi _ hr, closedBall_pi _ hr.le, Real.ball_eq_Ioo, Real.closedBall_eq_Icc]
  exact Measure.pi_Ioo_ae_eq_pi_Icc (f := fun i => x i - r) (g := fun i => x i + r)

namespace TPer

theorem add_grid (hf : TPer f) (x) (k) : f (x + grid k) = f x := hf x k

theorem sub_grid (hf : TPer f) (x) (k) : f (x - grid k) = f x := by
  rw [sub_eq_add_neg, ← grid_neg, hf]

theorem comp_add (hf : TPer f) (a) : TPer (fun x => f (x+a)) := by
  intro x k; dsimp only; rw [add_right_comm, hf]

theorem comp_neg (hf : TPer f) : TPer (fun x => f (-x)) := by
  intro x k; dsimp only; rw [neg_add, ← grid_neg, hf]

theorem range_eq (hf : TPer f) (a) : range f = f '' Icc a (a+1) := by
  refine subset_antisymm ?_ (image_subset_range ..)
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,hk⟩ := exists_grid_Icc a x
  exact ⟨_,hk,hf x k⟩

theorem isCompact_range [TopologicalSpace E] (hf : TPer f) (hc : Continuous f) :
    IsCompact (range f) := (hf.range_eq 0).symm ▸ isCompact_Icc.image hc

theorem uniformContinuous [PseudoMetricSpace E] (hp : TPer f) (hc : Continuous f) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have h := (isCompact_closedBall (0 : V n) 1).uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp h ε hε
  refine ⟨min (1/2) δ, lt_min (by norm_num) hδ, ?_⟩
  intro x y hxy
  obtain ⟨k,hk⟩ := exists_norm_add_grid_le x
  rw [← hp x k, ← hp y k]
  rw [← dist_add_right x y (grid k), lt_min_iff] at hxy
  refine H _ ?_ _ ?_ hxy.2
  · rw [mem_closedBall, dist_zero_right]; exact hk.trans (by norm_num)
  · rw [mem_closedBall]
    refine (dist_triangle _ (x+grid k) _).trans ?_
    rw [dist_comm, dist_zero_right]
    linarith [hxy.1]

theorem ae {P : V n → Prop} (hp : TPer P) (h : ∀ᵐ x ∂tvol, P x) :
    ∀ᵐ x ∂volume, P x := by
  rw [tvol_cell, ae_iff, Measure.restrict_apply' (measurableSet_gridCell _)] at h
  rw [ae_iff]
  refine (fundamental 0).measure_zero_of_invariant _ (fun k => ?_) h
  ext x
  rw [mem_vadd_set_iff_neg_vadd_mem]
  change (¬ P (x + grid (-k))) ↔ _
  rw [hp]; rfl

theorem eq_of_ae [TopologicalSpace E] [T2Space E] (hf : TPer f) {g : V n → E}
    (hg : TPer g) (cf : Continuous f) (cg : Continuous g) (h : f =ᵐ[tvol] g) :
    f = g :=
  (Continuous.ae_eq_iff_eq volume cf cg).mp ((hf.map₂ hg Eq).ae h)

variable [NormedAddCommGroup E]

theorem integrableOn_Icc (hf : TPer f) (a) :
    IntegrableOn f (Icc a (a+1)) ↔ Integrable f tvol := by
  rw [tvol_cell, IntegrableOn, ← Measure.restrict_congr_set (gridCell_ae_eq a)]
  exact (fundamental a).integrableOn_iff (fundamental 0) (fun k x => hf x k)

theorem integrable_comp_add (hf : TPer f) (a) :
    Integrable (fun x => f (x+a)) tvol ↔ Integrable f tvol :=
  ((tvol_add_measurePreserving a).integrable_comp_emb
    (Homeomorph.addRight a).measurableEmbedding).trans (hf.integrableOn_Icc _)

theorem integrableOn_closedBall (hf : TPer f) (x) :
    IntegrableOn f (closedBall x (1/2)) ↔ Integrable f tvol := by
  obtain ⟨a,ha⟩ := exists_closedBall_eq_Icc x
  rw [ha, hf.integrableOn_Icc]

theorem locallyIntegrable (hf : TPer f) (hi : Integrable f tvol) :
    LocallyIntegrable f := fun x =>
  ⟨_,closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 1/2),(hf.integrableOn_closedBall x).mpr hi⟩

private theorem negPreserving :
    MeasurePreserving Neg.neg
      (volume.restrict (closedBall (0 : V n) (1/2))) (volume.restrict (closedBall 0 (1/2))) := by
  have eq : Neg.neg ⁻¹' closedBall (0 : V n) (1/2) = closedBall 0 (1/2) := by
    ext; simp
  nth_rw 1 [← eq]
  exact (Measure.measurePreserving_neg (volume : Measure (V n))).restrict_preimage
    measurableSet_closedBall

theorem integrable_comp_neg (hf : TPer f) :
    Integrable (fun x => f (-x)) tvol ↔ Integrable f tvol := by
  rw [← hf.comp_neg.integrableOn_closedBall 0, ← hf.integrableOn_closedBall 0]
  exact negPreserving.integrable_comp_emb (Homeomorph.neg _).measurableEmbedding

variable [NormedSpace ℝ E]

theorem integral_Icc (hf : TPer f) (a) :
    ∫ x in Icc a (a+1), f x = ∫ x, f x ∂tvol := by
  rw [tvol_cell, ← Measure.restrict_congr_set (gridCell_ae_eq a)]
  exact (fundamental a).setIntegral_eq (fundamental 0) (fun k x => hf x k)

theorem integral_comp_add (hf : TPer f) (a) :
    ∫ x, f (x+a) ∂tvol = ∫ x, f x ∂tvol :=
  ((tvol_add_measurePreserving a).integral_comp
    (Homeomorph.addRight a).measurableEmbedding f).trans (hf.integral_Icc _)

theorem integral_closedBall (hf : TPer f) (a) :
    ∫ x in closedBall a (1/2), f x = ∫ x, f x ∂tvol := by
  obtain ⟨_,h⟩ := exists_closedBall_eq_Icc a
  rw [h, hf.integral_Icc]

theorem integral_ball (hf : TPer f) (a) :
    ∫ x in ball a (1/2), f x = ∫ x, f x ∂tvol := by
  rw [setIntegral_congr_set (ball_ae_eq_closedBall a (by norm_num)), hf.integral_closedBall]

theorem integral_comp_neg (hf : TPer f) :
    ∫ x, f (-x) ∂tvol = ∫ x, f x ∂tvol := by
  rw [← hf.comp_neg.integral_closedBall 0, ← hf.integral_closedBall 0]
  exact negPreserving.integral_comp (Homeomorph.neg _).measurableEmbedding _

end TPer

theorem integrable_tvol [NormedAddCommGroup E] (hf : Continuous f) :
    Integrable f tvol :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

open scoped ENNReal in
theorem memLp_tvol [NormedAddCommGroup E] (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p tvol := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono hC)

/-! ## Fourier coefficients -/

section Analyze

variable {g : V n → ℂ}

theorem analyze_congr (hg : Integrable g tvol) {g' : V n → ℂ}
    (h : g =ᵐ[tvol] g') : analyze g = analyze g' := by
  funext k
  rw [analyze_eq hg, analyze_eq (hg.congr h)]
  exact integral_congr_ae (EventuallyEq.rfl.mul h)

theorem TPer.analyze_comp_add (hp : TPer g) (hg : Integrable g tvol) (a k) :
    analyze (fun x => g (x+a)) k = osc k a * analyze g k := by
  rw [analyze_eq ((hp.integrable_comp_add a).mpr hg), analyze_eq hg]
  have h : TPer (fun x => osc (-k) x * g x) := (tper_osc _).map₂ hp _
  rw [← h.integral_comp_add a, ← integral_const_mul]
  congr 1; funext x
  rw [osc_at_add, ← mul_assoc, mul_left_comm, osc_mul_neg, mul_one]

theorem TPer.analyze_comp_neg (hp : TPer g) (hg : Integrable g tvol) (k) :
    analyze (fun x => g (-x)) k = analyze g (-k) := by
  rw [analyze_eq (hp.integrable_comp_neg.mpr hg), analyze_eq hg, neg_neg]
  have h : TPer (fun x => osc k x * g x) := (tper_osc _).map₂ hp _
  rw [← h.integral_comp_neg]
  simp only [osc_at_neg]

theorem analyze_at_zero (hg : Integrable g tvol) :
    analyze g 0 = ∫ x, g x ∂tvol := by simp [analyze_eq hg]

theorem exists_osc_neg_one {k : Λ n} (hk : k ≠ 0) : ∃ x, osc k x = -1 := by
  have hne : freq k ≠ 0 := freq_zero ▸ freq_injective.ne hk
  obtain ⟨i,hi⟩ : ∃ i, freq k i ≠ 0 := Function.ne_iff.mp hne
  refine ⟨Pi.single i (Real.pi / freq k i), ?_⟩
  rw [osc, dotProduct_single, mul_div_cancel₀ _ hi, cis, mul_comm, Complex.exp_pi_mul_I]

theorem analyze_const (c : ℂ) (k : Λ n) :
    analyze (fun _ => c) k = unit 0 k * c := by
  have h : Integrable (fun _ : V n => c) tvol := integrable_const _
  rw [unit_apply]; split
  · subst k; simp [analyze_at_zero h]
  · rename_i hk
    obtain ⟨x,hx⟩ := exists_osc_neg_one hk
    have e := (TPer.const c).analyze_comp_add h x k
    rw [hx] at e
    linear_combination e / 2

theorem analyze_osc (k : Λ n) : analyze (osc k) = unit k := by
  funext l
  simpa [analyze_const, unit_apply, sub_eq_zero] using analyze_osc_mul k (fun _ => 1) l

theorem analyze_synth {a : Arr (Λ n)} (ha : Summable a) : analyze (synth a) = a := by
  funext k
  rw [analyze_eq (integrable_tvol (continuous_synth ha))]
  simp only [synth_eq ha, ← tsum_mul_left]
  have hi (l : Λ n) := integrable_tvol ((continuous_osc l).mul_const (a l))
  rw [← integral_tsum_of_summable_integral_norm (fun l => integrable_osc_mul (hi l) (-k))]
  · simp [← analyze_eq (hi _), analyze_osc_mul, analyze_const, unit_apply, sub_eq_zero]
  · simpa using ha.norm

variable {I : Type}

theorem vanalyze_vsynth {a : FSeq n I} (ha : ∀ i, Summable (pr i a)) :
    vanalyze (vsynth a) = a :=
  funext fun p => congrFun (analyze_synth (ha p.2)) p.1

end Analyze

/-! ## Periodization -/

variable [NormedAddCommGroup E]

theorem tper_periodSum (g : V n → E) : TPer (periodSum g) := by
  intro x k
  simpa only [periodSum, Equiv.coe_addLeft, grid_add, add_assoc] using
    (Equiv.addLeft k).tsum_eq (fun l => g (x + grid l))

theorem periodSum_eq_ball {a x : V n} {r : ℝ}
    (hs : Function.support f ⊆ closedBall a r)
    (hx : dist x a < 1 - r) : periodSum f x = f x := by
  rw [periodSum, tsum_eq_single 0, grid_zero, add_zero]
  intro k hk
  by_contra h
  have h₁ : dist (x + grid k) a ≤ r := hs h
  have h₂ := dist_triangle_right (x + grid k) x a
  rw [dist_eq_norm, add_sub_cancel_left] at h₂
  linarith [one_le_norm_grid hk]

theorem periodSum_eq_of_small {x : V n} {r : ℝ}
    (hs : ∀ y, f y ≠ 0 → ‖y‖ ≤ r) (hx : ‖x‖ < 1 - r) :
    periodSum f x = f x := by
  refine periodSum_eq_ball (a := 0) (r := r) ?_ (by simpa)
  simpa [subset_def]

theorem periodSum_eqOn_ball {a : V n} (hs : Function.support f ⊆ closedBall a (1/2)) :
    EqOn (periodSum f) f (ball a (1/2)) :=
  fun _ hx => periodSum_eq_ball hs ((mem_ball.mp hx).trans_le (by norm_num))

theorem integral_comp_periodSum {a : V n} (hs : Function.support f ⊆ closedBall a (1/2))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : V n → E → F}
    (hp : TPer G) (hz : ∀ x, G x 0 = 0) :
    ∫ x, G x (periodSum f x) ∂tvol = ∫ x, G x (f x) := by
  have h : TPer (fun x => G x (periodSum f x)) := hp.map₂ (tper_periodSum f) (· <| ·)
  rw [← h.integral_ball a]
  trans ∫ x in ball a (1/2), G x (f x)
  · exact setIntegral_congr_fun measurableSet_ball
      (fun x hx => congrArg (G x) (periodSum_eqOn_ball hs hx))
  · rw [setIntegral_congr_set (ball_ae_eq_closedBall a (by norm_num))]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have : f x = 0 := by_contra fun hnz => hx (hs hnz)
    rw [this, hz]

private theorem meas_grid (hf : Integrable f) (k) :
    AEStronglyMeasurable (fun x => f (x + grid k)) tvol :=
  (hf.1.comp_measurePreserving (measurePreserving_add_right volume _)).restrict

private theorem summable_grid_aux (hf : Integrable f) :
    ∑' k, ∫⁻ x, ‖f (x + grid k)‖ₑ ∂tvol < ⊤ := by
  rw [tvol_cell]
  exact ((fundamental 0).lintegral_eq_tsum'' (fun x => ‖f x‖ₑ)).symm.trans_lt hf.2

private theorem summable_grid_aux' (hf : Integrable f) :
    ∫⁻ x, ∑' k, ‖f (x + grid k)‖ₑ ∂tvol < ⊤ := by
  rw [lintegral_tsum (fun k => (meas_grid hf k).enorm)]
  exact summable_grid_aux hf

theorem integrable_periodSum [CompleteSpace E] (hf : Integrable f) :
    Integrable (periodSum f) tvol :=
  ⟨.tsum (meas_grid hf),
   lt_of_le_of_lt (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)) (summable_grid_aux' hf)⟩

theorem integral_periodSum [NormedSpace ℝ E] (hf : Integrable f) :
    ∫ x, periodSum f x ∂tvol = ∫ x, f x := by
  unfold periodSum
  rw [integral_tsum (meas_grid hf) (summable_grid_aux hf).ne, tvol_cell]
  exact ((fundamental 0).integral_eq_tsum'' f hf).symm

theorem ae_summable_period (hf : Integrable f) :
    ∀ᵐ x ∂tvol, Summable (fun k => ‖f (x + grid k)‖) := by
  have hm := AEMeasurable.tsum (L := .unconditional _) (fun k => (meas_grid hf k).enorm)
  filter_upwards [ae_lt_top' hm (summable_grid_aux' hf).ne] with x hx
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)

theorem integral_norm_periodSum_le [CompleteSpace E] (hf : Integrable f) :
    ∫ x, ‖periodSum f x‖ ∂tvol ≤ ∫ x, ‖f x‖ := by
  rw [← integral_periodSum hf.norm]
  apply integral_mono_ae (integrable_periodSum hf).norm (integrable_periodSum hf.norm)
  filter_upwards [ae_summable_period hf] with x hx
  exact norm_tsum_le_tsum_norm hx

theorem analyze_periodSum {g : V n → ℂ} (hg : Integrable g) (k) :
    analyze (periodSum g) k = ft g (freq k) := by
  rw [analyze_eq (integrable_periodSum hg)]
  have hi := integral_periodSum (integrable_osc_mul hg (-k))
  simp only [periodSum, (tper_osc _).add_grid, tsum_mul_left] at hi
  refine hi.trans ?_
  simp only [ft, smul_eq_mul, osc, freq_neg, neg_dotProduct]

/-! ## Differentiation -/

theorem TPer.exists_bound (hp : TPer f) (hc : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (hp.isCompact_range hc).exists_bound_of_continuousOn continuousOn_id
  exact ⟨C,fun x => hC _ (mem_range_self x)⟩

section
variable [NormedSpace ℝ E]

protected theorem TPer.fderiv (hp : TPer f) : TPer (fderiv ℝ f) := by
  intro x k
  simp only [← fderiv_comp_add_right (grid k), hp.add_grid]

protected theorem TPer.pd (hp : TPer f) (i) : TPer (pd i f) :=
  hp.fderiv.map (· (Pi.single i 1))

protected theorem TPer.pds (hp : TPer f) (l) : TPer (pds l f) := by
  induction l with
  | nil => exact hp
  | cons i l ih => exact ih.pd i

theorem TPer.integral_fderiv (hp : TPer f) (hc : ContDiff ℝ 1 f) :
    ∫ x, fderiv ℝ f x ∂tvol = 0 := by
  have hi (y) := (hp.integrable_comp_add y).mpr (integrable_tvol hc.continuous)
  have hd := hc.continuous_fderiv one_ne_zero
  obtain ⟨C,hC⟩ := hp.fderiv.exists_bound hd
  have hdif (x y : V n) : HasFDerivAt (fun z => f (x + z)) (fderiv ℝ f (x+y)) y :=
    (hasFDerivAt_comp_add_left _).mpr (hc.differentiable one_ne_zero _).hasFDerivAt
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y x => fderiv ℝ f (x+y)) univ_mem
    (.of_forall fun y => (hi y).1) (hi 0)
    (by simpa using hd.aestronglyMeasurable (μ := tvol))
    (.of_forall fun x y _ => hC _) (integrable_const C)
    (.of_forall fun x y _ => hdif x y)
  simp only [hp.integral_comp_add, add_zero] at h
  exact h.unique (hasFDerivAt_const _ _)

theorem TPer.integral_pd (hp : TPer f) (hc : ContDiff ℝ 1 f) (i) :
    ∫ x, pd i f x ∂tvol = 0 := by
  unfold pd
  rw [← ContinuousLinearMap.integral_apply
    (integrable_tvol (hc.continuous_fderiv one_ne_zero)), hp.integral_fderiv hc]
  rfl

variable {g : V n → ℂ}

theorem analyze_pd (hp : TPer g) (hc : ContDiff ℝ 1 g) (i) :
    analyze (pd i g) = diffOp i (analyze g) := by
  funext k
  have hp' : TPer (fun x => osc (-k) x * g x) := (tper_osc _).map₂ hp _
  have ho : ContDiff ℝ 1 (osc (-k)) := contDiff_osc _
  have h := hp'.integral_pd (ho.mul hc) i
  simp only [pd_fun_mul (ho.differentiable one_ne_zero _) (hc.differentiable one_ne_zero _),
    pd_osc, freq_neg, Pi.neg_apply] at h
  simp only [Complex.ofReal_neg, mul_neg, mul_assoc (-(Complex.I * _))] at h
  have hg := integrable_tvol hc.continuous
  have hd := integrable_tvol (hc.pd (m := 0) i (by simp)).continuous
  rw [integral_add ((integrable_osc_mul hg _).const_mul _) (integrable_osc_mul hd _),
    integral_const_mul, neg_mul, neg_add_eq_zero] at h
  rw [diffOp_apply, analyze_eq hd, analyze_eq hg, h]

variable {I : Type} [Fintype I] {F : V n → I → ℂ}

theorem vanalyze_pd (hp : TPer F) (hc : ContDiff ℝ 1 F) (i) :
    vanalyze (pd i F) = vdiffOp i (vanalyze F) := by
  funext p
  have hc' := contDiff_pi.mp hc p.2
  simp only [vanalyze_apply, ← pd_apply (hc.differentiable one_ne_zero _)]
  rw [show (fun x => pd i (fun y => F y p.2) x) = pd i (fun y => F y p.2) from rfl,
    analyze_pd (hp.map (· p.2)) hc']
  rfl

theorem analyze_pds (hp : TPer g) (l : List (Fin n)) (hc : ContDiff ℝ l.length g) :
    analyze (pds l g) = diffsOp l (analyze g) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [pds_cons, diffsOp_cons, LinearMap.comp_apply, analyze_pd (hp.pds _) (hc.pds l _),
      ih (hc.of_le _)] <;> simp [add_comm]

theorem vanalyze_pds (hp : TPer F) (l : List (Fin n)) (hc : ContDiff ℝ l.length F) :
    vanalyze (pds l F) = vdiffsOp l (vanalyze F) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [pds_cons, vdiffsOp_cons, LinearMap.comp_apply, vanalyze_pd (hp.pds _) (hc.pds l _),
      ih (hc.of_le _)] <;> simp [add_comm]
end

/-! ## Periodization for compact support -/

open scoped _root_.ContDiff

theorem grid_mem_freqBall {R r : ℝ} {x : V n} (hx : ‖x‖ ≤ r) {k : Λ n}
    (hk : ‖x + grid k‖ ≤ R) : k ∈ freqBall n (2*Real.pi*(R+r)) := by
  rw [mem_freqBall, norm_freq, ← norm_grid]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using (norm_sub_le (x + grid k) x).trans (add_le_add hk hx)

theorem periodSum_as_sum {R r : ℝ} (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R)
    {x} (hx : ‖x‖ ≤ r) :
    periodSum f x = ∑ k ∈ freqBall n (2*Real.pi*(R+r)), f (x + grid k) := by
  refine tsum_eq_sum fun k hk => ?_
  by_contra h
  exact hk (grid_mem_freqBall hx (hs _ h))

theorem eventually_periodSum (hf : HasCompactSupport f) (x) :
    ∀ᶠ S in atTop, ∀ᶠ y in 𝓝 x,
      (∀ k ∉ S, f (y + grid k) = 0) ∧ periodSum f y = ∑ k ∈ S, f (y + grid k) := by
  obtain ⟨R,hR⟩ := hf.isCompact.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (freqBall n (2*Real.pi*(R+(‖x‖+1))))] with S hS
  filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_add_one ‖x‖))] with y hy
  refine (fun h => ⟨h,tsum_eq_sum h⟩) ?_
  intro k hk
  by_contra h
  exact hk (hS (grid_mem_freqBall hy (hR _ (subset_tsupport _ h))))

theorem hasSum_period (hf : HasCompactSupport f) (x) :
    HasSum (fun k => f (x + grid k)) (periodSum f x) := by
  apply tendsto_const_nhds.congr'
  exact (eventually_periodSum hf x).mono fun S h => h.self_of_nhds.2

theorem eventuallyEq_periodSum (hf : HasCompactSupport f) (x) :
    ∀ᶠ S in atTop, periodSum f =ᶠ[𝓝 x] fun y => ∑ k ∈ S, f (y + grid k) :=
  (eventually_periodSum hf x).mono fun _ h => h.mono fun _ hy => hy.2

theorem continuous_periodSum (hf : HasCompactSupport f) (hc : Continuous f) :
    Continuous (periodSum f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S,h⟩ := (eventuallyEq_periodSum hf x).exists
  refine ContinuousAt.congr ?_ h.symm
  fun_prop

variable [NormedSpace ℝ E]

theorem contDiff_periodSum (hf : HasCompactSupport f) {m} (hc : ContDiff ℝ m f) :
    ContDiff ℝ m (periodSum f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨S,h⟩ := (eventuallyEq_periodSum hf x).exists
  refine ContDiffAt.congr_of_eventuallyEq ?_ h
  fun_prop

theorem compact_pd (hf : HasCompactSupport f) (i) : HasCompactSupport (pd i f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : V n →L[ℝ] E => L (Pi.single i 1)) rfl

theorem compact_pds (hf : HasCompactSupport f) (l) : HasCompactSupport (pds l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact compact_pd ih i

theorem pd_periodSum (hf : HasCompactSupport f) (hd : Differentiable ℝ f) (i) :
    pd i (periodSum f) = periodSum (pd i f) := by
  funext x
  obtain ⟨S,h,h'⟩ := ((eventuallyEq_periodSum hf x).and
    (eventuallyEq_periodSum (compact_pd hf i) x)).exists
  rw [h.pd_eq, h'.eq_of_nhds]
  rw [pd_fun_sum]
  · simp only [pd, fderiv_comp_add_right]
  · intro k _
    fun_prop

theorem pds_periodSum (hf : HasCompactSupport f) (l : List (Fin n))
    (hc : ContDiff ℝ l.length f) :
    pds l (periodSum f) = periodSum (pds l f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pds_cons, ih (hc.of_le (by simp)), pds_cons, pd_periodSum (compact_pds hf l)]
    exact (hc.pds (m := 1) l (by simp [add_comm])).differentiable one_ne_zero

/-! ## Partition of unity -/

structure TorBumpSpec (b : V n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  nonneg : ∀ x, 0 ≤ b x
  support : tsupport b ⊆ ball 0 (3/4)
  periodSum_one : ∀ x, periodSum b x = 1

theorem exists_torBump : ∃ b : V n → ℝ, TorBumpSpec b := by
  obtain ⟨g,hs,hc,hr⟩ :=
    (isOpen_ball : IsOpen (ball (0 : V n) (2/3))).exists_contDiff_support_eq (n := ⊤)
  have hnn (x) : 0 ≤ g x := (hr (mem_range_self x)).1
  have hsub : Function.support g ⊆ closedBall 0 (2/3) := hs ▸ ball_subset_closedBall
  have hk := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) hsub
  have hpos (x) : 0 < periodSum g x := by
    obtain ⟨k,hk'⟩ := exists_norm_add_grid_le x
    have hmem : x + grid k ∈ Function.support g := by
      rw [hs, mem_ball, dist_zero_right]; exact hk'.trans_lt (by norm_num)
    apply lt_of_lt_of_le ((hnn _).lt_of_ne' hmem)
    exact (hasSum_period hk x).summable.le_tsum k (fun _ _ => hnn _)
  refine ⟨fun x => g x / periodSum g x, hc.div (contDiff_periodSum hk hc)
    (fun x => (hpos x).ne'), fun _ => div_nonneg (hnn _) (hpos _).le, ?_, ?_⟩
  · refine (closure_minimal ?_ isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num : (2:ℝ)/3 < 3/4))
    intro x hx
    apply hsub
    intro h
    exact hx (by dsimp; rw [h, zero_div])
  · intro x
    rw [periodSum]
    simp only [(tper_periodSum g).add_grid, div_eq_mul_inv, tsum_mul_right]
    exact mul_inv_cancel₀ (hpos x).ne'

/-- Smooth partition function, summing to one over lattice translates. -/
def torBump : V n → ℝ := exists_torBump.choose

theorem torBump_spec : TorBumpSpec (torBump (n := n)) :=
  exists_torBump.choose_spec

theorem contDiff_torBump : ContDiff ℝ ∞ (torBump (n := n)) := torBump_spec.smooth

theorem compact_torBump : HasCompactSupport (torBump (n := n)) :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _)
    (torBump_spec.support.trans ball_subset_closedBall)

theorem torBump_nonneg (x : V n) : 0 ≤ torBump x := torBump_spec.nonneg _

theorem periodSum_torBump (x : V n) : periodSum torBump x = 1 := torBump_spec.periodSum_one _

theorem hasSum_torBump (x : V n) : HasSum (fun k => torBump (x + grid k)) 1 := by
  simpa only [periodSum_torBump] using hasSum_period compact_torBump x

theorem torBump_le_one (x : V n) : torBump x ≤ 1 := by
  rw [← (hasSum_torBump x).tsum_eq]
  simpa using (hasSum_torBump x).summable.le_tsum 0 (fun _ _ => torBump_nonneg _)

theorem torBump_one {x : V n} (hx : ‖x‖ < 1/4) : torBump x = 1 := by
  have hs := (subset_tsupport _).trans
    ((torBump_spec (n := n)).support.trans ball_subset_closedBall)
  rw [← periodSum_eq_ball hs, periodSum_torBump]
  rw [dist_zero_right]
  exact hx.trans_le (by norm_num)

theorem TPer.periodSum_torBump_smul (hp : TPer f) :
    periodSum (fun x => torBump x • f x) = f := by
  funext x
  have h := (hasSum_torBump x).smul_const (f x)
  rw [one_smul] at h
  simpa only [periodSum, hp.add_grid] using h.tsum_eq

theorem TPer.integrable_torBump_smul (hp : TPer f) (hf : Integrable f tvol) :
    Integrable (fun x => torBump x • f x) :=
  (hp.locallyIntegrable hf).integrable_smul_left_of_hasCompactSupport
    contDiff_torBump.continuous compact_torBump

theorem TPer.integral_torBump_smul (hp : TPer f) (hf : Integrable f tvol) :
    ∫ x, torBump x • f x = ∫ x, f x ∂tvol := by
  rw [← integral_periodSum (hp.integrable_torBump_smul hf), hp.periodSum_torBump_smul]

theorem analyze_eq_ft_torBump {g : V n → ℂ} (hp : TPer g) (hg : Integrable g tvol) (k) :
    analyze g k = ft (fun x => torBump x • g x) (freq k) := by
  rw [← analyze_periodSum (hp.integrable_torBump_smul hg), hp.periodSum_torBump_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
