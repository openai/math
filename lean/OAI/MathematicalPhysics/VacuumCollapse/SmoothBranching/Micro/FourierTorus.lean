module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Parseval and multiplication

Part of the Fourier foundations.

* Plancherel theorem with the representative on `V n` and
  normalized measure `tvol`; function needn't be periodic.
* Including surjectivity: every ℓ² sequence comes from an L² function.
* Product of L² functions corresponds to convolution; this also
  computes `mulOp`. Operator bounds under an L∞ hypothesis.
* Vector and matrix versions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Filter
open scoped Topology ComplexConjugate

open MeasureTheory
open scoped ENNReal

variable {n : ℕ} {f g : V n → ℂ} {a b : Arr (Λ n)}

/-! ## Comparison to Mathlib

Use the product of add circles; transfer Parseval. This section is
private (our API doesn't expose quotient, Hilbert space or Lp space).
-/

section

open UnitAddTorus

private local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev Q (n : ℕ) := UnitAddTorus (Fin n)

private def embed (z : Q n) : V n := (measurableEquivPiIoc 0 z).1

private def wrap (x : V n) : Q n := fun i => x i

private theorem wrap_embed (z : Q n) : wrap (embed z) = z :=
  (measurableEquivPiIoc 0).symm_apply_apply z

private def repSet : Set (V n) := {x | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}

private theorem repSet_eq : repSet = gridCell (0 : V n) :=
  Set.ext fun _ => Set.mem_univ_pi.symm

private theorem measurable_repSet : MeasurableSet (repSet (n := n)) := by
  rw [repSet_eq]; exact measurableSet_gridCell _

private theorem embed_pres :
    MeasurePreserving (embed (n := n)) volume tvol := by
  rw [tvol_cell, ← repSet_eq]
  exact (measurePreserving_subtype_coe measurable_repSet).comp
    (measurePreserving_equivPiIoc 0)

private theorem embed_emb : MeasurableEmbedding (embed (n := n)) :=
  (.subtype_coe measurable_repSet : MeasurableEmbedding _).comp
    (measurableEquivPiIoc 0).measurableEmbedding

private theorem wrap_pres :
    MeasurePreserving (wrap (n := n)) tvol volume := by
  have hm : Measurable (wrap (n := n)) := Measurable.of_eval fun i =>
    AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  refine ⟨hm, ?_⟩
  rw [← embed_pres.map_eq, Measure.map_map hm embed_emb.measurable,
    show wrap ∘ embed = (@id (Q n)) from funext wrap_embed, Measure.map_id]

private theorem mode_embed (k : Λ n) (z : Q n) :
    mFourier k z = osc k (embed z) := by
  conv_lhs => rw [← wrap_embed z]
  rw [osc, dotProduct, cis_sum]
  change ∏ i, fourier (k i) (wrap (embed z) i) = _
  refine Finset.prod_congr rfl fun i _ => ?_
  change fourier (k i) ((embed z i : ℝ) : UnitAddCircle) = _
  rw [fourier_coe_apply, freq_apply, cis]
  push_cast
  congr 1
  ring

private theorem wrap_per : TPer (wrap (n := n)) := by
  intro x k; funext i
  change ((x i + grid k i : ℝ) : UnitAddCircle) = _
  rw [AddCircle.coe_add, grid_apply, ← zsmul_one, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero, add_zero]
  rfl

private theorem coeff (hf : MemLp f 2 tvol) {F : Q n → ℂ}
    (he : F =ᵐ[volume] f ∘ embed) : mFourierCoeff F = analyze f := by
  funext k
  rw [analyze_eq (hf.integrable one_le_two), ← embed_pres.integral_comp embed_emb]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz, mode_embed, smul_eq_mul]
  rfl

/-- Parseval's identity on the unit cube. -/
theorem hasSum_analyze_pair (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) :
    HasSum (fun k => conj (analyze f k) * analyze g k)
      (∫ x, conj (f x) * g x ∂tvol) := by
  have hF := hf.comp_measurePreserving embed_pres
  have hG := hg.comp_measurePreserving embed_pres
  rw [← coeff hf hF.coeFn_toLp, ← coeff hg hG.coeFn_toLp, ← embed_pres.integral_comp embed_emb]
  convert hasSum_prod_mFourierCoeff (hF.toLp _) (hG.toLp _) using 1
  exact integral_congr_ae ((hF.coeFn_toLp.symm.fun_comp conj).mul hG.coeFn_toLp.symm)

theorem hasSum_analyze_sq (hf : MemLp f 2 tvol) :
    HasSum (fun k => ‖analyze f k‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂tvol) := by
  have hF := hf.comp_measurePreserving embed_pres
  rw [← coeff hf hF.coeFn_toLp, ← embed_pres.integral_comp embed_emb]
  convert hasSum_sq_mFourierCoeff (hF.toLp _) using 1
  exact integral_congr_ae (hF.coeFn_toLp.symm.fun_comp (fun z => ‖z‖ ^ 2))

/-- Surjectivity onto ℓ²; we can even pick an exactly periodic representative. -/
theorem Fits.exists_analyze (ha : Fits 1 a) :
    ∃ f, TPer f ∧ MemLp f 2 tvol ∧ analyze f = a := by
  have h : Memℓp a 2 := by
    apply memℓp_gen
    simpa using ha.summable_sq
  obtain ⟨F, hF⟩ := mFourierBasis.repr.surjective ⟨a, h⟩
  have hf := (Lp.memLp F).comp_measurePreserving wrap_pres
  have he : ⇑F =ᵐ[volume] (F ∘ wrap) ∘ embed :=
    .of_forall fun z => congrArg F (wrap_embed z).symm
  refine ⟨F ∘ wrap, wrap_per.map F, hf, ?_⟩
  funext k
  rw [← coeff hf he, ← mFourierBasis_repr, hF]

end

/-! ## Parseval -/

variable {r s c : ℝ}

theorem fits_analyze (hf : MemLp f 2 tvol) : Fits 1 (analyze f) :=
  fits_iff.mpr (by simpa using (hasSum_analyze_sq hf).summable)

theorem pair_analyze (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) :
    pair (analyze f) (analyze g) = ∫ x, conj (f x) * g x ∂tvol :=
  ((fits_analyze hf).hasSum_pair_one (fits_analyze hg)).unique (hasSum_analyze_pair hf hg)

theorem wnorm_analyze_sq (hf : MemLp f 2 tvol) :
    wnorm 1 (analyze f) ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂tvol := by
  apply (fits_analyze hf).energy.unique
  simpa using hasSum_analyze_sq hf

theorem ball_analyze_iff (hf : MemLp f 2 tvol) :
    Ball 1 (analyze f) r ↔ 0 ≤ r ∧ ∫ x, ‖f x‖ ^ 2 ∂tvol ≤ r ^ 2 :=
  ball_iff_energy (by simpa using hasSum_analyze_sq hf)

theorem analyze_eq_zero (hf : MemLp f 2 tvol) : analyze f = 0 ↔ f =ᵐ[tvol] 0 := by
  constructor
  · intro h
    have h₁ : ∫ x, ‖f x‖ ^ 2 ∂tvol = 0 := by rw [← wnorm_analyze_sq hf, h]; simp
    have h₂ := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf.norm.integrable_sq).mp h₁
    filter_upwards [h₂]
    simp
  · intro h
    rw [analyze_congr (hf.integrable one_le_two) h, map_zero]

theorem analyze_inj (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) :
    analyze f = analyze g ↔ f =ᵐ[tvol] g := by
  rw [← sub_eq_zero, ← map_sub, analyze_eq_zero (hf.sub hg)]
  simp [EventuallyEq, sub_eq_zero]

theorem ball_analyze_mono (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol)
    (h : ∀ᵐ x ∂tvol, ‖f x‖ ≤ ‖g x‖) (hb : Ball 1 (analyze g) r) :
    Ball 1 (analyze f) r :=
  (ball_analyze_iff hf).mpr ⟨hb.nonneg, (integral_mono_ae hf.norm.integrable_sq
    hg.norm.integrable_sq (h.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx _)).trans
    ((ball_analyze_iff hg).mp hb).2⟩

theorem ball_analyze_of_bound (hf : AEStronglyMeasurable f tvol)
    (h : ∀ᵐ x ∂tvol, ‖f x‖ ≤ r) :
    Ball 1 (analyze f) r := by
  obtain ⟨x, hx⟩ := h.exists
  have hf' : MemLp f 2 tvol := .of_bound hf r h
  rw [ball_analyze_iff hf']
  refine ⟨(norm_nonneg _).trans hx, ?_⟩
  simpa using integral_mono_ae hf'.norm.integrable_sq (integrable_const (r^2))
    (h.mono fun _ hy => pow_le_pow_left₀ (norm_nonneg _) hy _)

theorem ball_analyze (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ r) :
    Ball 1 (analyze f) r :=
  ball_analyze_of_bound hf.aestronglyMeasurable (.of_forall h)

theorem eq_of_analyze (pf : TPer f) (cf : Continuous f)
    (pg : TPer g) (cg : Continuous g)
    (h : analyze f = analyze g) : f = g :=
  pf.eq_of_ae pg cf cg ((analyze_inj (memLp_tvol cf _) (memLp_tvol cg _)).mp h)

theorem synth_analyze_ae (hf : MemLp f 2 tvol) (hs : Summable (analyze f)) :
    synth (analyze f) =ᵐ[tvol] f :=
  (analyze_inj (memLp_tvol (continuous_synth hs) _) hf).mp (analyze_synth hs)

theorem synth_analyze (pf : TPer f) (cf : Continuous f) (hs : Summable (analyze f)) :
    synth (analyze f) = f :=
  eq_of_analyze (tper_synth _) (continuous_synth hs) pf cf (analyze_synth hs)

theorem synth_ft_period (hf : HasCompactSupport f) (cf : Continuous f)
    (hs : Summable (fun k => ft f (freq k))) :
    synth (fun k => ft f (freq k)) = periodSum f := by
  have e := funext (analyze_periodSum (cf.integrable_of_hasCompactSupport hf))
  rw [← e] at hs ⊢
  exact synth_analyze (tper_periodSum f) (continuous_periodSum hf cf) hs

theorem pair_synth (ha : Summable a) (hb : Summable b) :
    pair a b = ∫ x, conj (synth a x) * synth b x ∂tvol := by
  rw [← pair_analyze (memLp_tvol (continuous_synth ha) _)
    (memLp_tvol (continuous_synth hb) _), analyze_synth ha, analyze_synth hb]

theorem wtendsto_analyze_uniform {ι : Type*} {l : Filter ι} {F : ι → V n → ℂ}
    (hf : Continuous f) (hF : ∀ᶠ i in l, Continuous (F i)) (h : TendstoUniformly F f l) :
    WTendsto 1 (fun i => analyze (F i)) l (analyze f) := by
  intro ε hε
  filter_upwards [hF, Metric.tendstoUniformly_iff.mp h ε hε] with i hi hi'
  rw [← map_sub]
  exact ball_analyze (hi.sub hf) (fun x => by simpa [← dist_eq_norm, dist_comm] using (hi' x).le)

/-! ## Multiplication -/

theorem memLp_osc_mul {p : ℝ≥0∞} (hf : MemLp f p tvol) (k) :
    MemLp (fun x => osc k x * f x) p tvol :=
  hf.mono ((continuous_osc k).aestronglyMeasurable.mul hf.aestronglyMeasurable) (by simp)

theorem hasSum_analyze_mul (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) (k) :
    HasSum (fun l => analyze f (k-l) * analyze g l) (analyze (f*g) k) := by
  have h := hasSum_analyze_pair (memLp_osc_mul hf (-k)).star hg
  rw [← flipConj_analyze] at h
  rw [analyze_eq (hf.integrable_mul hg)]
  simpa [flipConj_apply, analyze_osc_mul, sub_eq_add_neg, add_comm, mul_assoc] using h

theorem mulOp_analyze (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) :
    mulOp f (analyze g) = analyze (f*g) := by
  funext k
  rw [mulOp_eq, convOp_eq, scalarK_apply]
  exact freqSum_eq_of_hasSum (hasSum_analyze_mul hf hg k)

theorem mulOp_eq_analyze (hf : MemLp f 2 tvol) (ha : Summable a) :
    mulOp f a = analyze (f * synth a) := by
  rw [← mulOp_analyze hf (memLp_tvol (continuous_synth ha) _), analyze_synth ha]

theorem FinSupp.mulOp_apply (ha : FinSupp a) (f : V n → ℂ) :
    mulOp f a = analyze (f * synth a) := by
  refine ha.induction (fun b => mulOp f b = analyze (f * synth b)) ?_ ?_ ?_ ?_
  · simp
  · intro k; rw [synth_unit, mul_comm]
    funext l
    exact (mat_mulOp f l k).trans (analyze_osc_mul k f l).symm
  · intro c x hx; rw [map_smul, map_smul, mul_smul_comm, map_smul, hx]
  · intro x y hx hy; rw [map_add, map_add, mul_add, map_add, hx, hy]

theorem mulOp_const (z : ℂ) :
    mulOp (fun _ : V n => z) = diagOp (fun _ => z) := by
  simp [mulOp_eq, convOp_eq, analyze_const, ← scalarK_diag, unit_apply, sub_eq_zero]

theorem convOp_unit_left (k : Λ n) (a : Arr (Λ n)) (l) :
    convOp (unit k) a l = a (l-k) := by
  rw [convOp_eq, scalarK_apply]
  apply freqSum_eq_of_hasSum
  refine (hasSum_ite_eq' (l-k) _).congr_fun ?_
  intro p
  simp [unit_apply, sub_eq_iff_eq_add, add_comm]
  split
  · subst l; simp
  · rfl

theorem mulOp_osc (k : Λ n) (a : Arr (Λ n)) (l) :
    mulOp (osc k) a l = a (l-k) := by
  rw [mulOp_eq, analyze_osc, convOp_unit_left]

theorem convOp_comm (h : ∀ k, Summable (fun l => a (k-l) * b l)) :
    convOp a b = convOp b a := by
  funext k
  rw [convOp_eq, convOp_eq, scalarK_apply, scalarK_apply, freqSum_eq (h k)]
  symm
  apply freqSum_eq_of_hasSum
  have h' := ((Equiv.subLeft k).hasSum_iff).mpr (h k).hasSum
  simpa [Function.comp_def, mul_comm] using h'

theorem FinSupp.conv_comm (hb : FinSupp b) (a : Arr (Λ n)) :
    convOp b a = convOp a b :=
  (convOp_comm (fun k => ((hb.diagOp (fun l => a (k-l)))).summable)).symm

theorem Fits.conv_comm (ha : Fits 1 a) (hb : Fits 1 b) :
    convOp a b = convOp b a := by
  obtain ⟨_, _, hf, rfl⟩ := ha.exists_analyze
  obtain ⟨_, _, hg, rfl⟩ := hb.exists_analyze
  rw [← mulOp_eq, ← mulOp_eq, mulOp_analyze hf hg, mulOp_analyze hg hf, mul_comm]

theorem FinSupp.conv_analyze (ha : FinSupp a) (f : V n → ℂ) :
    convOp a (analyze f) = analyze (synth a * f) := by
  rw [ha.conv_comm, ← mulOp_eq, ha.mulOp_apply, mul_comm]

/-! ## L∞ coefficients -/

theorem memLp_mul_left (hf : AEStronglyMeasurable f tvol) (h : ∀ᵐ x ∂tvol, ‖f x‖ ≤ c)
    {p : ℝ≥0∞} (hg : MemLp g p tvol) : MemLp (f*g) p tvol := by
  refine hg.of_le_mul (c := c) (hf.mul hg.aestronglyMeasurable) (h.mono fun x hx => ?_)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem ball_analyze_dom (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol)
    (hc : 0 ≤ c) (h : ∀ᵐ x ∂tvol, ‖f x‖ ≤ c * ‖g x‖) (hb : Ball 1 (analyze g) r) :
    Ball 1 (analyze f) (c * r) := by
  apply ball_analyze_mono hf (hg.const_smul (c : ℂ))
  · simpa [norm_smul, abs_of_nonneg hc]
  · simpa [abs_of_nonneg hc] using hb.smul (c : ℂ)

theorem bd_mulOp_ae (hf : AEStronglyMeasurable f tvol) (h : ∀ᵐ x ∂tvol, ‖f x‖ ≤ c) :
    Bd 1 1 (mulOp f) c := by
  obtain ⟨_, hx⟩ := h.exists
  have hc := (norm_nonneg _).trans hx
  refine ⟨hc, ?_⟩
  intro a r ha
  obtain ⟨_, _, hg, rfl⟩ := ha.fits.exists_analyze
  rw [mulOp_analyze (.of_bound hf c h) hg]
  refine ball_analyze_dom (memLp_mul_left hf h hg) hg hc ?_ ha
  filter_upwards [h]
  simp +contextual [mul_le_mul_of_nonneg_right]

theorem bd_mulOp (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ c) :
    Bd 1 1 (mulOp f) c :=
  bd_mulOp_ae hf.aestronglyMeasurable (.of_forall h)

theorem bd_convOp_of_synth (ha : Summable a) (h : ∀ x, ‖synth a x‖ ≤ c) :
    Bd 1 1 (convOp a) c := by
  simpa [mulOp_eq, analyze_synth ha] using bd_mulOp (continuous_synth ha) h

theorem maps_mulOp_mem (hf : MemLp f ∞ tvol) : Maps 1 1 (mulOp f) := by
  refine ⟨(eLpNorm f ∞ tvol).toReal, bd_mulOp_ae hf.aestronglyMeasurable ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := tvol)]
  intro x hx
  rw [← ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_lt_top.ne, ofReal_norm,
    eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact hx

theorem maps_mulOp (hf : Continuous f) : Maps 1 1 (mulOp f) :=
  maps_mulOp_mem (memLp_tvol hf _)

theorem mulOp_mulOp_mem (hf : MemLp f 2 tvol) (hg : MemLp g ∞ tvol)
    (ha : Fits 1 a) :
    mulOp f (mulOp g a) = mulOp (f*g) a := by
  obtain ⟨h, _, hh, rfl⟩ := ha.exists_analyze
  rw [mulOp_analyze (hg.mono_exponent le_top) hh,
    mulOp_analyze hf (hg.mul hh), mulOp_analyze (hf.mul hg) hh, mul_assoc]

theorem mulOp_mulOp (hf : Continuous f) (hg : Continuous g) (ha : Fits 1 a) :
    mulOp f (mulOp g a) = mulOp (f*g) a :=
  mulOp_mulOp_mem (memLp_tvol hf _) (memLp_tvol hg _) ha

/-! ## Composition and adjoints -/

variable {w z : Wt (Λ n)}

theorem mat_mulOp_comp (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) (k l) :
    mat (mulOp f ∘ₗ mulOp g) k l = mat (mulOp (f*g)) k l := by
  rw [mat, LinearMap.comp_apply, (FinSupp.unit _).mulOp_apply, mat, (FinSupp.unit _).mulOp_apply,
    synth_unit, mul_comm g]
  have h : MemLp (osc l * g) 2 tvol := memLp_osc_mul hg _
  rw [mulOp_analyze hf h, mul_comm (osc l), mul_assoc]

theorem Maps.mulOp_comp (h : Maps w z (mulOp f ∘ₗ mulOp g))
    (hf : MemLp f 2 tvol) (hg : MemLp g 2 tvol) (ha : Fits w a) :
    mulOp f (mulOp g a) = mulOp (f*g) a :=
  h.eq_of_mat (produces_mulOp _).byRows (mat_mulOp_comp hf hg) ha

theorem mat_adj_mulOp (f : V n → ℂ) (k l) :
    mat (adj (mulOp f)) k l = mat (mulOp (star f)) k l := by
  simp only [mat_adj, mat_mulOp, ← flipConj_analyze, flipConj_apply, neg_sub]

theorem Maps.adj_mulOp (h : Maps w z (mulOp f)) (ha : Fits z⁻¹ a) :
    Micro.adj (mulOp f) a = mulOp (star f) a :=
  h.adj.eq_of_mat (produces_mulOp _).byRows (mat_adj_mulOp f) ha

theorem Bd.mulOp_star (h : Bd w z (mulOp f) c) :
    Bd z⁻¹ w⁻¹ (mulOp (star f)) c :=
  h.adj.congr fun _ => h.maps.adj_mulOp

theorem Maps.pair_mulOp (h : Maps w z (mulOp f))
    (ha : Fits z⁻¹ a) (hb : Fits w b) :
    pair a (mulOp f b) = pair (mulOp (star f) a) b := by
  rw [← h.adj_mulOp ha, h.pair_adj_left hb ha]

theorem diffOp_mulOp (hp : TPer f) (hc : ContDiff ℝ 1 f) (i) (a) :
    diffOp i (mulOp f a) = mulOp (pd i f) a + mulOp f (diffOp i a) := by
  simp only [mulOp_eq, diffOp_conv, analyze_pd hp hc]

/-! ## First order estimates -/

private theorem succ_bound (n : ℕ) (r : ℝ) :
    r ^ 2 + ∑ _ : Fin n, r ^ 2 ≤ ((n+1 : ℝ) * r)^2 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← one_add_mul, add_comm 1, mul_pow]
  gcongr
  exact le_self_pow₀ (by simp) (by decide)

theorem Ball.lift_diff (ha : Ball w a r) (hd : ∀ i, Ball w (diffOp i a) r) :
    Ball (w * sob 1) a ((n+1 : ℝ) * r) :=
  ha.of_diffOp hd (mul_nonneg (by positivity) ha.nonneg) (succ_bound _ _)

theorem Ball.drop_diff (ha : Ball (w * sob 1) a r) : Ball w a r :=
  ha.wmono fun i => le_mul_of_one_le_right (w.pos i).le (by rw [sob_one]; apply one_le_brk)

theorem Ball.take_diff (ha : Ball (w * sob 1) a r) (i) : Ball w (diffOp i a) r := by
  simpa using (bd_diffOp w i).ap ha

theorem Ball.conv_one (ha : Ball (sob 1) a r) (hb : Ball (sob 1) b s)
    {A B : ℝ} (hA : Bd 1 1 (convOp a) A) (hB : Bd 1 1 (convOp b) B) :
    Ball (sob 1) (convOp a b) ((n+1 : ℝ) * (B*r + A*s)) := by
  rw [← one_mul (sob 1)] at ha hb ⊢
  apply Ball.lift_diff
  · exact (hA.ap hb.drop_diff).mono
      (le_add_of_nonneg_left (mul_nonneg hB.nonneg ha.nonneg))
  · intro i
    rw [diffOp_conv, (ha.take_diff i).fits.conv_comm hb.drop_diff.fits]
    exact (hB.ap (ha.take_diff i)).add (hA.ap (hb.take_diff i))

variable {T : Op (Λ n) (Λ n)} {v : Wt (Λ n)}

theorem Bd.ap_diff {d : ℝ} (hT : Bd w z T c) (hd : 0 ≤ d)
    (hc : ∀ i, Bd v z (diffOp i ∘ₗ T - T ∘ₗ diffOp i) d)
    (ha : Ball (w * sob 1) a r) (ha' : Ball v a s) :
    Ball (z * sob 1) (T a) ((n+1 : ℝ) * (d*s + c*r)) := by
  apply Ball.lift_diff
  · exact (hT.ap ha.drop_diff).mono (le_add_of_nonneg_left (mul_nonneg hd ha'.nonneg))
  · intro i
    simpa using ((hc i).ap ha').add (hT.ap (ha.take_diff i))

theorem Bd.lift_diff {d : ℝ} (hT : Bd w z T c) (hd : 0 ≤ d)
    (hc : ∀ i, Bd w z (diffOp i ∘ₗ T - T ∘ₗ diffOp i) d) :
    Bd (w * sob 1) (z * sob 1) T ((n+1 : ℝ) * (d+c)) := by
  refine ⟨mul_nonneg (by positivity) (add_nonneg hd hT.nonneg), ?_⟩
  intro _ _ ha
  rw [mul_assoc, add_mul d]
  exact hT.ap_diff hd hc ha ha.drop_diff

theorem bd_convOp_lift (m : ℕ)
    (h : ∀ l : List (Fin n), l.length ≤ m → Bd w z (convOp (diffsOp l a)) c) :
    Bd (w * sob m) (z * sob m) (convOp a) ((2*(n+1 : ℝ))^m * c) := by
  induction m generalizing a with
  | zero => simpa using h [] le_rfl
  | succ m ih =>
    have h₀ := ih (a := a) fun l hl => h l (Nat.le_succ_of_le hl)
    have h₁ (i) : Bd (w * sob m) (z * sob m) (convOp (diffOp i a)) ((2*(n+1 : ℝ))^m * c) := by
      apply ih
      intro l hl
      have he : diffsOp l (diffOp i a) = diffsOp (i::l) a := by
        rw [diffsOp_cons]; funext k
        simp only [LinearMap.comp_apply, diffsOp_apply, diffOp_apply]
        rw [mul_left_comm]
      rw [he]
      exact h _ (Nat.succ_le_succ hl)
    rw [Nat.cast_succ, sob_add, ← mul_assoc w, ← mul_assoc z]
    have H := h₀.lift_diff h₀.nonneg fun i => by rw [diffOp_comm_convOp]; exact h₁ i
    convert H using 1
    ring

theorem bd_mulOp_sob_nat (m : ℕ) (hp : TPer f) (hd : ContDiff ℝ m f)
    (h : ∀ l : List (Fin n), l.length ≤ m → ∀ x, ‖pds l f x‖ ≤ c) :
    Bd (sob m) (sob m) (mulOp f) ((2*(n+1 : ℝ))^m * c) := by
  rw [← one_mul (sob m), mulOp_eq]
  apply bd_convOp_lift
  intro l hl
  have hd' := hd.of_le (show (l.length : WithTop ℕ∞) ≤ m by exact_mod_cast hl)
  rw [← analyze_pds hp l hd', ← mulOp_eq]
  exact bd_mulOp (hd'.pds (m := 0) l (by simp)).continuous (h l hl)

theorem Bd.mulOp_star_sob (h : Bd (sob r) (sob s) (mulOp f) c) :
    Bd (sob r) (sob s) (mulOp (star f)) c := by
  refine ⟨h.nonneg, fun ha => ?_⟩
  simpa [flipConj_mulOp] using (h.ap ha.flip).flip

theorem Bd.mulOp_dual (h : Bd (sob r) (sob s) (mulOp f) c) :
    Bd (sob (-s)) (sob (-r)) (mulOp f) c := by
  simpa [sob_neg] using h.mulOp_star_sob.mulOp_star

/-! ## Vector fields -/

variable {I J K : Type} [Fintype I] [Fintype J]
  {F G : V n → I → ℂ} {x : FSeq n I}

theorem fits_vanalyze (hF : MemLp F 2 tvol) : Fits 1 (vanalyze F) :=
  (fits_fiber_iff (w := 1)).mpr fun i => fits_analyze (hF.eval i)

theorem Fits.exists_vanalyze (hx : Fits 1 x) :
    ∃ F, TPer F ∧ MemLp F 2 tvol ∧ vanalyze F = x := by
  choose f hp hm he using fun i =>
    ((fits_fiber_iff (w := 1)).mp hx i).exists_analyze
  exact ⟨fun y i => f i y, fun y k => funext fun i => hp i y k, memLp_pi_iff.mpr hm,
    funext fun p => congrFun (he p.2) p.1⟩

theorem pair_vanalyze (hF : MemLp F 2 tvol) (hG : MemLp G 2 tvol) :
    pair (vanalyze F) (vanalyze G) = ∫ x, star (F x) ⬝ᵥ G x ∂tvol := by
  rw [Fits.pair_sum_pr (w := 1) _ (fits_vanalyze hG)]
  · simp only [pr_vanalyze, pair_analyze (hF.eval _) (hG.eval _)]
    exact (integral_finsetSum _ fun i _ => (hF.eval i).star.integrable_mul (hG.eval i)).symm
  · simpa using fits_vanalyze hF

theorem wnorm_vanalyze_sq (hF : MemLp F 2 tvol) :
    wnorm 1 (vanalyze F) ^ 2 = ∫ x, ∑ i, ‖F x i‖ ^ 2 ∂tvol := by
  rw [integral_finsetSum _ (fun i _ => (hF.eval i).norm.integrable_sq)]
  refine (Fits.energy_pr (w := 1) (fits_vanalyze hF)).unique ?_
  simp only [pr_vanalyze, wnorm_analyze_sq (hF.eval _)]
  exact hasSum_fintype _

theorem ball_vanalyze_iff (hF : MemLp F 2 tvol) :
    Ball 1 (vanalyze F) r ↔ 0 ≤ r ∧ ∫ x, ∑ i, ‖F x i‖ ^ 2 ∂tvol ≤ r ^ 2 := by
  rw [← wnorm_vanalyze_sq hF]
  exact ball_iff_energy (fits_vanalyze hF).energy

theorem ball_vanalyze_le (hF : MemLp F 2 tvol) {H : V n → J → ℂ} (hH : MemLp H 2 tvol)
    (hc : 0 ≤ c)
    (h : ∀ᵐ x ∂tvol, ∑ i, ‖F x i‖ ^ 2 ≤ c ^ 2 * ∑ j, ‖H x j‖ ^ 2)
    (hb : Ball 1 (vanalyze H) r) : Ball 1 (vanalyze F) (c * r) := by
  rw [ball_vanalyze_iff hF, mul_pow]
  refine ⟨mul_nonneg hc hb.nonneg, le_trans ?_ (mul_le_mul_of_nonneg_left
    ((ball_vanalyze_iff hH).mp hb).2 (sq_nonneg c))⟩
  rw [← integral_const_mul]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => (hF.eval i).norm.integrable_sq)
    ((integrable_finsetSum _ fun j _ => (hH.eval j).norm.integrable_sq).const_mul _) h

theorem vanalyze_inj (hF : MemLp F 2 tvol) (hG : MemLp G 2 tvol) :
    vanalyze F = vanalyze G ↔ F =ᵐ[tvol] G := by
  constructor
  · intro h
    have h' (i) : (F · i) =ᵐ[tvol] (G · i) :=
      (analyze_inj (hF.eval i) (hG.eval i)).mp (congrArg (pr i) h)
    exact (ae_all_iff.mpr h').mono fun _ hh => funext hh
  · intro h
    funext p
    exact congrFun ((analyze_inj (hF.eval p.2) (hG.eval p.2)).mpr
      (h.mono fun _ hh => congrFun hh p.2)) p.1

theorem eq_of_vanalyze (pF : TPer F) (cF : Continuous F)
    (pG : TPer G) (cG : Continuous G) (h : vanalyze F = vanalyze G) : F = G :=
  pF.eq_of_ae pG cF cG ((vanalyze_inj (memLp_tvol cF _) (memLp_tvol cG _)).mp h)

omit [Fintype I] in
theorem vanalyze_vsynth' (hx : Summable x) : vanalyze (vsynth x) = x :=
  vanalyze_vsynth fun i => hx.comp_injective (i := fun k => (k, i)) (by simp [Function.Injective])

theorem vsynth_vanalyze_ae (hF : MemLp F 2 tvol) (hs : Summable (vanalyze F)) :
    vsynth (vanalyze F) =ᵐ[tvol] F :=
  (vanalyze_inj (memLp_tvol (continuous_vsynth hs) _) hF).mp (vanalyze_vsynth' hs)

theorem vsynth_vanalyze (pF : TPer F) (cF : Continuous F) (hs : Summable (vanalyze F)) :
    vsynth (vanalyze F) = F :=
  eq_of_vanalyze (tper_vsynth _) (continuous_vsynth hs) pF cF (vanalyze_vsynth' hs)

/-! ## Matrix coefficients -/

variable {M : V n → Matrix J I ℂ} {N : V n → Matrix K J ℂ}

/-- Entrywise `MemLp`, agnostic to choice of matrix norm. -/
def MatLp (M : V n → Matrix J I ℂ) (p : ℝ≥0∞) : Prop :=
  ∀ j i, MemLp (fun x => M x j i) p tvol

omit [Fintype I] [Fintype J] in
theorem matLp (h : Continuous M) (p) : MatLp M p :=
  fun j i => memLp_tvol (h.matrix_elem j i) _

omit [Fintype I] [Fintype J] in
theorem MatLp.mono {p q} (h : MatLp M p) (hle : q ≤ p) :
    MatLp M q := fun j i => (h j i).mono_exponent hle

omit [Fintype I] in
theorem MatLp.mul {p q t} [ENNReal.HolderTriple p q t]
    (hN : MatLp N p) (hM : MatLp M q) :
    MatLp (fun x => N x * M x) t := fun k i =>
  memLp_finsetSum _ (fun j _ => (hN k j).mul (hM j i))

theorem MatLp.mulVec {p q t} [ENNReal.HolderTriple p q t]
    (hM : MatLp M p) (hF : MemLp F q tvol) :
    MemLp (fun x => (M x).mulVec (F x)) t tvol :=
  memLp_pi_iff.mpr fun j => memLp_finsetSum _ (fun i _ => (hM j i).mul (hF.eval i))

omit [Fintype J] in
private theorem vmulOp_of_scalar
    (h : ∀ j i, mulOp (fun y => M y j i) (pr i x) = analyze (fun y => M y j i * F y i)) :
    vmulOp M x = vanalyze (fun y => (M y).mulVec (F y)) := by
  refine pr_ext fun j => ?_
  rw [pr_eq_sum_entry]
  simp only [entry_vmulOp, h, ← map_sum, pr_vanalyze]
  exact congrArg _ (funext fun y => Finset.sum_apply ..)

omit [Fintype J] in
theorem vmulOp_vanalyze (hM : MatLp M 2) (hF : MemLp F 2 tvol) :
    vmulOp M (vanalyze F) = vanalyze (fun x => (M x).mulVec (F x)) :=
  vmulOp_of_scalar fun j i => mulOp_analyze (hM j i) (hF.eval i)

omit [Fintype J] in
theorem FinSupp.vmulOp_apply (hx : FinSupp x) (M : V n → Matrix J I ℂ) :
    vmulOp M x = vanalyze (fun y => (M y).mulVec (vsynth x y)) :=
  vmulOp_of_scalar fun j i => (hx.pr i).mulOp_apply (fun y => M y j i)

omit [Fintype I] [Fintype J] in
theorem manalyze_const (A : Matrix J I ℂ) (k : Λ n) :
    manalyze (fun _ => A) k = unit 0 k • A :=
  Matrix.ext fun j i => analyze_const (A j i) k

omit [Fintype J] in
theorem vmulOp_const (A : Matrix J I ℂ) :
    vmulOp (fun _ : V n => A) = mmulOp (fun _ => A) := by
  apply entry_ext
  simp [entry_vmulOp, entry_mmulOp, mulOp_const]

omit [Fintype J] in
theorem vmulOp_eq_vanalyze (hM : MatLp M 2) (hx : Summable x) :
    vmulOp M x = vanalyze (fun y => (M y).mulVec (vsynth x y)) := by
  rw [← vmulOp_vanalyze hM (memLp_tvol (continuous_vsynth hx) _), vanalyze_vsynth' hx]

theorem bd_vmulOp_of_sq (hM : MatLp M ∞) (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂tvol, ∀ v, ∑ j, ‖(M y).mulVec v j‖ ^ 2 ≤ c ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    Bd 1 1 (vmulOp M) c := by
  refine ⟨hc, fun hx => ?_⟩
  obtain ⟨_, _, hF, rfl⟩ := hx.fits.exists_vanalyze
  rw [vmulOp_vanalyze (hM.mono le_top) hF]
  exact ball_vanalyze_le (hM.mulVec hF) hF hc (h.mono fun _ hy => hy _) hx

theorem bd_vmulOp_ae (hM : MatLp M ∞)
    (h : ∀ j i, ∀ᵐ y ∂tvol, ‖M y j i‖ ≤ c) :
    Bd 1 1 (vmulOp M) (Fintype.card J * Fintype.card I * c) := by
  refine Bd.of_entry' (w := 1) (z := 1) fun j i => ?_
  rw [entry_vmulOp]
  exact bd_mulOp_ae (hM j i).aestronglyMeasurable (h j i)

theorem bd_vmulOp (hM : Continuous M) (h : ∀ y j i, ‖M y j i‖ ≤ c) :
    Bd 1 1 (vmulOp M) (Fintype.card J * Fintype.card I * c) :=
  bd_vmulOp_ae (matLp hM _) fun j i => .of_forall fun y => h y j i

theorem maps_vmulOp_mem (hM : MatLp M ∞) : Maps 1 1 (vmulOp M) :=
  (maps_iff_entry (w := 1) (z := 1)).mpr fun j i => by
    rw [entry_vmulOp]; exact maps_mulOp_mem (hM j i)

theorem maps_vmulOp (hM : Continuous M) : Maps 1 1 (vmulOp M) :=
  maps_vmulOp_mem (matLp hM _)

theorem mat_vmulOp_comp (hN : MatLp N 2) (hM : MatLp M 2) (p q) :
    mat (vmulOp N ∘ₗ vmulOp M) p q = mat (vmulOp (fun y => N y * M y)) p q := by
  rw [mat, LinearMap.comp_apply, (FinSupp.unit _).vmulOp_apply,
    vmulOp_vanalyze hN (hM.mulVec (memLp_tvol
      (continuous_vsynth (FinSupp.unit q).summable) ∞)),
    mat, (FinSupp.unit _).vmulOp_apply]
  simp only [Matrix.mulVec_mulVec]

variable {uI : Wt (Λ n × I)} {uJ : Wt (Λ n × J)} {uK : Wt (Λ n × K)}

theorem Maps.vmulOp_comp (h : Maps uI uK (vmulOp N ∘ₗ vmulOp M))
    (hN : MatLp N 2) (hM : MatLp M 2) (hx : Fits uI x) :
    vmulOp N (vmulOp M x) = vmulOp (fun y => N y * M y) x :=
  h.eq_of_mat (produces_vmulOp _).byRows (mat_vmulOp_comp hN hM) hx

theorem vmulOp_vmulOp_mem (hN : MatLp N 2) (hM : MatLp M ∞) (hx : Fits 1 x) :
    vmulOp N (vmulOp M x) = vmulOp (fun y => N y * M y) x := by
  obtain ⟨F, _, hF, rfl⟩ := hx.exists_vanalyze
  rw [vmulOp_vanalyze (hM.mono le_top) hF,
    vmulOp_vanalyze hN (hM.mulVec hF), vmulOp_vanalyze (hN.mul hM) hF]
  simp only [Matrix.mulVec_mulVec]

theorem vmulOp_vmulOp (hN : Continuous N) (hM : Continuous M) (hx : Fits 1 x) :
    vmulOp N (vmulOp M x) = vmulOp (fun y => N y * M y) x :=
  vmulOp_vmulOp_mem (matLp hN _) (matLp hM _) hx

theorem mat_adj_vmulOp (M : V n → Matrix J I ℂ) (p q) :
    mat (adj (vmulOp M)) p q =
      mat (vmulOp (fun y => (M y).conjTranspose)) p q := by
  rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩
  rw [mat_adj, mat_vmulOp, mat_vmulOp, manalyze_conjTranspose, neg_sub]
  rfl

theorem Maps.adj_vmulOp (h : Maps uI uJ (vmulOp M))
    {y} (hy : Fits uJ⁻¹ y) :
    Micro.adj (vmulOp M) y = vmulOp (fun z => (M z).conjTranspose) y :=
  h.adj.eq_of_mat (produces_vmulOp _).byRows (mat_adj_vmulOp M) hy

theorem Bd.vmulOp_conjTranspose (h : Bd uI uJ (vmulOp M) c) :
    Bd uJ⁻¹ uI⁻¹ (vmulOp (fun z => (M z).conjTranspose)) c :=
  h.adj.congr fun _ => h.maps.adj_vmulOp

theorem Maps.pair_vmulOp (h : Maps uI uJ (vmulOp M))
    {y} (hy : Fits uJ⁻¹ y) (hx : Fits uI x) :
    pair y (vmulOp M x) =
      pair (vmulOp (fun z => (M z).conjTranspose) y) x := by
  rw [← h.adj_vmulOp hy, h.pair_adj_left hx hy]

/-! ## Differentiating matrix coefficients -/

open scoped Matrix.Norms.Elementwise
sb_fix_matrix

theorem manalyze_pd (hp : TPer M) (hd : ContDiff ℝ 1 M) (i) (k) :
    manalyze (pd i M) k = (Complex.I * freq k i) • manalyze M k := by
  ext j a
  let L : Matrix J I ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ j a)
  change analyze (fun x => L (pd i M x)) k = _
  have eq : (fun x => L (pd i M x)) = pd i (fun x => L (M x)) :=
    funext fun _ => (pd_clm_comp L (hd.differentiable one_ne_zero _)).symm
  rw [eq, analyze_pd (hp.map _) (L.contDiff.comp hd)]
  rfl

theorem vdiffOp_comm_vmulOp (hp : TPer M) (hd : ContDiff ℝ 1 M) (i) :
    vdiffOp i ∘ₗ vmulOp M - vmulOp M ∘ₗ vdiffOp i = vmulOp (pd i M) := by
  simp only [vmulOp_eq, vdiffOp_comm_matK, manalyze_pd hp hd]

theorem vdiffOp_vmulOp (hp : TPer M) (hd : ContDiff ℝ 1 M) (i) (x) :
    vdiffOp i (vmulOp M x) = vmulOp (pd i M) x + vmulOp M (vdiffOp i x) :=
  sub_eq_iff_eq_add.mp (DFunLike.congr_fun (vdiffOp_comm_vmulOp hp hd i) x)

section
omit [Fintype I] [Fintype J]

theorem Ball.lift_vdiff (hx : Ball uI x r) (hd : ∀ i, Ball uI (vdiffOp i x) r) :
    Ball (uI * vsob 1) x ((n+1 : ℝ) * r) :=
  hx.of_vdiffOp hd (mul_nonneg (by positivity) hx.nonneg) (succ_bound _ _)

theorem Ball.drop_vdiff (hx : Ball (uI * vsob 1) x r) : Ball uI x r :=
  hx.wmono fun i => le_mul_of_one_le_right (uI.pos i).le (by rw [vsob_apply, sob_one]; apply one_le_brk)

theorem Ball.take_vdiff (hx : Ball (uI * vsob 1) x r) (i) : Ball uI (vdiffOp i x) r := by
  simpa using (bd_vdiffOp uI i).ap hx

variable {A : FOp n I J}

theorem Bd.ap_vdiff {vI : Wt (Λ n × I)} {d : ℝ} (hA : Bd uI uJ A c) (hd : 0 ≤ d)
    (hc : ∀ i, Bd vI uJ (vdiffOp i ∘ₗ A - A ∘ₗ vdiffOp i) d)
    (hx : Ball (uI * vsob 1) x r) (hx' : Ball vI x s) :
    Ball (uJ * vsob 1) (A x) ((n+1 : ℝ) * (d*s + c*r)) := by
  apply Ball.lift_vdiff
  · exact (hA.ap hx.drop_vdiff).mono (le_add_of_nonneg_left (mul_nonneg hd hx'.nonneg))
  · intro i
    simpa using ((hc i).ap hx').add (hA.ap (hx.take_vdiff i))

theorem Bd.lift_vdiff {d : ℝ} (hA : Bd uI uJ A c) (hd : 0 ≤ d)
    (hc : ∀ i, Bd uI uJ (vdiffOp i ∘ₗ A - A ∘ₗ vdiffOp i) d) :
    Bd (uI * vsob 1) (uJ * vsob 1) A ((n+1 : ℝ) * (d+c)) := by
  refine ⟨mul_nonneg (by positivity) (add_nonneg hd hA.nonneg), ?_⟩
  intro _ _ hx
  rw [mul_assoc, add_mul d]
  exact hA.ap_vdiff hd hc hx hx.drop_vdiff

theorem bd_lift_vdiff_nat (m : ℕ) (A : List (Fin n) → FOp n I J)
    (hc : ∀ l : List (Fin n), l.length < m → ∀ i,
      vdiffOp i ∘ₗ A l - A l ∘ₗ vdiffOp i = A (i::l))
    (hA : ∀ l : List (Fin n), l.length ≤ m → Bd uI uJ (A l) c) :
    Bd (uI * vsob m) (uJ * vsob m) (A []) ((2*(n+1 : ℝ))^m * c) := by
  suffices ∀ r (l : List (Fin n)), l.length + r ≤ m →
      Bd (uI * vsob r) (uJ * vsob r) (A l) ((2*(n+1 : ℝ))^r * c) by
    exact this m [] (by simp)
  intro r
  induction r with
  | zero => intro l hl; simpa using hA l hl
  | succ r ih =>
    intro l hl
    have h := ih l (by omega)
    rw [Nat.cast_succ, vsob_add, vsob_add, ← mul_assoc uI, ← mul_assoc uJ]
    convert h.lift_vdiff h.nonneg (fun i => ?_) using 1
    · ring
    · rw [hc l (by omega)]
      exact ih (i::l) (by rw [List.length_cons]; omega)

end

theorem bd_vmulOp_vsob_nat (m : ℕ) (hp : TPer M) (hd : ContDiff ℝ m M)
    (h : ∀ l : List (Fin n), l.length ≤ m → ∀ y j i, ‖pds l M y j i‖ ≤ c) :
    Bd (vsob m) (vsob m) (vmulOp M)
      ((2*(n+1 : ℝ))^m * (Fintype.card J * Fintype.card I * c)) := by
  rw [← one_mul (vsob (I := I) _), ← one_mul (vsob (I := J) _)]
  refine bd_lift_vdiff_nat m (fun l => vmulOp (pds l M)) (fun l hl i => ?_) (fun l hl => ?_)
  · apply vdiffOp_comm_vmulOp (hp.pds _) (hd.pds _ _)
    rw [add_comm]; exact_mod_cast hl
  · apply bd_vmulOp (hd.pds (m := 0) _ _).continuous (h l hl)
    rw [zero_add]; exact_mod_cast hl

/-! ## Transporting estimates from physical to frequency side -/

section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {L : Type}

/-- Transport `T` along synthesis. We extend the operator from
finite inputs (rather than taking the arbitrary action of synthesis
on nonsummable inputs). -/
def freqTransfer (S : Arr L →ₗ[ℂ] E) (T : E →ₗ[ℂ] Arr K) : Op L K :=
  liftK (mat (T ∘ₗ S))

theorem freqTransfer_finite (S : Arr L →ₗ[ℂ] E) (T : E →ₗ[ℂ] Arr K)
    {a : Arr L} (ha : FinSupp a) :
    freqTransfer S T a = T (S a) :=
  ha.apply_eq (mat_liftK (mat (T ∘ₗ S)))

theorem freqTransfer_spec
    (A : E →ₗ[ℂ] Arr L) (S : Arr L →ₗ[ℂ] E) (P : E → Prop)
    (hp : ∀ a, FinSupp a → P (S a)) (hsub : ∀ f g, P f → P g → P (f-g))
    (hid : ∀ a, FinSupp a → A (S a) = a)
    {w : Wt L} {z : Wt K} {T : E →ₗ[ℂ] Arr K}
    (h : ∀ f, P f → ∀ r, Ball w (A f) r → Ball z (T f) (c*r)) :
    Bd w z (freqTransfer S T) c ∧
      ∀ f, P f → Fits w (A f) → freqTransfer S T (A f) = T f := by
  have ht : TestBd w z (T ∘ₗ S) c := by
    intro a ha ba
    simpa using h _ (hp _ ha) 1 (by rwa [hid a ha])
  have hb : Bd w z (freqTransfer S T) c := ht.liftK
  refine ⟨hb, fun f pf hf =>
    tendsto_nhds_unique (hf.tendsto_proj.map hb.maps).tendsto (WTendsto.tendsto (w := z) ?_)⟩
  intro ε hε
  have hc := hb.nonneg
  let δ := ε / (c+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hle : c*δ ≤ ε := calc
    _ ≤ (c+1)*δ := by gcongr; simp
    _ = _ := mul_div_cancel₀ _ (by positivity)
  filter_upwards [hf.tendsto_proj δ hδ] with u hu
  have hfin := FinSupp.proj_finset u (A f)
  rw [freqTransfer_finite _ _ hfin, ← map_sub]
  exact (h _ (hsub _ _ (hp _ hfin) pf) δ (by rwa [map_sub, hid _ hfin])).mono hle

end

theorem freqTransfer_cont {z : Wt K} {T : (V n → ℂ) →ₗ[ℂ] Arr K}
    (h : ∀ f, TPer f → Continuous f → ∀ r, Ball 1 (analyze f) r → Ball z (T f) (c*r)) :
    Bd 1 z (freqTransfer synth T) c ∧
      ∀ f, TPer f → Continuous f → freqTransfer synth T (analyze f) = T f := by
  obtain ⟨hb, he⟩ := freqTransfer_spec analyze synth (fun f => TPer f ∧ Continuous f)
    (fun _ ha => ⟨tper_synth _, continuous_synth ha.summable⟩)
    (fun _ _ h₁ h₂ => ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩)
    (fun _ ha => analyze_synth ha.summable) (fun f hf => h f hf.1 hf.2)
  exact ⟨hb, fun f hp hf => he f ⟨hp, hf⟩ (fits_analyze (memLp_tvol hf _))⟩

theorem freqTransfer_vcont {z : Wt K} {T : (V n → I → ℂ) →ₗ[ℂ] Arr K}
    (h : ∀ f, TPer f → Continuous f → ∀ r, Ball 1 (vanalyze f) r → Ball z (T f) (c*r)) :
    Bd 1 z (freqTransfer vsynth T) c ∧
      ∀ f, TPer f → Continuous f → freqTransfer vsynth T (vanalyze f) = T f := by
  obtain ⟨hb, he⟩ := freqTransfer_spec vanalyze vsynth (fun f => TPer f ∧ Continuous f)
    (fun _ ha => ⟨tper_vsynth _, continuous_vsynth ha.summable⟩)
    (fun _ _ h₁ h₂ => ⟨h₁.1.sub h₂.1, h₁.2.sub h₂.2⟩)
    (fun _ ha => vanalyze_vsynth' ha.summable) (fun f hf => h f hf.1 hf.2)
  exact ⟨hb, fun f hp hf => he f ⟨hp, hf⟩ (fits_vanalyze (memLp_tvol hf _))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
