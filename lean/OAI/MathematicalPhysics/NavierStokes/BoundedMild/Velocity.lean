module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.LocalTheory
import OAI.Analysis.Analytic.BanachSpace.Holo.Analytic

/-!
# Smoothing and the velocity

At positive time the mild solution has a continuous representative
(by the integral equation). It is smooth, jointly in space, time and
data: we realize translations and changes of time as analytic parameters
in a shifted mild equation in L∞. A continuous linear "evaluation"
on L∞ gives pointwise statements. We also get quantitative estimates
on short strips, via Cauchy's inequalities.

For the qualitative analyticity step we work more generally in Lᵖ
(`Mixed.affine`; also used for the L⁴ flow).
-/

open OAI.Analysis

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.AnalyticTranslation

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set Topology

namespace BoundedMild

open Shift hiding free
open scoped FastNormed FastVector FastLp ContDiff ENNReal Real

/-! ## Affine shifts in one Lᵖ space -/

namespace Mixed

variable {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
local notation "Z" => Leb p C3

def embed : X p →ₗᵢ[ℝ] Z :=
  ⟨((ofRealVec ℂ).compLpL p volume).toLinearMap, fun u => by
    change ‖(ofRealVec ℂ).compLpL p volume u‖ = ‖u‖
    rw [Lp.norm_def, Lp.norm_def]
    refine congrArg _ (eLpNorm_congr_norm_ae
      (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [(ofRealVec ℂ).coeFn_compLpL u] with x h
    rw [h, norm_ofRealVec]⟩

theorem embed_ae (u : X p) : embed u =ᵐ[volume] fun x => ofRealVec ℂ (u x) :=
  (ofRealVec ℂ).coeFn_compLpL u

abbrev LpSolves (r : ℝ≥0∞) [Fact (1 ≤ r)] (ν : ℝ) (f : X p) (T : ℝ) (u : ℝ → X p) :=
  Volterra.Solves 0 T (Mixed.kernel ν r p) (Mixed.flux p r) (Mixed.free ν p p f) u

variable {ν T : ℝ} {f : X p} {u : ℝ → X p}
  (hν : 0 < ν) (ho : p⁻¹ + p⁻¹ = r⁻¹) (hr : r ≤ p) (hp : -1 < power r p)
include hν ho hr hp

theorem formula_embed (hu : LpSolves r ν f T u) :
    Shift.LpFormula r ν 1 T (embed f) (fun t => embed (u t)) (fun t => embed (u t)) := by
  obtain ⟨_, hk⟩ := Mixed.kernelOn hν hr hp
  have h := hu.formula (hk T) (Volterra.quadraticOn _ _ (outerLp p p r ℝ))
  refine (h.map embed.toContinuousLinearMap).congr ?_ ?_
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | ht
    · rw [Mixed.free_zero, mul_zero, Shift.linear_zero]; rfl
    exact Lp.ext ((embed_ae _).trans (heatLp_ofReal le_rfl (mul_pos hν ht) (embed_ae f)).symm)
  · intro t _ s hs
    rw [Mixed.kernel, Mixed.flux, Shift.term, neg_one_smul, neg_apply, map_neg, neg_inj]
    refine Lp.ext ((embed_ae _).trans (stokesLp_ofReal hr (mul_pos hν (sub_pos.mpr hs.2)) ?_).symm)
    refine (outerLp_ae ho ..).trans ?_
    filter_upwards [outerLp_ae ho (u s) (u s), embed_ae (u s)] with x hx h
    rw [h, hx]
    apply mat_ext
    simp

/-- Joint analyticity in time dilation, small affine translations and data,
at any regular horizon T. We give the analytic map G into bounded Lᵖ paths
and identify it wherever we have real solutions nearby. At parameters
`(s,b,g)`, the value at t should be the translation by `(t/T)b` of the
solution with datum g at time `(s/T)t`. -/
theorem affine (hp' : power r p ≤ 0) (hT : 0 < T) (hu : LpSolves r ν f T u) :
    ∃ G : ℝ × R3 × X p → lp (fun _ : Icc 0 T => Z) ⊤, AnalyticAt ℝ G (T, 0, f) ∧
      ∀ᶠ y in 𝓝 (T, 0, f), ∀ {v}, LpSolves r ν y.2.2 y.1 v → ∀ t : Icc 0 T,
        G y t = translateLp ℂ (Shift.displ T y.2.1 t) (embed (v (y.1 / T * t))) := by
  let x : ℝ × R3 × X p := (T, 0, f)
  let z (y : ℝ × R3 × X p) := (Shift.real (y.1 / T) y.2.1, embed y.2.2)
  have hz : AnalyticAt ℝ z x :=
    (((Complex.ofRealCLM.analyticAt _).comp (analyticAt_fst.mul analyticAt_const)).prod
      (((ofRealVec ℂ).analyticAt _).comp (analyticAt_fst.comp analyticAt_snd))).prod
      ((embed.toContinuousLinearMap.analyticAt _).comp (analyticAt_snd.comp analyticAt_snd))
  have hx : (z x).1 ∈ Shift.domain T := by
    simpa only [z, x, div_self hT.ne'] using Shift.one_real (b := 0) (by simpa using Real.sqrt_pos.mpr hT)
  -- Complex shifted solution map: identifies the translated
  -- solution at z y; evaluations holomorphic and bounded near z y.
  have reg {y} (h : 0 < y.1) (hy : (z y).1 ∈ Shift.domain T)
      {v} (hv : LpSolves r ν y.2.2 y.1 v) :=
    Shift.Equation.regular_path (E := Shift.single p r) hν hp
      (Shift.bounds_heat hν p) (Shift.bounds_stokes hν hr rfl hp') le_rfl hy
      ((formula_embed hν ho hr hp (show LpSolves _ _ _ (y.1 / T * T) _ by
        rw [div_mul_cancel₀ _ hT.ne']; exact hv)).shift ho hr hν (div_pos h hT) y.2.1)

  obtain ⟨B, hb⟩ := (reg hT hx hu).2
  let g (w : Shift.Params × Z) (t : Icc 0 T) := (Shift.single p r).path ν 1 T w.1 w.2 t
  obtain ⟨G, ha, he⟩ := Holo.analytic_paths (g := g) (x := z x)
    ⟨B, hb.mono fun _ hw t => ⟨(hw _ t.2).1, (hw _ t.2).2.differentiableAt (by simp)⟩⟩
  refine ⟨_, ha.restrictScalars.comp hz, ?_⟩
  filter_upwards [(continuous_fst.tendsto x) (lt_mem_nhds hT),
    hz.continuousAt.fst ((Shift.isOpen_domain T).mem_nhds hx),
    hz.continuousAt.eventually he] with y h hy eq v hv t
  exact (eq t).trans ((reg h hy hv).1 t.property)

end Mixed

open Mixed (embed embed_ae)

local notation "X" => Leb ⊤ R3
local notation "Z" => Leb ⊤ C3

/-! ## Continuous representative -/

/-- The integrand in the mild equation (with positive sign). -/
def duhamelIntegrand (ν : ℝ) (p : ℝ → X) (t r : ℝ) : X :=
  stokesLp ⊤ ⊤ (ν * (t - r)) (flux r (p r))

variable {ν : ℝ} {f : X} {s t : ℝ}

theorem duhamelIntegrand_integrable (hν : 0 < ν) (hs : 0 ≤ s) (ht : t ∈ positiveTimes ν f) :
    IntegrableOn (duhamelIntegrand ν (solution ν f) t) (Ioo s t) := by
  have h := BoundedMild.integrable hν (solves hν ht.2).toTraj (right_mem_Icc.mpr ht.1.le)
  change IntervalIntegrable (fun r => - duhamelIntegrand ν (solution ν f) t r) volume 0 t at h
  have h' := ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp h).neg
  simpa using h'.mono_set (Ioo_subset_Ioo_left hs)

theorem evolve (hν : 0 < ν) (hs : 0 ≤ s) (hst : s < t) (ht : t < lifespan ν f) :
    solution ν f t = heatLp ⊤ ⊤ (ν * (t - s)) (solution ν f s) -
      ∫ r in Ioo s t, duhamelIntegrand ν (solution ν f) t r := by
  have hd := (sub_pos.mpr hst).le
  have he : s + (t - s) = t := add_sub_cancel ..
  have ht' : (↑(s + (t - s)) : EReal) < lifespan ν f := he.symm ▸ ht
  obtain ⟨_, hk⟩ := kernelOn hν
  have h := (solves hν ht').evolve (hk _) (nonlinOn _) hs (canRestart hν hs)
    (right_mem_Icc.mpr hd)
  rw [he, intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] at h
  rw [sub_eq_add_neg, ← MeasureTheory.integral_neg]
  exact h

theorem velocity_ae (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) :
    velocity ν f t =ᵐ[volume] solution ν f t := by
  let L := bcfToLp (d := 3) (E := R3) ℝ
  let S : Submodule ℝ X := L.toLinearMap.range
  have mem {u : X} {g : R3 → R3} (h : u =ᵐ[volume] g) (hc : Continuous g) : u ∈ S := by
    refine ⟨contRep u, Lp.ext <| (bcfToLp_ae _ _).trans ?_⟩
    rw [coe_contRep_eq h hc]
    exact h.symm
  have : solution ν f t ∈ S := by
    rw [evolve hν le_rfl ht.1 ht.2, solution_zero hν, sub_zero]
    refine S.sub_mem ?_ <| integral_submodule S L.isometry.isClosedEmbedding.isClosed_range
      (duhamelIntegrand_integrable hν le_rfl ht) ?_
    · have h := mul_pos hν ht.1
      exact mem (heatLp_ae le_rfl h f) (contDiff_heat h le_top (Lp.memLp f)).continuous
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr => ?_
      have h := mul_pos hν (sub_pos.mpr hr.2)
      let u := flux r (solution ν f r)
      exact mem (stokesLp_ae le_rfl h u) (contDiff_stokes h le_top (Lp.memLp u)).continuous
  obtain ⟨g, hg : bcfToLp ℝ _ = _⟩ := this
  rw [velocity, ← hg, contRep_bcfToLp]
  exact (bcfToLp_ae ℝ g).symm

/-! ## Complex shifts -/

theorem holder : (⊤ : ENNReal)⁻¹ + (⊤ : ENNReal)⁻¹ = (⊤ : ENNReal)⁻¹ := by simp

variable {T : ℝ}

private theorem order_lt : -1 < Mixed.power ⊤ ⊤ := by rw [Mixed.power_self]; norm_num

def translated (ν : ℝ) (z : ℝ × R3 × X) : Z :=
  translateLp ℂ z.2.1 (Mixed.embed (solution ν z.2.2 z.1))

theorem joint_translation (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) :
    AnalyticAt ℝ (translated ν) (t, 0, f) := by
  obtain ⟨_, ha, he⟩ := Mixed.affine hν holder le_rfl order_lt
    (by rw [Mixed.power_self]; norm_num) ht.1 (solves hν ht.2)
  let T : Icc 0 t := ⟨t, ht.1.le, le_rfl⟩
  refine (((lp.evalCLM _ _ _ T).analyticAt _).comp ha).congr ?_
  filter_upwards [he, eventually_positiveTimes hν ht continuousAt_fst continuousAt_snd.snd]
    with y eq hy
  simpa [Shift.displ, T, ht.1.ne'] using! eq (solves hν hy.2) T

/-! ## Evaluation -/

/-- Extend evaluation on continuous functions to a contraction on L∞.
Use ultralimits (we're in finite dimension). -/
theorem evaluator {α : Type} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [μ.IsOpenPosMeasure] (𝕜 E : Type) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] (x : α) :
    ∃ L : Lp E ⊤ μ →L[𝕜] E, ‖L‖ ≤ 1 ∧
    ∀ {f : Lp E ⊤ μ} {g : α → E}, Continuous g → f =ᵐ[μ] g → L f = g x := by
  have : (𝓝 x ⊓ ae μ).NeBot := by
    rw [inf_neBot_iff]
    intro s hs t ht
    exact mem_closure_iff_nhds.mp (Measure.dense_of_ae (p := (· ∈ t)) ht x) s hs
  let l := Ultrafilter.of (𝓝 x ⊓ ae μ)
  obtain ⟨hx, hμ⟩ := le_inf_iff.mp (Ultrafilter.of_le (𝓝 x ⊓ ae μ))
  have ht (f : Lp E ⊤ μ) : ∃ y, ‖y‖ ≤ ‖f‖ ∧ Tendsto f l (𝓝 y) := by
    obtain ⟨y, hy, hh⟩ := (isCompact_closedBall (0 : E) ‖f‖).ultrafilter_le_nhds (l.map f)
      (le_principal_iff.mpr (show ∀ᶠ z in (l : Filter α), f z ∈ _ from
        ((ae_norm_le_lpTop f).filter_mono hμ).mono fun _ h => by simpa))
    exact ⟨y, by simpa using hy, hh⟩
  choose W hb ht using ht
  let L : Lp E ⊤ μ →ₗ[𝕜] E :=
    { toFun := W
      map_add' := fun f g => tendsto_nhds_unique (ht _) <|
        ((ht f).add (ht g)).congr' ((Lp.coeFn_add f g).symm.filter_mono hμ)
      map_smul' := fun c f => tendsto_nhds_unique (ht _) <|
        ((ht f).const_smul c).congr' ((Lp.coeFn_smul c f).symm.filter_mono hμ) }
  refine ⟨L.mkContinuous 1 fun f => by rw [one_mul]; exact hb f,
    L.mkContinuous_norm_le zero_le_one _, fun {f g} hg h => ?_⟩
  exact tendsto_nhds_unique (ht f) <|
    (hg.continuousAt.tendsto.mono_left hx).congr' (h.symm.filter_mono hμ)

theorem eval_velocity (hν : 0 < ν) (x : R3) :
    ∃ P : Z →L[ℝ] R3, ‖P‖ ≤ 1 ∧ ∀ {f : X} {t}, t ∈ positiveTimes ν f → ∀ y,
      P (translated ν (t, y, f)) = velocity ν f t (x + y) := by
  obtain ⟨D, hD, e⟩ := evaluator volume ℝ C3 x
  let P := (reVec ℂ).comp D
  have hP : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun u =>
    (norm_reVec_le _).trans (D.le_of_opNorm_le hD u)
  refine ⟨P, hP, fun {f t} ht y => ?_⟩
  have ha : Mixed.embed (solution ν f t) =ᵐ[volume] ofRealVec ℂ ∘ velocity ν f t :=
    (Mixed.embed_ae _).trans ((velocity_ae hν ht).symm.fun_comp _)
  have h := e ((ofRealVec ℂ).continuous.comp ((continuous_velocity _ _ _).comp
    (continuous_id'.add continuous_const)))
      ((translateLp_ae ℂ y (Mixed.embed (solution ν f t))).trans (ha.comp_tendsto (tendsto_add y)))
  exact (congrArg (reVec ℂ) h).trans (reVec_ofRealVec _)

theorem joint_velocity (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    ContDiffAt ℝ ∞ (fun p : ℝ × R3 × X => velocity ν p.2.2 p.1 p.2.1) (t, x, f) := by
  obtain ⟨P, _, e⟩ := eval_velocity hν x
  have h : ContDiffAt ℝ ∞ (translated ν) (t, x - x, f) := by
    rw [sub_self]
    exact (joint_translation hν ht).contDiffAt
  have hc := h.comp (t, x, f) (contDiffAt_fst.prodMk
    ((contDiffAt_snd.fst.sub contDiffAt_const).prodMk contDiffAt_snd.snd))
  refine (P.contDiff.comp_contDiffAt _ hc).congr_of_eventuallyEq ?_
  filter_upwards [eventually_positiveTimes hν ht continuousAt_fst continuousAt_snd.snd]
    with ⟨s, y, g⟩ hs
  simpa using (e hs (y - x)).symm

theorem joint (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (x : R3) :
    ContDiffAt ℝ ∞ (Function.uncurry (velocity ν f)) (t, x) :=
  (joint_velocity hν ht x).comp (t, x)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

theorem smooth_velocity (hν : 0 < ν) (f : X) :
    ContDiffOn ℝ ∞ (Function.uncurry (velocity ν f)) (positiveTimes ν f ×ˢ univ) :=
  fun _ h => (joint hν h.1 _).contDiffWithinAt

theorem cx_velocity (hν : 0 < ν) (f : X) :
    SpatialContDiffOn ∞ (velocity ν f) (positiveTimes ν f ×ˢ univ) :=
  cxOn_of_contDiffAt fun _ hp => joint hν hp.1 _

/-! ## Jets -/

open Metric

private theorem derivative_le (hν : 0 < ν) (ht : t ∈ positiveTimes ν f)
    {g : C3 → Z} {R M : ℝ} (hR : 0 < R)
    (he : Extension R (Mixed.embed (solution ν f t)) g) (hb : ∀ z, ‖z‖ < R → ‖g z‖ ≤ M)
    (x : R3) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (velocity ν f t) x‖ ≤ (2 * (i + 1 : ℝ) / R) ^ i * M := by
  obtain ⟨P, hP, e⟩ := eval_velocity hν x
  have heq : (fun y => velocity ν f t (x + y)) =ᶠ[𝓝 0] P ∘ g ∘ ⇑(ofRealVec ℂ) := by
    filter_upwards [ball_mem_nhds _ hR] with y hy
    rw [← e ht, Function.comp_apply, Function.comp_apply,
      he.trace y (mem_ball_zero_iff.mp hy)]
    rfl
  rw [← add_zero x, ← iteratedFDeriv_comp_add_left,
    (heq.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  apply Holo.real_cauchy norm_ofRealVec_le_one hP hR
  · rw [map_zero]
    exact fun z hz => (he.holo (mem_ball_zero_iff.mp hz)).differentiableWithinAt
  · rw [map_zero]
    exact fun _ hz => hb _ (mem_ball_zero_iff.mp hz)

theorem short_jetNorm (hν : 0 < ν) (hT : 0 < T) (B : ℝ) (k : ℕ) :
    ∃ τ ∈ Ioo 0 T, ∃ C : ℝ, ∀ {f}, ‖f‖ ≤ B → τ < lifespan ν f →
      JetBoundOn k 1 1 (velocity ν f τ) univ C := by
  have hp : -1 < (-1 / 2 : ℝ) := by norm_num
  obtain ⟨δ, hδ, C, hC, h⟩ := single_short hν le_rfl (Mixed.power_self ⊤) (by norm_num) hp 1
  obtain ⟨τ, hτ, hb⟩ := Equation.exists_time hp B hδ hT
  let d (i : ℕ) := jetWeight 1 1 i * ((2 * (i + 1 : ℝ) / √τ) ^ i * (C * B))
  let A := ∑ i ∈ Finset.range (k + 1), d i
  refine ⟨τ, hτ, A, ?_⟩
  intro f hf ht x _
  have pos := hτ.1
  have he : ‖Mixed.embed f‖ ≤ B := (Mixed.embed.norm_map f).le.trans hf
  have hs := lt_of_le_of_lt (mul_le_mul_of_nonneg_left he
    (Real.rpow_nonneg pos.le ((-1 / 2 : ℝ) + 1))) hb
  have hg := single_extension holder le_rfl hν pos (h τ pos) hs
    (Mixed.formula_embed hν holder le_rfl order_lt (solves hν ht))
  apply jetAt_of_terms
  · exact ((joint hν ⟨pos, ht⟩ x).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  · intro i _
    refine mul_le_mul_of_nonneg_left (derivative_le hν ⟨pos, ht⟩ (by positivity) hg ?_ x i)
      (jetWeight_nonneg ..)
    exact fun z hz => (h τ pos (one_mem hz) hs).bound.trans
      (mul_le_mul_of_nonneg_left he hC.le)

theorem restart_jetNorm (hν : 0 < ν) (hT : 0 < T) (B : ℝ) (k : ℕ) :
    ∃ τ ∈ Ioo 0 T, ∃ C : ℝ, ∀ {f} {t : ℝ}, τ ≤ t → t < lifespan ν f →
      ‖solution ν f (t - τ)‖ ≤ B → JetBoundOn k 1 1 (velocity ν f t) univ C := by
  obtain ⟨τ, hτ, C, h⟩ := short_jetNorm hν hT B k
  refine ⟨τ, hτ, C, fun {f t} ht hl hb => ?_⟩
  obtain ⟨he, r⟩ := restart_pair hν (sub_nonneg.mpr ht)
    ((EReal.coe_le_coe (sub_le_self t hτ.1.le)).trans_lt hl) τ
  rw [sub_add_cancel] at he r
  rw [velocity, r hτ.1.le hl]
  exact h hb (he.mp hl)

theorem bc_velocity (hν : 0 < ν) (f : X) (k : ℕ) {a b : ℝ} (h : Icc a b ⊆ positiveTimes ν f) :
    ∃ C : ℝ, ∀ t ∈ Icc a b, JetBoundOn k 1 1 (velocity ν f t) univ C := by
  rcases le_or_gt a b with hab|hab
  swap
  · exact ⟨0, fun _ ht => (hab.not_ge (ht.1.trans ht.2)).elim⟩
  obtain ⟨B, hB⟩ := (solves hν (h ⟨hab, le_rfl⟩).2).bdd
  obtain ⟨τ, hτ, C, hC⟩ := restart_jetNorm hν (h ⟨le_rfl, hab⟩).1 B k
  refine ⟨C, fun t ht => ?_⟩
  have hp := hτ.2.le.trans ht.1
  exact hC hp (h ht).2 (hB ⟨sub_nonneg.mpr hp, (sub_le_self t hτ.1.le).trans ht.2⟩)

theorem slice (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) :
    ContDiff ℝ ∞ (velocity ν f t) :=
  contDiff_iff_contDiffAt.mpr fun x => (cx_velocity hν f).smooth ⟨ht, mem_univ x⟩

theorem bc_slice (hν : 0 < ν) (ht : t ∈ positiveTimes ν f) (k : ℕ) :
    BoundedContDiff k (velocity ν f t) := by
  obtain ⟨C, hC⟩ := bc_velocity hν f k (a := t) (b := t) (by simpa)
  exact ⟨C, hC t (by simp)⟩

/-! ## Weak-* trace

Heat on L∞ is dual to heat on L¹; the Duhamel remainder
is even continuous in norm at zero. -/

open scoped RealInnerProductSpace

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {d : ℕ}

theorem heat_test (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : V d → E} (hu : MemLp u p volume) (x : V d) (w : E) :
    ⟪w, heat t u x⟫ = ∫ y, ⟪w, gaussianKernel t (x - y) • u y⟫ := by
  have h := integrable_heat (z := t) ht hp hu [] x
  have e := iteratedPartialDeriv_heat (z := t) ht hp hu [] x
  rw [iteratedPartialDeriv_nil] at h
  simp only [iteratedPartialDeriv_nil] at e
  change innerSL ℝ w _ = _
  rw [e, ← (innerSL ℝ w).integral_comp_comm h, ← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  rfl

theorem dual_heat (ht : 0 < t) (f : Lp E ⊤ (volume : Measure (V d)))
    {g : V d → E} (hg : MemLp g 1 volume) :
    ∫ x, ⟪f x, heat t g x⟫ = ∫ y, ⟪heat t f y, g y⟫ := by
  simp_rw [heat_test ht le_rfl hg]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [real_inner_comm (g y), heat_test ht le_top (Lp.memLp f)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_smul_right,
      real_inner_comm, gaussianKernel_real, gaussianKernel_real,
      norm_sub_rev]
  · have h := integrable_gaussianKernel (d := d) (z := t) ht
    have hf := Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (V d))) (ν := (volume : Measure (V d)))
    exact ContinuousLinearMap.integrable_of_bilin_of_bdd_left (innerSL ℝ) ‖f‖
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving hf)
      (hf.ae (ae_norm_le_lpTop f))
      ((memLp_one_iff_integrable.mp hg).convolution_integrand
        (ContinuousLinearMap.lsmul ℝ ℝ).flip h)

/-- Weak-* convergence from a norm error to the heat evolution. -/
theorem trace_pair {α : Type} {l : Filter α} {τ : α → ℝ}
    (hτ : Tendsto τ l (𝓝 0)) (hp : ∀ᶠ t in l, 0 < τ t)
    {f : Lp E ⊤ (volume : Measure (V d))}
    {u : α → Lp E ⊤ (volume : Measure (V d))}
    (hu : Tendsto (fun t => u t - heatLp ⊤ ⊤ (τ t) f) l (𝓝 0))
    (g : Lp E 1 (volume : Measure (V d))) :
    Tendsto (fun t => ∫ x, ⟪u t x, g x⟫) l (𝓝 (∫ x, ⟪f x, g x⟫)) := by
  let P := ContinuousLinearMap.lpPairing (volume : Measure (V d)) ⊤ 1 (innerSL ℝ (E := E))
  have pair u v : P u v = ∫ x, ⟪u x, v x⟫ := ContinuousLinearMap.lpPairing_eq_integral _ _ _
  have dual {z : ℝ} (hz : 0 < z) : P f (heatLp 1 1 z g) = P (heatLp ⊤ ⊤ z f) g := by
    rw [pair, pair]
    refine Eq.trans (integral_congr_ae ?_)
      ((dual_heat hz f (Lp.memLp g)).trans (integral_congr_ae ?_))
    · filter_upwards [heatLp_ae le_rfl (z := z) hz g] with x hx
      rw [hx]
    · filter_upwards [heatLp_ae le_rfl (z := z) hz f] with x hx
      rw [hx]
  have hc : Tendsto (fun z => heatLp 1 1 z g) (𝓝[heatSector 1] (0 : ℝ)) (𝓝 g) := by
    simpa only [heatLp_zero, ContinuousLinearMap.id_apply] using
      (continuousOn_heatLp_apply ENNReal.one_ne_top 1 g (x := (0 : ℝ))
        (KernelOperators.sector_ofReal le_rfl)).tendsto
  have hc' : Tendsto (fun t => heatLp 1 1 (τ t) g) l (𝓝 g) :=
    hc.comp (tendsto_nhdsWithin_iff.mpr ⟨hτ, hp.mono fun _ ht => KernelOperators.sector_ofReal ht.le⟩)
  have hd := (((P.flip g).continuous.tendsto 0).comp hu).add
    (((P f).continuous.tendsto g).comp hc')
  rw [map_zero, zero_add, pair] at hd
  refine hd.congr' (hp.mono fun t ht => ?_)
  simp only [Function.comp_apply, dual ht, map_sub, ContinuousLinearMap.flip_apply,
    sub_add_cancel, pair]

end

/-- Interpretation lemma: the mild solution attains its initial datum weak-*. -/
theorem tendsto_solution_pair (hν : 0 < ν) (f : X) (g : Leb 1 R3) :
    Tendsto (fun t => ∫ x, ⟪solution ν f t x, g x⟫)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, ⟪f x, g x⟫)) := by
  have hτ : Tendsto (ν * ·) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul ν
  exact trace_pair hτ (eventually_mem_nhdsWithin.mono fun _ ht => mul_pos hν ht)
    (tendsto_solution_sub_free hν f) g

end BoundedMild

end

end OAI.MathematicalPhysics.NavierStokes
