module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Axes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import Mathlib.MeasureTheory.Integral.Prod -- internal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap -- internal
import Mathlib.Analysis.InnerProductSpace.LinearMap -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Detection and localization in powers

Wavefront tests characterize non-negligible fields and determine frequency
support. Product and pairing rules. Change of resolution and renewal.

Method: insert Fourier inversion of a localized factor. If the resulting
integral isn't negligible, neither is some integrand. There are quantitative
variants by comparison with a reference density of finite mass.
We also average over translates of cutoffs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Accelerate FastAdditive

variable {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]

variable {K : Scale} {N M : ℋ (ι → ℝ)} {x ξ : ℋ E}

variable [MeasureSpace E]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {u : ℋ (E → V)} {b p : ℝ}

namespace Axes

-- begin internal

omit [MeasureSpace E] in
private theorem wave_smul {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → V}
    (hf : Integrable f μ) {ν z : α → E} (hν : AEStronglyMeasurable ν μ)
    (hz : AEStronglyMeasurable z μ) :
    Integrable (fun a => wave (ν a) (z a) • f a) μ := by
  have hm := (contDiff_wave (E := E) 0).continuous.comp_aestronglyMeasurable (hν.prodMk hz)
  exact hf.bdd_smul 1 hm (Filter.Eventually.of_forall fun _ => (norm_wave ..).le)

-- end internal

/-- Fourier transform of a bilinear product, with one factor given by a synthesis
formula. Applies both to Fourier inversion and to periodic Fourier series. -/
theorem ft_product_of_synthesis [BorelSpace E] [SFinite (volume : Measure E)]
    [CompleteSpace V] [CompleteSpace W]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (B : V →L[ℂ] W →L[ℂ] Z)
    {α : Type} [MeasurableSpace α] {μ : Measure α} [SFinite μ] {ν : α → E}
    {u : E → V} {U : α → V} {w : E → W} {c : ℝ}
    (hν : AEStronglyMeasurable ν μ) (hi : Integrable U μ) (hj : Integrable w)
    (hu : ∀ z, u z = c • ∫ a, wave (ν a) z • U a ∂μ) (ξ : E) :
    ft (fun z => B (u z) (w z)) ξ =
      c • ∫ a, B (U a) (ft w (ξ - ν a)) ∂μ := /-impl-/ by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  let F (a : α) (z : E) := wave (-(ξ-ν a)) z • B (U a) (w z)
  have hf : Integrable (Function.uncurry F) (μ.prod volume) :=
    wave_smul (hi.op_fst_snd B.continuous₂ ⟨‖B‖, B.le_opNorm₂⟩ hj)
      (aestronglyMeasurable_const.sub hν.comp_fst).neg
      continuous_id.aestronglyMeasurable.comp_snd
  have ha (a : α) : (∫ z, F a z) = B (U a) (ft w (ξ - ν a)) := by
    simp only [F, ← map_smul (B (U a))]
    exact (B (U a)).integral_comp_comm (integrable_wave hj _)
  have hz (z : E) : c • (∫ a, F a z ∂μ) = wave (-ξ) z • B (u z) (w z) := by
    let L := B.flip (wave (-ξ) z • w z)
    have he (a : α) : F a z = L (wave (ν a) z • U a) := by
      simp only [F, L, ContinuousLinearMap.flip_apply, map_smul, smul_apply, smul_smul,
        ← add_wave, neg_sub, ← sub_eq_add_neg]
    simp_rw [he]
    rw [L.integral_comp_comm (wave_smul hi hν aestronglyMeasurable_const),
        ← L.map_smul_of_tower, ← hu]
    exact map_smul (B _) _ _
  simp_rw [← ha]
  rw [integral_integral_swap hf, ← integral_smul]
  simp_rw [hz]
  rfl

end Axes

namespace Scale
open scoped Dominance Price

variable [BorelSpace E] [IsAxesVolume E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

open scoped Real

-- Uniform ambient assumptions on the API.

set_option linter.unusedSectionVars false

attribute [local instance low] Axes.finiteDimensional IsAxesVolume.haar -- internal

/-! ## Global Fourier integrals -/

theorem res_unit (K : Scale) (ι : Type) [Fintype ι] :
    K.Res (fun _ : ι => 1) := /-impl-/ by
  simpa only [Real.rpow_zero] using K.res_pow (fun _ : ι => 0)

theorem SuppMod.cover (hs : K.SuppMod u) (r : K.Res N) :
    ∃ (x : ℋ E) (M : ℋ (ι → ℝ)), K.Res M ∧ (∀ i, K.g.Dom (M i) (N i)) ∧
      ∀ y : ℋ E, Ev (y ∈ tsupport u) → K.XNear M x y := /-impl-/ by
  choose m hm using r.extract_mag
  obtain ⟨p, hp⟩ := (Set.finite_range m).bddBelow
  obtain ⟨x, b, hb⟩ := hs.ball
  refine ⟨x, _, K.res_pow (fun _ => min p (-b)), fun i => ?_, fun y hy => ?_⟩
  · dominance only [hm i, hp (Set.mem_range_self i)]
  · have hy : K.Bd b (x - y) := by
      refine .of_le ?_
      evt [hb, hy] with hb hy
      rw [← dist_eq_norm, dist_comm, ← Metric.mem_closedBall]
      exact hb hy
    exact (xNear_mag (fun _ => K.pow_mag _)).mpr (hy.mono (by price only))

-- begin internal

private theorem blanket (r : K.Res N) (x : ℋ E) (u : ℋ (E → V))
    (h : ∀ y : ℋ E, Ev (u y ≠ 0) → K.XNear N y x) :
    ∃ ψ : ℋ (E → ℂ), K.Aperture N x ψ ∧ Ev (∀ y, ψ y • u y = u y) := by
  obtain ⟨ψ, hψ, he⟩ := exists_aperture r (Function.support u) (fun y hy => (h y hy).symm)
  refine ⟨ψ, hψ, he.mono fun he y => ?_⟩
  by_cases hy : u y = 0
  · rw [hy, smul_zero]
  · simp only [(he y hy).self_of_nhds, Pi.one_apply, one_smul]

private theorem ft_cover (hs : K.SuppMod u) (r : K.Res N) (ξ : ℋ E) :
    ∃ (x : ℋ E) (M : ℋ (ι → ℝ)), K.Res M ∧ (∀ i, K.g.Dom (M i) (N i)) ∧
      ∃ χ : ℋ (E → ℂ), K.Aperture M x χ ∧ Ev (Axes.ft u ξ = Axes.test χ u ξ) := by
  obtain ⟨x, M, m, hd, hm⟩ := hs.cover r
  obtain ⟨χ, ha, he⟩ := blanket m x u (fun y hy => (hm y (hy.mono fun h => subset_closure h)).symm)
  exact ⟨x, M, m, hd, χ, ha, he.mono fun he => by simp only [Axes.test, he]⟩

-- end internal

theorem FieldOK.modt_ft (hu : K.FieldOK u) (hs : K.SuppMod u) (ξ : ℋ E) :
    K.Modt (Axes.ft u ξ) := /-impl-/ by
  obtain ⟨x, M, m, _, χ, ha, he⟩ := ft_cover hs (K.res_unit _) ξ
  obtain ⟨b, hb⟩ := (hu.tame (x := x)).bound m
  dominance only [hb ξ χ ha, he]

theorem FieldOK.ft_modt (hu : K.FieldOK u) (hs : K.SuppMod u)
    (ξ : ℋ E) (n : ℕ) :
    K.Modt ((1 + ‖ξ‖)^n * ‖Axes.ft u ξ‖) := /-impl-/ by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero, one_mul]
    exact (hu.modt_ft hs ξ).norm
  | succ n ih =>
    let z : ℋ ℝ := (1 + ‖ξ‖)^n * ‖Axes.ft u ξ‖
    have hz : K.Modt z := ih hu hs
    have hx : K.Modt (z • ξ) := by
      refine modt_from_axes fun i => ?_
      have hi := ih (hu.diffOne i) (hs.diffOne i)
      have he : Ev (Axes.ft (pd i u) ξ = (Complex.I * Axes.coord i ξ) • Axes.ft u ξ) := by
        evt [hu.smooth 1, hs.compact] with hd hc
        exact Axes.ft_pd (by simpa using hd) hc i ξ
      simp only [map_smul, smul_eq_mul]
      unfold z
      dominance only [hi, he]
    unfold z at hz hx
    simp only [pow_succ]
    dominance only [hz, hx]

theorem FieldOK.inversion (hu : K.FieldOK u) (hs : K.SuppMod u) :
    Ev (Continuous (Axes.ft u) ∧ Integrable (Axes.ft u) ∧
      ∀ x, u x = ((2*π)^Fintype.card ι)⁻¹ • ∫ ξ, Axes.wave ξ x • Axes.ft u ξ) := /-impl-/ by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  evt [hu.smooth (Fintype.card ι + 1), hs.compact] with hd hc
  exact Axes.inversion hd hc

theorem integral_zoom {N : ι → ℝ} (hn : ∀ i, 0 < N i) (x : E)
    {f : (ι → ℝ) → ℝ} (hf : Integrable f) :
    Integrable (fun y => f (Axes.zoom N x y)) ∧
      ∫ y, f (Axes.zoom N x y) = Axes.vol N * ∫ z, f z := /-impl-/ by
  have hm := zoom_mp hn x
  have hi : Integrable f (ENNReal.ofReal (Axes.vol N) • volume) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨(hm.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  rw [← integral_map hm.measurable.aemeasurable,
      hm.map_eq, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos_of_pos hn).le, smul_eq_mul]
  rw [hm.map_eq]
  exact hi.aestronglyMeasurable

-- begin internal
/- Selection principle: if an integral is large at exponent `b`, pick an integrand
whose norm dominates `K^b` times a fee density of our choice (nonnegative with mass
bounded up to subpowers). We can add fees and thus get several kinds of lower bounds
simultaneously. E.g., use `fee_near` to guarantee that **if** the selected point
lies near a given center, its value enjoys a lower bound at the inverse volume scale.
For frequency extraction, also charge a slowly decaying fee: if the integrand has
sufficient decay, the selected frequency must be moderate. -/

private structure Fee (K : Scale) (w : ℋ (E → ℝ)) : Prop where
  ok : Ev (Integrable w ∧ ∀ y, 0 ≤ w y)
  mass : K.Bd 0 (∫ y, w y)

private theorem Fee.add {w w' : ℋ (E → ℝ)} (h : Fee K w) (h' : Fee K w') :
    Fee K (fun y => w y + w' y) := by
  constructor
  · evt [h.ok, h'.ok] with h h'
    exact ⟨h.1.add h'.1, fun y => add_nonneg (h.2 y) (h'.2 y)⟩
  · refine (h.mass.add h'.mass).congr ?_
    evt [h.ok, h'.ok] with h h'
    exact (integral_add h.1 h'.1).symm

private theorem fee_zero : Fee K (fun _ : E => 0) := by
  constructor
  · evt []
    exact ⟨integrable_zero _ _ _, fun _ => le_rfl⟩
  · simpa only [integral_zero] using (K.const_bd (0 : ℝ))

private theorem fee_near (r : K.Res N) (hv : K.Mag p (Axes.vol N)) (x : ℋ E) :
    ∃ w : ℋ (E → ℝ), Fee K w ∧ ∀ y : ℋ E, K.XNear N x y → K.Lo (-p) (w y) := by
  classical
  let f (z : ι → ℝ) := ((1 + ‖z‖) ^ (Fintype.card ι + 1))⁻¹
  have hf : Integrable f := Axes.integrable_weight _
  refine ⟨fun y => (Axes.vol N)⁻¹ * f (Axes.zoom N x y), ⟨?_, ?_⟩, ?_⟩
  · evt [r.all_pos_ev] with hn
    refine ⟨(integral_zoom hn x hf).1.const_mul _, fun y => ?_⟩
    have := vol_pos_of_pos hn
    unfold f
    positivity
  · refine (K.const_bd (∫ z, f z)).congr ?_
    evt [r.all_pos_ev] with hn
    rw [integral_const_mul, (integral_zoom hn x hf).2,
      inv_mul_cancel_left₀ (vol_pos_of_pos hn).ne']
  · intro y hy
    unfold f
    dominance only [hv, (xNear_iff r).mp hy]

private theorem extract_near (r : K.Res N) (hv : K.Mag p (Axes.vol N)) (x : ℋ E)
    {w : ℋ (E → ℝ)} (hw : Fee K w) (h : K.Lo b (∫ y, u y)) :
    ∃ y : ℋ E, Ev (u y ≠ 0) ∧ K.g.Dom (K.val ^ b * w y) ‖u y‖ ∧
      (K.XNear N x y → K.Lo (b - p) (u y)) := by
  obtain ⟨v, hv, hl⟩ := fee_near r hv x
  obtain ⟨y, hy, hd⟩ := h.extract_density _ (hw.add hv).ok (hw.add hv).mass
  have h1 : Ev (0 ≤ w y) := hw.ok.mono fun h => h.2 _
  have h2 : Ev (0 ≤ v y) := hv.ok.mono fun h => h.2 _
  exact ⟨y, hy, by dominance only [h1, h2, hd],
    fun hyn => by dominance only [h1, h2, hd, hl y hyn]⟩

-- A priori decay to exclude non-moderate frequencies in extraction.

private def Rapid (K : Scale) (u : ℋ (E → V)) : Prop :=
  ∀ (η : ℋ E) (n : ℕ), K.Modt ((1 + ‖η‖)^n * ‖u η‖)

private theorem extract_freq (h : K.Lo b (∫ η, u η)) (hu : Rapid K u)
    (r : K.Res N) (hv : K.Mag p (Axes.vol N)) (ξ : ℋ E)
    {w : ℋ (E → ℝ)} (hw : Fee K w) :
    ∃ η : ℋ E, ¬ K.Negl (u η) ∧ K.g.Dom (K.val ^ b * w η) ‖u η‖ ∧
      (K.FNear N ξ η → K.Lo (b + p) (u η)) := by
  let n := Fintype.card ι + 1
  let f (z : E) := ((1 + ‖z‖)^n)⁻¹
  have hf : Fee K f :=
    ⟨Ev.all ⟨Axes.integrable_weight _, fun z => by unfold f; positivity⟩, K.const_bd _⟩
  have hv : K.Mag (-p) (Axes.vol (fun i => (N i)⁻¹)) := by
    simpa only [Axes.vol, abs_inv, Finset.prod_inv_distrib] using hv.inv
  obtain ⟨η, _, hd, hn⟩ := extract_near r.inv_res hv ξ (hw.add hf) h
  have h1 : Ev (0 ≤ w η) := hw.ok.mono fun h => h.2 _
  unfold f at hd
  have hm := hu η (n+1)
  simp only [pow_succ] at hm
  have h2 : K.Modt η := by dominance only [h1, hd, hm]
  refine ⟨η, by dominance only [h1, h2, hd], by dominance only [h1, hd], ?_⟩
  simpa only [XNear, inv_inv, sub_neg_eq_add] using hn

-- end internal

/-- May restrict the inversion to any set containing all significant frequencies. -/
theorem FieldOK.inversion_cut (hu : K.FieldOK u) (hs : K.SuppMod u)
    (S : ℋ (Set E)) (hm : Ev (MeasurableSet S))
    (hS : ∀ ξ : ℋ E, ¬ K.Negl (Axes.ft u ξ) → Ev (ξ ∈ S)) (x : ℋ E) :
    K.Negl (u x - ((2*π)^Fintype.card ι)⁻¹ • ∫ ξ in S, Axes.wave ξ x • Axes.ft u ξ) := /-impl-/ by
  let F : ℋ (E → V) := Sᶜ.indicator (fun ξ => Axes.wave ξ x • Axes.ft u ξ)
  have he : Ev (u x - ((2*π)^Fintype.card ι)⁻¹ • (∫ ξ in S, Axes.wave ξ x • Axes.ft u ξ)
      = ((2*π)^Fintype.card ι)⁻¹ • ∫ ξ, F ξ) := by
    evt [hm, hu.inversion hs] with hm h
    have hi : Integrable (fun ξ => Axes.wave ξ x • Axes.ft u ξ) := by
      simpa only [Axes.wave_comm x] using Axes.integrable_wave h.2.1 x
    unfold F
    rw [integral_indicator hm.compl, h.2.2 x, ← smul_sub, setIntegral_compl hm hi]
  have hd (ξ : ℋ E) : Ev (‖F ξ‖ ≤ ‖Axes.ft u ξ‖) := by
    evt []
    unfold F
    by_cases h : ξ ∈ Sᶜ
    · simp [Set.indicator_of_mem h, norm_smul, Axes.norm_wave]
    · simp [Set.indicator_of_notMem h]
  have hf : Rapid K F := fun ξ n => by dominance only [hu.ft_modt hs ξ n, hd ξ]
  suffices hn : K.Negl (∫ ξ, F ξ) by dominance only [he, hn]
  by_contra hn
  obtain ⟨_, hl⟩ := not_negl_iff.mp hn
  obtain ⟨_, hv⟩ := (K.res_unit ι).extract_vol
  obtain ⟨ξ, hn, -⟩ := extract_freq hl hf (K.res_unit ι) hv 0 fee_zero
  have he : Ev (F ξ = 0) := (hS ξ (by dominance only [hn, hd ξ])).mono fun h =>
    Set.indicator_of_notMem (fun hc : ξ ∈ Sᶜ => hc h) _
  dominance only [he, hn]

/-! ## Spatial localization -/

-- begin internal

private theorem window_average {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    {g : E → V} (hg : Integrable g) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) (hi : Integrable f) :
    (∫ c, ∫ y, f (Axes.zoom M y c) • g y) = (Axes.vol M * ∫ z, f z) • ∫ y, g y := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  rw [← integral_integral_swap]
  · simp_rw [integral_smul_const, (integral_zoom hm _ hi).2, integral_smul]
  · have hc : Continuous (fun p : E × E => Axes.zoom M p.1 p.2) := by
      unfold Axes.zoom
      fun_prop
    refine (integrable_prod_iff ((hf.comp hc).aestronglyMeasurable.smul
      hg.aestronglyMeasurable.comp_fst)).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun y => (integral_zoom hm y hi).1.smul_const (g y)
    · change Integrable fun y => ∫ c, ‖f (Axes.zoom M y c) • g y‖
      simp only [norm_smul, integral_mul_const]
      simp_rw [(integral_zoom hm _ hi.norm).2]
      exact hg.norm.const_mul _

-- Spatial refinement: insert a continuous partition using translates of the
-- squared norm of a fixed window. Pick one center giving a significant test.

private theorem localize_fixed (h : K.HitLo N u x ξ b)
    (r : K.Res N) (m : K.Res M) (hu : K.HitTame N u x)
    (hNM : ∀ i, K.g.Dom (N i) (M i))
    (hv : K.Bd p (Axes.vol N / Axes.vol M))
    (f : (ι → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hne : f ≠ 0) :
    ∃ y : ℋ E, K.XNear N x y ∧
      K.HitLo M (fun z => f (Axes.zoom M y z) • u z) y ξ (b - p) := by
  obtain ⟨χ, ha, hl⟩ := h
  let k (s : ι → ℝ) := ‖f (-s)‖^2
  have hk : Continuous k := ((hf.continuous.comp continuous_neg).norm).pow _
  have hi : Integrable k := hk.integrable_of_hasCompactSupport <|
    (hc.comp_homeomorph (Homeomorph.neg _)).comp_left (g := fun z => ‖z‖^2) (by simp)
  obtain ⟨a, ha'⟩ := Function.ne_iff.mp hne
  have hmass : 0 < ∫ s, k s := integral_pos_of_integrable_nonneg_nonzero
    (x := -a) hk hi (fun _ => sq_nonneg _) (by
      simpa only [k, neg_neg] using pow_ne_zero 2 (norm_ne_zero_iff.mpr ha'))
  obtain ⟨pn, hn⟩ := r.extract_vol
  obtain ⟨pm, hm⟩ := m.extract_vol
  let F : ℋ (E → V) := fun y =>
    ∫ z, k (Axes.zoom M z y) • Axes.wave (-ξ) z • χ z • u z
  have he : Ev ((∫ y, F y) = (Axes.vol M * ∫ s, k s) • Axes.test χ u ξ) := by
    evt [m.all_pos_ev, ha.tester_int r hu] with h hi'
    exact window_average h (hi' ξ) hk hi
  have hlo : K.Lo (b + pm) (∫ y, F y) := by
    unfold Axes.test at he
    dominance only [he, hm, hl, hmass]
  obtain ⟨y, hy, _, hlo⟩ := extract_near r hn x fee_zero hlo
  let w : ℋ (E → ℂ) := f ∘ Axes.zoom M y
  have hw : K.Aperture M y w := aperture_zoom m y f hf hc
  have he' : Ev (F y = Axes.test (fun z => star (w z) * χ z) (fun z => w z • u z) ξ) := by
    evt []
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun z => ?_
    have : -Axes.zoom M z y = Axes.zoom M y z := funext fun i => by
      simp only [Axes.zoom, Pi.neg_apply, ← mul_neg, ← map_neg, neg_sub]
    simp only [k, w, Function.comp_apply, this]
    rw [← Complex.coe_smul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [smul_smul, Complex.star_def]
    congr 1
    ring
  -- To obtain the quantitative bound, use overlap to see the center lies
  -- within the spatial resolution.
  have hover : Ev (∃ z, w z ≠ 0 ∧ χ z ≠ 0) := by
    evt [he', hy] with he' hy
    rw [he', Axes.test, Axes.ft] at hy
    obtain ⟨z, hz⟩ := exists_ne_zero_of_integral_ne_zero hy
    exact ⟨z, fun e => hz (by simp [e]), fun e => hz (by simp [e])⟩
  obtain ⟨z, hz⟩ := Ev.exists_iff.mp hover
  obtain ⟨hwz, hχz⟩ := Ev.and_iff.mp hz
  have hxy := (ha.near hχz).symm.trans ((hw.near hwz).mono m r hNM)
  refine ⟨y, hxy, _, hw.conj.mul m (ψ := χ) (fun z _ => (ha.sym z).cost hNM),
    ((hlo hxy).congr he').mono ?_⟩
  dominance only [hn, hm, hv]

-- end internal

/-- To a spatially finer resolution: possible cost is volume ratio. -/
theorem HitLo.finer (h : K.HitLo N u x ξ b) (r : K.Res N) (m : K.Res M)
    (hu : K.HitTame N u x)
    (hNM : ∀ i, K.g.Dom (N i) (M i))
    (hv : K.Bd p (Axes.vol N / Axes.vol M)) :
    ∃ y : ℋ E, K.XNear N x y ∧ K.HitLo M u y ξ (b-p) := /-impl-/ by
  obtain ⟨f, hf, hc, hne⟩ := exists_cube_window ι
  have hne : f ≠ 0 := fun hzero => by simpa [hzero] using hne 0 (by simp)
  obtain ⟨y, hy, hl⟩ := localize_fixed h r m hu hNM hv f hf hc hne
  refine ⟨y, hy, ?_⟩
  simpa only [sub_zero] using HitLo.of_smul (p := 0) (a := f ∘ Axes.zoom M y)
    hl m (fun z _ => by simpa using (aperture_zoom m y f hf hc).sym z)

theorem Hit.finer (h : K.Hit N u x ξ) (r : K.Res N) (m : K.Res M)
    (hu : K.HitTame N u x) (hNM : ∀ i, K.g.Dom (N i) (M i)) :
    ∃ y : ℋ E, K.XNear N x y ∧ K.Hit M u y ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨_, hv⟩ : K.Modt (Axes.vol N / Axes.vol M) := by
    simp only [div_eq_mul_inv]
    exact r.vol.1.mul m.vol.2
  obtain ⟨y, hy, hl⟩ := hl.finer r m hu hNM hv
  exact ⟨y, hy, hl.hit⟩

theorem hit_of_ft (r : K.Res N) (hu : K.FieldOK u) (hs : K.SuppMod u)
    (h : ¬ K.Negl (Axes.ft u ξ)) : ∃ x : ℋ E, K.Hit N u x ξ := /-impl-/ by
  obtain ⟨x, M, m, hd, χ, ha, he⟩ := ft_cover hs r ξ
  obtain ⟨_, hl⟩ := not_negl_iff.mp h
  have hh : K.Hit M u x ξ := ⟨_, χ, ha, hl.congr he⟩
  obtain ⟨y, _, hh⟩ := hh.finer m r hu.tame hd
  exact ⟨y, hh⟩

/-! ## Frequency localization -/

-- begin internal

private theorem product_extract
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {B : V →L[ℂ] W →L[ℂ] Z} {w : ℋ (E → W)}
    (h : K.Lo b (Axes.ft (fun z => B (u z) (w z)) ξ))
    (hu : K.FieldOK u) (hs : K.SuppMod u) (hw : K.FieldOK w) (ht : K.SuppMod w)
    (m : K.Res M) (hv : K.Mag p (Axes.vol M)) (θ : ℋ E)
    {fee : ℋ (E → ℝ)} (hf : Fee K fee) :
    ∃ η : ℋ E, ¬ K.Negl (Axes.ft u η) ∧ ¬ K.Negl (Axes.ft w (ξ - η)) ∧
      K.g.Dom (K.val ^ b * fee η) (‖Axes.ft u η‖ * ‖Axes.ft w (ξ - η)‖) ∧
      (K.FNear M θ η → K.Lo (b+p) (‖Axes.ft u η‖ * ‖Axes.ft w (ξ - η)‖)) := by
  let F : ℋ (E → Z) := fun η => B (Axes.ft u η) (Axes.ft w (ξ - η))
  have he : Ev (Axes.ft (fun z => B (u z) (w z)) ξ =
      ((2*π)^Fintype.card ι)⁻¹ • ∫ η, F η) := by
    evt [hu.inversion hs, hw.integrable_ev ht] with hu hi
    have : CompleteSpace V := FiniteDimensional.complete ℂ V
    have : CompleteSpace W := FiniteDimensional.complete ℂ W
    have : CompleteSpace Z := FiniteDimensional.complete ℂ Z
    exact Axes.ft_product_of_synthesis B continuous_id.aestronglyMeasurable hu.2.1 hi hu.2.2 ξ
  have hlo : K.Lo b (∫ η, F η) := by dominance only [he, h]
  have hd (η : ℋ E) : K.g.Dom ‖F η‖ (‖Axes.ft u η‖ * ‖Axes.ft w (ξ - η)‖) :=
    (Gauge.Dom.bilinear (.of_norm .refl) (.of_norm .refl) (B.bilinearRestrictScalars ℝ)).norm
  have hr : Rapid K F := fun η n => by
    dominance only [hd η, hu.ft_modt hs η n, hw.modt_ft ht (ξ - η)]
  obtain ⟨η, hn, hfee, hl⟩ := extract_freq hlo hr m hv θ hf
  exact ⟨η, by dominance only [hd η, hn, hw.modt_ft ht (ξ - η)],
    by dominance only [hd η, hn, hu.modt_ft hs η],
    hfee.trans (hd η), fun he => by dominance only [hl he, hd η]⟩

-- end internal

theorem Aperture.ft_info {χ : ℋ (E → ℂ)} (ha : K.Aperture N x χ)
    (r : K.Res N) (hv : K.Mag p (Axes.vol N)) (ξ : ℋ E) :
    K.Bd p (Axes.ft χ ξ) ∧ (¬ K.Negl (Axes.ft χ ξ) → K.FNear N ξ 0) := /-impl-/ by
  obtain ⟨ψ, hp, he⟩ := blanket r x χ (fun _ => ha.near)
  have he : Ev (Axes.test ψ χ ξ = Axes.ft χ ξ) := he.mono fun he => by simp only [Axes.test, he]
  have hb : K.HitBd N χ x ξ p :=
    .of_val r fun y _ => by dominance only [hv, (ha.sym y).val]
  refine ⟨(hb ψ hp).congr he, fun hn => ?_⟩
  have hh : K.Hit N χ x ξ :=
    hit_iff.mpr ⟨ψ, hp, by dominance only [he, hn]⟩
  exact hh.freq r r (fun _ => .refl) 0 fun y _ =>
    by simpa only [Real.rpow_zero] using ha.sym y

-- begin internal
-- Apply convolution to a test. The aperture factor's frequency must be
-- near zero. So we always get the quantitative conclusion in `product_extract`.

private theorem ft_paid (h : K.HitLo N u x ξ b) (r : K.Res N)
    (hu : K.FieldOK u) (hs : K.SuppMod u) (hv : K.Mag p (Axes.vol N))
    {fee : ℋ (E → ℝ)} (hf : Fee K fee) :
    ∃ η : ℋ E, K.FNear N ξ η ∧ K.Lo b (Axes.ft u η) ∧
      K.g.Dom (K.val ^ (b-p) * fee η) ‖Axes.ft u η‖ := by
  obtain ⟨χ, ha, hl⟩ := h
  obtain ⟨η, _, hn, hd, hq⟩ := product_extract
    (B := (ContinuousLinearMap.lsmul ℂ ℂ).flip) hl
    hu hs (ha.field r) (ha.suppMod r) r hv ξ hf
  obtain ⟨hb, hnear⟩ := ha.ft_info r hv (ξ - η)
  have hξη : K.FNear N ξ η := fun i => by
    simpa only [sub_zero] using hnear hn i
  exact ⟨η, hξη, by dominance only [hb, hq hξη], by dominance only [hb, hd]⟩

-- end internal

/-- Remove the test cutoff at no loss by a frequency change within tolerance. -/
theorem HitLo.ft (h : K.HitLo N u x ξ b) (r : K.Res N)
    (hu : K.FieldOK u) (hs : K.SuppMod u) :
    ∃ η : ℋ E, K.FNear N ξ η ∧ K.Lo b (Axes.ft u η) := /-impl-/ by
  obtain ⟨_, hv⟩ := r.extract_vol
  obtain ⟨η, hn, hl, _⟩ := ft_paid h r hu hs hv fee_zero
  exact ⟨η, hn, hl⟩

theorem Hit.ft (h : K.Hit N u x ξ) (r : K.Res N)
    (hu : K.FieldOK u) (hs : K.SuppMod u) :
    ∃ η : ℋ E, K.FNear N ξ η ∧ ¬ K.Negl (Axes.ft u η) := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨η, hn, hl⟩ := hl.ft r hu hs
  exact ⟨η, hn, hl.not_negl⟩

/-- Energy lower bound on any measurable set containing the frequency class.
Charge as fee the energy density itself restricted to that set. -/
theorem HitLo.ft_energy (h : K.HitLo N u x ξ b) (r : K.Res N)
    (hu : K.FieldOK u) (hs : K.SuppMod u) (hv : K.Mag p (Axes.vol N))
    (S : ℋ (Set E)) (hm : Ev (MeasurableSet S))
    (hS : ∀ η : ℋ E, K.FNear N ξ η → Ev (η ∈ S)) :
    K.Lo (2*b-p) (∫ η in S, ‖Axes.ft u η‖^2) := /-impl-/ by
  by_contra hn
  obtain ⟨c, hc, hb⟩ := not_lo_iff.mp hn
  let fee : ℋ (E → ℝ) := fun η =>
    K.val ^ (-c) * (S.indicator (fun η => ‖Axes.ft u η‖^2) η)
  have hf : Fee K fee := by
    constructor
    · evt [hu.inversion hs, hm] with hi hm
      have hi := hi.2.1.norm
      have hj : Integrable (fun η => ‖Axes.ft u η‖^2) := by
        simp only [sq]
        refine hi.mul_bdd (c := ∫ z, ‖u z‖) hi.aestronglyMeasurable
          (Filter.Eventually.of_forall fun η => ?_)
        simpa only [Axes.ft, norm_norm, norm_smul, Axes.norm_wave, one_mul] using
          norm_integral_le_integral_norm (μ := volume) (fun z => Axes.wave (-η) z • u z)
      exact ⟨(hj.indicator hm).const_mul _, fun η =>
        mul_nonneg (Real.rpow_pos_of_pos K.pos _).le
          (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)⟩
    · have he : Ev ((∫ η, fee η) = K.val ^ (-c) * ∫ η in S, ‖Axes.ft u η‖^2) := by
        evt [hm] with hm
        rw [← integral_indicator hm, ← integral_const_mul]
      dominance only [he, hb]
  obtain ⟨η, hη, hl, hd⟩ := ft_paid h r hu hs hv hf
  have he : Ev (fee η = K.val ^ (-c) * ‖Axes.ft u η‖^2) := by
    evt [hS η hη] with hη
    simp only [fee, Set.indicator_of_mem hη]
  dominance only [hc, hl, hd, he]

/-! ## Local detection -/

-- begin internal

private theorem val_extract (r : K.Res N) (hu : K.HitTame N u x) (h : K.Lo b (u x))
    (m : K.Res M) (hv : K.Mag p (Axes.vol M)) (θ : ℋ E) :
    ∃ ξ : ℋ E, K.Hit N u x ξ ∧ (K.FNear M θ ξ → K.HitLo N u x ξ (b+p)) := by
  obtain ⟨χ, ha, he⟩ := exists_aperture (x := x) r {x}
    (fun y hy i => Gauge.Dom.zero.congr (hy.mono fun h => by simp [Set.mem_singleton_iff.mp h]))
  let w : ℋ (E → V) := fun y => χ y • u y
  let F : ℋ (E → V) := fun ξ => Axes.wave ξ x • Axes.test χ u ξ
  have hw : K.FieldOK w := ha.field_smul r hu
  have hs : K.SuppMod w := ha.supp_smul r u
  have he : Ev (u x = ((2*π)^Fintype.card ι)⁻¹ • ∫ ξ, F ξ) := by
    evt [he, hw.inversion hs] with he hi
    have : w x = u x := by
      simp only [w, (he x rfl).self_of_nhds, Pi.one_apply, one_smul]
    exact this.symm.trans (hi.2.2 x)
  have hl : K.Lo b (∫ ξ, F ξ) := by dominance only [he, h]
  have hd (ξ : ℋ E) : Ev (‖F ξ‖ = ‖Axes.ft w ξ‖) := by
    evt []
    simp only [F, w, Axes.test, norm_smul, Axes.norm_wave, one_mul]
  have hr : Rapid K F := fun ξ n => by dominance only [hw.ft_modt hs ξ n, hd ξ]
  obtain ⟨ξ, hn, _, hq⟩ := extract_freq hl hr m hv θ fee_zero
  have hn : ¬ K.Negl (Axes.ft w ξ) := by dominance only [hn, hd ξ]
  refine ⟨ξ, hit_iff.mpr ⟨χ, ha, hn⟩, fun hξη => ?_⟩
  have hq : K.Lo (b+p) (Axes.ft w ξ) := by dominance only [hq hξη, hd ξ]
  exact ⟨χ, ha, hq⟩

-- end internal

theorem hit_of_val (r : K.Res N) (hu : K.HitTame N u x)
    (h : ¬ K.Negl (u x)) : ∃ ξ : ℋ E, K.Hit N u x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := not_negl_iff.mp h
  obtain ⟨_, hv⟩ := r.extract_vol
  obtain ⟨ξ, hh, _⟩ := val_extract r hu hl r hv 0
  exact ⟨_, hh⟩

theorem hit_of_pds (r : K.Res N) (hu : K.HitTame N u x)
    (w : List ι) (h : ¬ K.Negl (pds w u x)) :
    ∃ ξ : ℋ E, K.Hit N u x ξ := /-impl-/ by
  obtain ⟨ξ, hh⟩ := hit_of_val r (hu.diffWord w) h
  exact ⟨ξ, hh.of_pds r hu⟩

/-- Quantitative detection given frequency support. -/
theorem hitLo_of_val (r : K.Res N) (hu : K.HitTame N u x)
    (h : K.Lo b (u x)) (m : K.Res M) (hv : K.Mag p (Axes.vol M))
    (θ : ℋ E)
    (hs : ∀ ξ : ℋ E, K.Hit N u x ξ → K.FNear M θ ξ) :
    ∃ ξ : ℋ E, K.HitLo N u x ξ (b+p) := /-impl-/ by
  obtain ⟨ξ, hh, hq⟩ := val_extract r hu h m hv θ
  exact ⟨ξ, hq (hs ξ hh)⟩

/-- Translate of a fixed window instead of the existential window, preserving
both tolerances and the exponent. -/
theorem HitLo.window (h : K.HitLo N u x ξ b) (r : K.Res N)
    (hu : K.HitTame N u x)
    (f : (ι → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hne : f ≠ 0) :
    ∃ y η : ℋ E, K.XNear N x y ∧ K.FNear N ξ η ∧
      K.Lo b (Axes.test (f ∘ Axes.zoom N y) u η) := /-impl-/ by
  obtain ⟨y, hy, hl⟩ := localize_fixed (p := 0) h r r hu (fun _ => .refl)
    (by dominance only) f hf hc hne
  rw [sub_zero] at hl
  have ha := aperture_zoom r y f hf hc
  obtain ⟨η, hn, hq⟩ := hl.ft r (ha.field_smul r (hu.move hy)) (ha.supp_smul r u)
  exact ⟨y, η, hy, hn, hq⟩

/-! ## Resolution -/

theorem HitLo.coarser (h : K.HitLo N u x ξ b) (r : K.Res N) (m : K.Res M)
    (hu : K.HitTame M u x)
    (hMN : ∀ i, K.g.Dom (M i) (N i)) :
    ∃ η : ℋ E, K.FNear N ξ η ∧ K.HitLo M u x η b := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  obtain ⟨ψ, hp, he⟩ := blanket m x χ (fun _ hy => (ha.near hy).mono r m hMN)
  have h : K.HitLo N (fun z => ψ z • u z) x ξ b := by
    refine ⟨χ, ha, hl.congr ?_⟩
    evt [he] with he
    have he' (y : E) : χ y * ψ y = χ y := (mul_comm ..).trans (he y)
    simp only [smul_smul, he']
  obtain ⟨η, hn, hq⟩ := h.ft r (hp.field_smul m hu) (hp.supp_smul m u)
  exact ⟨η, hn, ψ, hp, hq⟩

theorem Hit.coarser (h : K.Hit N u x ξ) (r : K.Res N) (m : K.Res M)
    (hu : K.HitTame M u x)
    (hMN : ∀ i, K.g.Dom (M i) (N i)) :
    ∃ η : ℋ E, K.FNear N ξ η ∧ K.Hit M u x η := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨η, hn, hq⟩ := hl.coarser r m hu hMN
  exact ⟨η, hn, hq.hit⟩

/-- Arbitrary resolution change. Via `N+M`; choose final frequency coordinatewise
to satisfy both tolerances. The cost reflects those directions in which position
tolerance is tightened. -/
theorem HitLo.rezoom (h : K.HitLo N u x ξ b) (r : K.Res N) (m : K.Res M)
    (hu : ∀ y : ℋ E, K.XNear N x y → K.HitTame M u y)
    (hv : K.Bd p (Axes.vol N / Axes.vol (N + M))) :
    ∃ y η : ℋ E, K.XNear N x y ∧ K.FNear N ξ η ∧ K.HitLo M u y η (b-p) := /-impl-/ by
  have hN (i : ι) : K.g.Dom (N i) (N i + M i) := by dominance only [r.pos i, m.pos i]
  have hM (i : ι) : K.g.Dom (M i) (N i + M i) := by dominance only [r.pos i, m.pos i]
  obtain ⟨y, hy, h⟩ := h.finer r (r.add m) (fun y hy => (hu y hy).here) hN hv
  obtain ⟨η, hn, h⟩ := h.coarser (r.add m) m (hu y hy) hM
  classical
  let P (i : ι) := K.g.Dom (M i) (N i)
  let ζ : ℋ E := (Axes.repr E).symm (fun i => if P i then Axes.coord i η else Axes.coord i ξ)
  have he [Cur] (i : ι) : Axes.coord i ζ = if P i then Axes.coord i η else Axes.coord i ξ := by
    rw [← Axes.repr_apply]
    exact congrFun ((Axes.repr E).apply_symm_apply _) i
  refine ⟨y, ζ, hy, fun i => ?_, h.move m (.refl _) (fun i => ?_)⟩
  · by_cases hi : P i
    · simpa only [map_sub, he, ite_eq_left hi] using (hn i).trans (Gauge.Dom.refl.add hi)
    · simp only [map_sub, he, ite_eq_right hi, sub_self]; exact .zero
  · by_cases hi : P i
    · simp only [map_sub, he, ite_eq_left hi, sub_self]; exact .zero
    · have hm := (Gauge.Dom.total _ _).resolve_left hi
      simpa only [map_sub, he, ite_eq_right hi] using (hn.symm i).trans (hm.add .refl)

theorem Hit.rezoom (h : K.Hit N u x ξ) (r : K.Res N) (m : K.Res M)
    (hu : ∀ y : ℋ E, K.XNear N x y → K.HitTame M u y) :
    ∃ y η : ℋ E, K.XNear N x y ∧ K.FNear N ξ η ∧ K.Hit M u y η := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨_, hv⟩ : K.Modt (Axes.vol N / Axes.vol (N + M)) := by
    simp only [div_eq_mul_inv]
    exact r.vol.1.mul (r.add m).vol.2
  obtain ⟨_, _, hy, hn, hl⟩ := hl.rezoom r m hu hv
  exact ⟨_, _, hy, hn, hl.hit⟩

/-- Derivative bounds at a point from values and hits. -/
theorem sym_of_hits (r : K.Res N) (m : K.Res M) (hNM : ∀ i, K.g.Dom (N i) (M i))
    (hu : K.HitTame N u x)
    (hf : ∀ ξ : ℋ E, K.Hit N u x ξ → K.FNear M ξ 0)
    (hb : ∀ y : ℋ E, K.XNear M x y → K.Bd b (u y)) :
    K.g.Sym ⊤ u x M (K.val ^ b) := /-impl-/ by
  have ht : K.HitTame M u x := fun y hy => hu y (hy.mono m r hNM)
  have hf' (w : List ι) (ξ : ℋ E) (h : K.Hit M (pds w u) x ξ) : K.FNear M 0 ξ := by
    obtain ⟨η, hn, hη⟩ := (h.of_pds m ht).coarser m r hu hNM
    exact (hn.trans (hf η hη)).symm
  obtain ⟨p, hp⟩ := m.extract_vol
  have hw (w : List ι) : ∃ q, K.Mag q (w.map M).prod ∧
      ∀ ξ : ℋ E, K.HitBd M (pds w u) x ξ (b+p+q) := by
    induction w with
    | nil =>
      refine ⟨0, by simp only [List.map_nil, List.prod_nil]; dominance only, fun ξ => ?_⟩
      rw [add_zero, add_comm]
      exact .of_val m fun y hy => hp.bd.mul (hb y hy).norm
    | cons i w ih =>
      obtain ⟨c, hc⟩ := m.extract_mag i
      obtain ⟨q, hq, hh⟩ := ih
      refine ⟨c + q, hc.mul hq, fun ξ => ?_⟩
      by_contra hn
      obtain ⟨_, hlt, hl⟩ := not_hitBd_iff.mp hn
      have hd : K.g.Dom (Axes.coord i ξ) (M i) := by
        simpa only [sub_zero] using (hf' _ ξ hl.hit).symm i
      have := (HitLo.of_pd (i := i) hl m (ht.diffWord w) hc.bd
        (by dominance only [hc, hd])).le (hh ξ)
      price only [this, hlt]
  refine ⟨hu.here.uc, fun w _ _ => ?_⟩
  obtain ⟨q, hq, hh⟩ := hw w
  have hb' : K.Bd (b + q) (pds w u x) := by
    by_contra hn
    obtain ⟨_, hlt, hl⟩ := not_bd_iff.mp hn
    obtain ⟨ξ, hl⟩ := hitLo_of_val m (ht.diffWord w) hl m hp 0 (hf' w)
    price only [hl.le (hh ξ), hlt]
  dominance only [hb', hq]

/-! ## Products -/

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {B : V →L[ℂ] W →L[ℂ] Z} {w : ℋ (E → W)}

-- begin internal

private theorem product_hits (h : K.HitLo N (fun z => B (u z) (w z)) x ξ b)
    (r : K.Res N) (hu : K.HitTame N u x) (hw : K.HitTame N w x)
    (m : K.Res M) (hv : K.Mag p (Axes.vol M)) (θ : ℋ E) :
    ∃ (η : ℋ E) (a : ℝ), K.HitLo N u x η a ∧ K.Hit N w x (ξ - η) ∧
      (K.FNear M θ η → K.HitLo N w x (ξ - η) (b+p-a)) := by
  obtain ⟨χ, ha, hl⟩ := h
  obtain ⟨ψ, hp, he⟩ := blanket r x χ (fun _ => ha.near)
  have h : K.Lo b (Axes.ft (fun z => B (ψ z • u z) (χ z • w z)) ξ) := by
    apply hl.congr
    evt [he] with he
    have he' (y : E) : χ y * ψ y = χ y := (mul_comm ..).trans (he y)
    simp only [map_smul, smul_apply, smul_smul, he']
  obtain ⟨η, hn, hn', _, hq⟩ := product_extract h
    (hp.field_smul r hu) (hp.supp_smul r u)
    (ha.field_smul r hw) (ha.supp_smul r w) m hv θ fee_zero
  obtain ⟨a, hmag⟩ := ((hp.field_smul r hu).modt_ft (hp.supp_smul r u) η).mag hn
  exact ⟨η, a, ⟨ψ, hp, hmag.lo⟩, hit_iff.mpr ⟨χ, ha, hn'⟩, fun hη =>
    ⟨χ, ha, by dominance only [hmag, hq hη]⟩⟩

-- end internal

/-- Quantitative product rule with frequency support for one factor. -/
theorem HitLo.of_product (h : K.HitLo N (fun z => B (u z) (w z)) x ξ b)
    (r : K.Res N) (hu : K.HitTame N u x) (hw : K.HitTame N w x)
    (m : K.Res M) (hM : K.Mag p (Axes.vol M))
    (θ : ℋ E)
    (hs : ∀ η : ℋ E, K.Hit N u x η → K.FNear M θ η) :
    ∃ (η : ℋ E) (a : ℝ), K.HitLo N u x η a ∧ K.HitLo N w x (ξ - η) (b + p - a) := /-impl-/ by
  obtain ⟨η, a, hl, _, hq⟩ := product_hits h r hu hw m hM θ
  exact ⟨η, a, hl, hq (hs _ hl.hit)⟩

/-- Product rule: hits for both factors, with frequencies summing exactly. -/
theorem Hit.of_product (h : K.Hit N (fun z => B (u z) (w z)) x ξ)
    (r : K.Res N) (hu : K.HitTame N u x) (hw : K.HitTame N w x) :
    ∃ η : ℋ E, K.Hit N u x η ∧ K.Hit N w x (ξ - η) := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨_, hv⟩ := r.extract_vol
  obtain ⟨_, _, hl, hh, _⟩ := product_hits hl r hu hw r hv 0
  exact ⟨_, hl.hit, hh⟩

end

theorem Hit.of_scalar_product {a : ℋ (E → ℂ)} (h : K.Hit N (fun z => a z • u z) x ξ)
    (r : K.Res N) (ha : K.HitTame N a x) (hu : K.HitTame N u x) :
    ∃ η : ℋ E, K.Hit N a x η ∧ K.Hit N u x (ξ - η) := /-impl-/
  Hit.of_product (B := ContinuousLinearMap.lsmul ℂ ℂ) h r ha hu

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] {u v : ℋ (E → F)}

theorem Hit.of_inner (h : K.Hit N (fun z => inner ℂ (u z) (v z)) x ξ)
    (r : K.Res N) (hu : K.HitTame N u x) (hv : K.HitTame N v x) :
    ∃ η : ℋ E, K.Hit N u x η ∧ K.Hit N v x (ξ + η) := /-impl-/ by
  let B := Module.finBasis ℂ F
  let L := fun i => (B.coord i).toContinuousLinearMap
  let R := fun i => innerSL ℂ (B i)
  obtain ⟨d, hl⟩ := h
  have hl : K.HitLo N (fun z => ∑ i, star (L i (u z)) • R i (v z)) x ξ d := by
    refine hl.change fun z _ => ?_
    evt []
    simpa only [sum_inner, inner_smul_left] using!
      congrArg (fun y => inner ℂ y (v z)) (B.sum_repr (u z)).symm
  have ht i : K.HitTame N (fun z => star (L i (u z))) x :=
    fun y hy => (hu.post (L i) y hy).clm Complex.conjCLE.toContinuousLinearMap
  have ht' i : K.HitTame N (fun z => star (L i (u z)) • R i (v z)) x :=
    fun y hy => (ht i y hy).csmul (hv.post (R i) y hy)
  obtain ⟨i, hi⟩ := hl.extract_finite r ht'
  obtain ⟨η, hh, hv'⟩ := Hit.of_scalar_product hi.hit r (ht i) (hv.post (R i))
  have hh : K.Hit N (L i ∘ u) x (-η) := hit_conj_iff.mp hh
  refine ⟨-η, hh.of_map r hu (K.const_bd _).modt, ?_⟩
  simpa only [sub_eq_add_neg] using hv'.of_map r hv (K.const_bd _).modt

/-- Pairing a compactly supported field. -/
theorem common_hit (r : K.Res N) (hu : K.FieldOK u) (hv : K.FieldOK v)
    (hs : K.SuppMod u)
    (h : ¬ K.Negl (∫ x, inner ℂ (u x) (v x))) :
    ∃ x ξ : ℋ E, K.Hit N u x ξ ∧ K.Hit N v x ξ := /-impl-/ by
  let w : ℋ (E → ℂ) := fun z => inner ℂ (u z) (v z)
  have hw : K.FieldOK w := fun y =>
    (hu y).bilinear (hv y) (isBoundedBilinearMap_inner (𝕜 := ℂ)).toContinuousLinearMap
  have hw' : K.SuppMod w := by
    have hn (x : ℋ E) (hx : Ev (w x ≠ 0)) : Ev (u x ≠ 0) := hx.mono fun hx he =>
      hx (by simp only [w, he, inner_zero_left])
    exact fun x y hx hy => hs x y (hn _ hx) (hn _ hy)
  have h : ¬ K.Negl (Axes.ft w 0) := by
    simpa only [Axes.ft, neg_zero, Axes.zero_wave, one_smul, w] using h
  obtain ⟨x, hh⟩ := hit_of_ft r hw hw' h
  obtain ⟨η, h₁, h₂⟩ := hh.of_inner r hu.tame hv.tame
  exact ⟨x, η, h₁, by simpa only [zero_add] using h₂⟩

end
end Scale

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
