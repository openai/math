module

public import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Statement
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.ClassicalEquation
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SobolevComparison
import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Upper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Zooming into the event

Finite rescalings: strong and mild evolution with known lifespan;
uniform bounds (in particular weak L³ and L⁴); passage from sup
convergence to convergence in Lebesgue norms above the critical one.
-/

open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.LorentzSpace
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped Real ENNReal BoundedContinuousFunction

namespace AncientLimits

open scoped FastVector FastLp FastSob
open TerminalTrace

variable {ν B : ℝ}

scoped instance fact4 : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem Shrinks.start {z : ℕ → Zoom ν B} (hz : Shrinks z) :
    Tendsto (fun j => (z j).start) atTop atBot := by
  have hB := (z 0).sample.env.pos
  refine tendsto_atBot.mpr fun a => ?_
  have lim := (hz.pow 2).const_mul a
  rw [zero_pow (by decide), mul_zero] at lim
  filter_upwards [lim.eventually (le_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr hB)))] with j hj
  exact (div_le_iff₀ (sq_pos_of_pos (z j).pos)).mpr
    ((neg_le_neg (z j).sample.env.lower).trans hj)

namespace Zoom

def time (z : Zoom ν B) (s : ℝ) : ℝ := z.sample.T + z.r ^ 2 * s

theorem valid (z : Zoom ν B) {s : ℝ} (hs : s ∈ Ico z.start 0) :
    z.time s ∈ Ico 0 z.sample.T := by
  have hr := sq_pos_of_pos z.pos
  have h := (div_le_iff₀ hr).mp hs.1
  exact ⟨by unfold time; linarith, add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hr hs.2)⟩

theorem lives (z : Zoom ν B) {s : ℝ} (hs : s ∈ Ico z.start 0) :
    (z.time s : EReal) < SobolevSolution.lifespan ν 1 z.sample.data := by
  rw [z.sample.life]
  exact EReal.coe_lt_coe (z.valid hs).2

theorem continuous_series (hν : 0 < ν)
    {X : Type} [TopologicalSpace X] (z : X → Zoom ν B) (s : X → ℝ)
    (hs : ∀ x, s x ∈ Ico (z x).start 0)
    (cs : Continuous s) (cr : Continuous fun x => (z x).r)
    (cf : Continuous fun x => (z x).sample.data)
    (ct : Continuous fun x => (z x).sample.T)
    (cz : Continuous fun x => (z x).sample.z) :
    Continuous (fun x => (z x).u (s x)) := by
  let t x := (z x).time (s x)
  have c : Continuous t := ct.add ((cr.pow 2).mul cs)
  have hv : Continuous (fun x => SobolevSolution.solution ν 1 (z x).sample.data (t x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have ht y : 0 ≤ t y := ((z y).valid (hs y)).1
    have lwp := SobolevSolution.lwp ℝ (w := .polynomial 3) (by decide) hν 1
    exact (lwp.jointly continuousAt_const continuousAt_const cf.continuousAt c.continuousAt
      ht ((z x).lives (hs x))).2
  exact (SobolevSolution.continuousOn_rescale (k := 3)).comp_continuous
    (cr.prodMk (cr.prodMk (cz.prodMk hv))) fun x => (z x).pos

end Zoom

theorem lp_eq {p : ℝ≥0∞} {w : Profile} (hw : MemLp w p volume) :
    lp p w = hw.toLp w :=
  dite_eq_left hw

theorem lp_top (w : Profile) : lp ⊤ w = bcfToLp ℝ w :=
  lp_eq w.memLp_top

namespace Zoom

variable (z : Zoom ν B)

private theorem three : 2 ≤ (Weight.polynomial 3).order := by decide

theorem v_eq (s : ℝ) : (z.v s : R3 → R3) = z.u s :=
  funext (HartleySpace.toBoundedContinuous_apply three _)

theorem lp_v {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (s : ℝ) : MemLp (z.v s) p volume ∧ lp p (z.v s) = (z.u s).toLp p := by
  have ae := HartleySpace.toLp_ae three hp (z.u s)
  have ae' : (z.u s).toLp p =ᵐ[volume] z.v s :=
    ae.trans (EventuallyEq.of_eq (z.v_eq s).symm)
  have mem := (Lp.memLp _).ae_eq ae'
  refine ⟨mem, ?_⟩
  rw [lp_eq mem]
  exact Lp.ext (mem.coeFn_toLp.trans ae'.symm)

theorem start_neg : z.start < 0 :=
  div_neg_of_neg_of_pos (neg_lt_zero.mpr z.sample.env.time_pos) (sq_pos_of_pos z.pos)

theorem cont (hν : 0 < ν) : ContinuousOn z.u (Ico z.start 0) :=
  continuousOn_iff_continuous_domRestrict.mpr <|
    continuous_series hν (fun _ => z) Subtype.val (fun x => x.prop)
      continuous_subtype_val continuous_const continuous_const continuous_const continuous_const

/-! ## Restart as strong and mild solutions -/

private theorem detail (hν : 0 < ν) {s : ℝ} (hs : s ∈ Ico z.start 0) {t : ℝ} (ht : 0 ≤ t) :
    ((t : EReal) < SobolevSolution.lifespan ν 1 (z.u s) ↔ t < -s) ∧
    (t < -s → z.u (s + t) = SobolevSolution.solution ν 1 (z.u s) t) := by
  let g := SobolevSolution.solution ν 1 z.sample.data (z.time s)
  have hr := sq_pos_of_pos z.pos
  have ct := mul_nonneg hr.le ht
  have cs := (z.valid hs).1
  have res := SobolevSolution.restart_lifespan three hν cs (z.lives hs) ct
  have src : ((z.time s + z.r ^ 2 * t : ℝ) : EReal) <
    SobolevSolution.lifespan ν 1 z.sample.data ↔ t < -s := by
    rw [z.sample.life, EReal.coe_lt_coe_iff, time]
    conv_rhs => rw [← mul_lt_mul_iff_right₀ hr]
    constructor <;> intro <;> linarith
  let resize : SobolevSolution.Resize ν 1 ν 1 z.r (z.r ^ 2) z.r :=
    ⟨hν, z.pos.ne', hr, z.pos, mul_comm ν _, by ring⟩
  have hk := resize.lifespan_iff (k := 3) three z.sample.z g t
  refine ⟨(hk.trans res.symm).trans src, fun early => ?_⟩
  have ok := src.mpr early
  have scale := resize.solution_eq (k := 3) three z.sample.z ht (res.mp ok)
  rw [← SobolevSolution.restart three hν cs ct ok] at scale
  have te : z.sample.T + z.r ^ 2 * (s + t) = z.time s + z.r ^ 2 * t := by unfold time; ring
  rw [u, te]
  exact scale.symm

theorem life (hν : 0 < ν) {s : ℝ} (hs : s ∈ Ico z.start 0) :
    SobolevSolution.lifespan ν 1 (z.u s) = ((-s : ℝ) : EReal) := by
  have h0 := neg_pos.mpr hs.2
  apply le_antisymm
  · exact not_lt.mp (mt (z.detail hν hs h0.le).1.mp (lt_irrefl _))
  · by_contra! lo
    obtain ⟨t, ht, ht'⟩ := EReal.exists_between_coe_real lo
    have hl := (z.detail hν hs (le_refl (0 : ℝ))).1.mpr h0
    have p := (EReal.coe_lt_coe_iff.mp (hl.trans ht)).le
    exact ht.asymm ((z.detail hν hs p).1.mpr (EReal.coe_lt_coe_iff.mp ht'))

theorem step (hν : 0 < ν) {s t : ℝ} (hs : z.start ≤ s) (ht : t ∈ Ico s 0) :
    ((t - s : ℝ) : EReal) < SobolevSolution.lifespan ν 1 (z.u s) ∧
    z.u t = SobolevSolution.solution ν 1 (z.u s) (t - s) := by
  obtain ⟨hl, h⟩ := z.detail hν ⟨hs, ht.1.trans_lt ht.2⟩ (sub_nonneg.mpr ht.1)
  rw [add_sub_cancel] at h
  have e : t - s < -s := by linarith [ht.2]
  exact ⟨hl.mpr e, h e⟩

theorem solenoidal (hν : 0 < ν) {s : ℝ} (hs : s ∈ Ico z.start 0) :
    Solenoidal (z.v s) := by
  rw [z.v_eq]
  exact SobolevSolution.solenoidal_rescale (k := 3) _ z.pos _
    ((SobolevSolution.lwp ℝ three hν 1).solenoidal z.sample.sol (z.valid hs).1 (z.lives hs))

theorem mildLife (hν : 0 < ν) {s : ℝ} (hs : s ∈ Ico z.start 0) :
    BoundedMild.lifespan ν (bcfToLp ℝ (z.v s)) = ((-s : ℝ) : EReal) := by
  rw [← lp_top, (z.lp_v le_top _).2, BoundedMild.lifespan_toLp
    (SobolevSolution.good_polynomial (by decide)) hν,
    z.life hν hs]

theorem mildSol (hν : 0 < ν) {s t : ℝ} (hs : s ∈ Ico z.start 0) (ht : t ∈ Ico s 0) :
    bcfToLp ℝ (z.v t) = BoundedMild.solution ν (bcfToLp ℝ (z.v s)) (t - s) := by
  obtain ⟨e, sol⟩ := z.step hν hs.1 ht
  rw [← lp_top, ← lp_top, (z.lp_v le_top _).2, (z.lp_v le_top _).2,
    BoundedMild.solution_toLp
      (SobolevSolution.good_polynomial (by decide)) hν (sub_nonneg.mpr ht.1) e, sol]

/-! ## Speed bounds -/

theorem root (s : ℝ) :
    √(z.sample.T - z.time s) = z.r * √(-s) := by
  rw [show z.sample.T - z.time s = z.r ^ 2 * (-s) by unfold time; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq z.pos.le]

theorem eval (s : ℝ) (y : R3) :
    z.v s y = z.r • z.sample.vel (z.time s) (z.sample.z + z.r • y) := by
  rw [z.v_eq, u, SobolevSolution.rescale_apply (k := 3) three _ z.pos, add_comm (z.r • y)]
  rfl

theorem rescale (l : ℝ) (hl : 0 < l) (s : ℝ) (y : R3) :
    (z.scale l hl).v s y = l • z.v (l ^ 2 * s) (l • y) := by
  rw [Zoom.eval, z.eval]
  simp only [Zoom.time, Zoom.scale]
  rw [← smul_smul, smul_smul z.r l, mul_comm z.r l]
  rw [mul_pow, mul_comm (l ^ 2), mul_assoc]

theorem speed (hν : 0 < ν) {s : ℝ} (hs : s ∈ Ico z.start 0) (y : R3) :
    ‖z.v s y‖ ≤ B * (z.r + 1 / (√(-s) + ‖y‖)) := by
  rw [z.eval, norm_smul, Real.norm_of_nonneg z.pos.le]
  refine (mul_le_mul_of_nonneg_left (Sample.speed hν z.sample (z.valid hs) _) z.pos.le).trans ?_
  rw [z.root, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg z.pos.le, ← mul_add]
  rw [mul_left_comm, mul_add, mul_one]
  rw [← div_div, ← mul_div_assoc, mul_one_div_cancel z.pos.ne']

theorem sup (hν : 0 < ν) {s t : ℝ} (hs : s ∈ Ico z.start 0) (ht : t ∈ Ioc 0 (-s)) :
    ‖z.v s‖ ≤ B * (√B + 1) / √t := by
  have hB := z.sample.env.pos
  have h := Real.sqrt_pos.mpr (ht.1)
  have hr : z.r * √t ≤ √B := by
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) z.pos.le).trans
    rw [← z.root]
    exact Real.sqrt_le_sqrt ((sub_le_self _ (z.valid hs).1).trans z.sample.env.upper)
  refine ((z.v s).norm_le (by positivity)).mpr fun y => (z.speed hν hs y).trans ?_
  rw [mul_div_assoc, add_div]
  have := (le_div_iff₀ h).mpr hr
  gcongr
  exact (Real.sqrt_le_sqrt ht.2).trans (le_add_of_nonneg_right (norm_nonneg _))

private theorem energy_sq (s : ℝ) :
    ‖(z.u s).toL2‖ ^ 2 = ‖z.sample.l2 (z.time s)‖ ^ 2 / z.r := by
  rw [HartleySpace.norm_toL2_sq, Sample.l2, HartleySpace.norm_toL2_sq, ← z.v_eq]
  change _ = (∫ y, ‖z.sample.vel (z.time s) y‖ ^ 2) / z.r
  simp_rw [z.eval, norm_smul, Real.norm_of_nonneg z.pos.le, mul_pow]
  let g := fun x => ‖z.sample.vel (z.time s) x‖ ^ 2
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun y => g (z.sample.z + y)) z.r (hR := z.pos.le),
    integral_add_left_eq_self g _, smul_eq_mul, show Module.finrank ℝ R3 = 3 by simp [R3, V]]
  unfold g
  field_simp [z.pos.ne']

theorem energy (hν : 0 < ν) {s : ℝ} (hs : s ∈ Ico z.start 0) :
    ‖(z.u s).toL2‖ ≤ (B * B ^ (1 / 4 : ℝ)) * (-z.start) ^ (1 / 4 : ℝ) := by
  have hB := z.sample.env.pos
  have hr := z.pos
  rw [start, neg_div, neg_neg]
  have ht := z.sample.env.time_pos
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  have q (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 4 : ℝ)) ^ 4 = a := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  rw [mul_pow, mul_pow, q _ hB.le, q _ (by positivity), ← mul_div_assoc,
    show 4 = 2 * 2 from rfl, pow_mul, z.energy_sq, div_pow, ← pow_mul]
  have h : 1 ≤ B * z.sample.T := (div_le_iff₀' hB).mp (by simpa using z.sample.env.lower)
  rw [mul_assoc]
  have he := Sample.energy hν z.sample (z.valid hs)
  gcongr
  exact (pow_le_pow_left₀ (norm_nonneg _) he _).trans
    (le_mul_of_one_le_right (by positivity) h)

end Zoom

/-! ## Higher moments via weak L³ -/

private def factor (p L : ℝ) : ℝ :=
  (p / (p - 3) * L ^ 3) ^ (1 / p)

private theorem lp_bound (p : ℝ≥0∞) (hp : 3 < p.toReal) {L d : ℝ}
    (w : Profile) (h : WeakThree w L) (hd : ‖w‖ ≤ d) :
    MemLp w p volume ∧
    ‖lp p w‖ ≤ factor p.toReal L * d ^ ((p.toReal - 3) / p.toReal) := by
  have pd : 0 < p.toReal := by linarith
  obtain ⟨h0, ht⟩ := ENNReal.toReal_pos_iff.mp pd
  have dn := (norm_nonneg _).trans hd
  have Ln := h.nonneg
  have low := h.low w.continuous.aestronglyMeasurable hp dn
    (.of_forall fun x => (w.norm_coe_le_norm x).trans hd)
  have hq := sub_nonneg.mpr hp.le
  have bound := ENNReal.rpow_le_rpow low (one_div_nonneg.mpr pd.le)
  rw [← eLpNorm_eq_lintegral_rpow_enorm_toReal h0.ne' ht.ne
    w.continuous.aestronglyMeasurable,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at bound
  have mem : MemLp w p volume :=
    bound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨mem, ?_⟩
  rw [lp_eq mem, Lp.norm_toLp, factor,
    show (p.toReal - 3) / p.toReal = (p.toReal - 3) * (1 / p.toReal) by ring,
    Real.rpow_mul dn, ← Real.mul_rpow (by positivity) (by positivity)]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) bound)

/-- Interpolation from sup and weak L³: a converging sequence with a
uniform weak L³ bound yields Lᵖ convergence at a power of the rate. -/
theorem lp_limit_bound (p : ℝ≥0∞) (hp : 3 < p.toReal)
    {w : ℕ → Profile} {v : Profile} {L : ℝ}
    (h : Tendsto w atTop (𝓝 v)) (hw : ∀ᶠ j in atTop, WeakThree (w j) L) :
    MemLp v p volume ∧ ∃ C ≥ (0 : ℝ), ∃ a > (0 : ℝ), ∀ᶠ j in atTop,
      MemLp (w j) p volume ∧
      (eLpNorm (⇑(w j - v)) p volume).toReal ≤ C * dist (w j) v ^ a := by
  have hv := WeakThree.ae_limit hw (.of_forall fun x =>
    (continuous_eval_const x).continuousAt.tendsto.comp h)
  have h₁ := sub_pos.mpr hp
  have h₂ := hv.nonneg
  refine ⟨(lp_bound p hp v hv le_rfl).1, factor p.toReal (2 * (L + L)),
    by unfold factor; positivity, _, div_pos h₁ (by linarith : 0 < p.toReal), ?_⟩
  filter_upwards [hw] with j hj
  obtain ⟨mem, hb⟩ := lp_bound p hp (w j - v) (hj.sub hv) le_rfl
  rw [lp_eq mem, Lp.norm_toLp, ← dist_eq_norm] at hb
  exact ⟨(lp_bound p hp (w j) hj le_rfl).1, hb⟩

theorem lp_limit (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 3 < p)
    {w : ℕ → Profile} {v : Profile} {L : ℝ}
    (h : Tendsto w atTop (𝓝 v)) (hw : ∀ᶠ j in atTop, WeakThree (w j) L) :
    MemLp v p volume ∧ Tendsto (fun j => lp p (w j)) atTop (𝓝 (lp p v)) := by
  rcases eq_or_ne p ⊤ with hp' | hp'
  · subst p
    simp only [lp_top]
    exact ⟨v.memLp_top, (bcfToLp ℝ).continuous.continuousAt.tendsto.comp h⟩
  have h₃ : 3 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by norm_num : (3 : ℝ≥0∞) ≠ ⊤) hp').mpr hp
  obtain ⟨mv, C, _, a, ha, hb⟩ := lp_limit_bound p h₃ h hw
  refine ⟨mv, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have lim := ((tendsto_iff_dist_tendsto_zero.mp h).rpow_const (Or.inr ha.le)).const_mul C
  rw [Real.zero_rpow ha.ne', mul_zero] at lim
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ lim
  filter_upwards [hb] with j hj
  rw [dist_eq_norm, lp_eq hj.1, lp_eq mv, ← hj.1.toLp_sub mv, Lp.norm_toLp]
  exact hj.2

theorem Zoom.weak (hν : 0 < ν) (hB : 0 < B) :
    ∃ L, ∀ z : Zoom ν B, ∀ s ∈ Ico z.start 0, WeakThree (z.v s) L := by
  obtain ⟨L, _, weak⟩ := Sample.weak ν B hν hB
  refine ⟨L, fun z s hs => ?_⟩
  rw [funext (z.eval s)]
  exact (weak _ _ (z.valid hs)).zoom z.pos _

theorem Zoom.four (hν : 0 < ν) (hB : 0 < B) :
    ∃ C, ∀ z : Zoom ν B, ∀ s ∈ Ioo z.start 0, ∀ t ∈ Ioc 0 (-s),
      ‖(z.u s).toLp 4‖ ≤ C * t ^ (-1 / 8 : ℝ) := by
  obtain ⟨L, weak⟩ := Zoom.weak hν hB
  refine ⟨factor 4 L * (B * (√B + 1)) ^ (1 / 4 : ℝ), fun z s hs t ht => ?_⟩
  rw [← (z.lp_v (by norm_num : (2 : ℝ≥0∞) ≤ 4) _).2]
  have m := Ioo_subset_Ico_self hs
  refine (lp_bound 4 (by norm_num) _ (weak z s m) (z.sup hν m ht)).2.trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofNat, Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow t, ← Real.rpow_mul ht.1.le,
    neg_div, Real.rpow_neg ht.1.le, div_eq_mul_inv _ (t ^ _), ← mul_assoc]
  norm_num

/-! ## Convergence in Lᵖ

Use a sequential test for convergence in each norm of interest.
-/

/-- Continuous convergence in sup norm (varying times). -/
def Tracks (z : ℕ → Zoom ν B) (v : ℝ → Profile) : Prop :=
  ∀ s < 0, ∀ {n : ℕ → ℕ} {t : ℕ → ℝ}, Tendsto n atTop atTop → Tendsto t atTop (𝓝 s) →
    Tendsto (fun j => (z (n j)).v (t j)) atTop (𝓝 (v s))

variable {z : ℕ → Zoom ν B} {v : ℝ → Profile}

theorem Tracks.point (h : Tracks z v) {s : ℝ} (hs : s < 0) :
    Tendsto (fun j => (z j).v s) atTop (𝓝 (v s)) :=
  h _ hs tendsto_id tendsto_const_nhds

theorem upgrade {E : Type} [MetricSpace E] {mem : Profile → Prop} {F : Profile → E}
    (hz : Shrinks z) (hv : Tracks z v)
    (approx : ∀ z : Zoom ν B, (∀ s ∈ Ioo z.start 0, mem (z.v s)) ∧
      ContinuousOn (F ∘ z.v) (Ioo z.start 0))
    (vary : ∀ z : ℕ → Zoom ν B, Shrinks z → Tracks z v →
      ∀ s < 0, ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝 s) →
        mem (v s) ∧ Tendsto (fun j => F ((z j).v (t j))) atTop (𝓝 (F (v s)))) :
    Converges mem F z v := by
  have fixed {s : ℝ} (hs : s < 0) := vary z hz hv s hs _ tendsto_const_nhds
  have joint {s : ℝ} (hs : s < 0) :
      Tendsto (fun p => F ((z p.1).v p.2)) (atTop ×ˢ 𝓝 s) (𝓝 (F (v s))) :=
    tendsto_iff_seq_tendsto.mpr fun _ h => (vary _ (hz.comp h.fst)
      (fun u hu _ _ hn ht => hv u hu (h.fst.comp hn) ht) _ hs _ h.snd).2
  have cont {s : ℝ} (hs : s < 0) : ContinuousAt (F ∘ v) s := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have sw := (joint hs).comp (tendsto_snd.prodMk tendsto_fst)
    filter_upwards [gt_mem_nhds hs, (Metric.tendsto_nhds.mp sw _ (half_pos hε)).curry]
      with t ht h
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    exact le_of_tendsto ((fixed ht).2.dist tendsto_const_nhds) (h.mono fun _ h => h.le)
  refine ⟨fun _ => (approx _).1, fun _ => (approx _).2, fun _ hs => (fixed hs).1,
    fun _ hs => (cont hs).continuousWithinAt,
    isOpen_Iio.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun s hs =>
      tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
  simpa using ((cont hs).tendsto.comp tendsto_snd).dist (joint hs)

theorem lp_vary (hν : 0 < ν) (hB : 0 < B) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 3 < p)
    (z : ℕ → Zoom ν B) (hz : Shrinks z) (hv : Tracks z v)
    (s : ℝ) (hs : s < 0) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 s)) :
    MemLp (v s) p volume ∧ Tendsto (fun j => lp p ((z j).v (t j))) atTop (𝓝 (lp p (v s))) := by
  obtain ⟨L, weak⟩ := Zoom.weak hν hB
  refine lp_limit p hp (hv _ hs tendsto_id ht) (L := L) ?_
  filter_upwards [hz.start.eventually (eventually_le_atBot (s - 1)),
    ht.eventually (Ioo_mem_nhds (sub_one_lt _) hs)] with j hj hj'
  exact weak _ _ ⟨hj.trans hj'.1.le, hj'.2⟩

theorem lp_converges (hν : 0 < ν) (hB : 0 < B) (hz : Shrinks z) (hv : Tracks z v)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 3 < p) :
    Converges (fun w => MemLp w p volume) (lp p) z v := by
  refine upgrade hz hv (fun z => ?_) (lp_vary hν hB p hp)
  have hp' : 2 ≤ p := le_trans (by norm_num) hp.le
  refine ⟨fun s _ => (z.lp_v hp' s).1, ?_⟩
  have c := (z.cont hν).mono Ioo_subset_Ico_self
  exact ((HartleySpace.toLp p).continuous.comp_continuousOn c).congr fun s _ => (z.lp_v hp' s).2

end AncientLimits

end

end OAI.MathematicalPhysics.NavierStokes
