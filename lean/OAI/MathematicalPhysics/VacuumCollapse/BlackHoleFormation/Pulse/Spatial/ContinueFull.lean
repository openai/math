module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.ContinueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveCauchyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.SpatialContinueStrip
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Continue.Cone
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing.Grow
import Mathlib.Topology.LocallyConstant.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuation on full wings

Goursat start, uniform steps and exhaustion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

noncomputable section
open SmoothBranching
section
namespace Continue

open Set Filter
open AP hiding Pt Box
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## The Goursat start

On the past wing the entry x = 0 is characteristic. At any
finite right edge we get an initial rectangle from Goursat
theory, with no uniformity required as that edge tends out.
-/

section

open Wing

def problem (s t : Raw) : Problem where
  e := 1
  l := fun _ => 1
  left := fun p => (s p).ψ 4
  bot := t

lemma compare [GoursatAPI] {s t g f : Raw} {B : AP.Box} (hb : B.Good)
    (out : (problem g f).Out B s)
    (hs : (problem g f).Solves ∞ B s) (ht : (problem g f).Solves ∞ B t) :
    EqOn s t B.set :=
  GoursatAPI.unique hb (fun _ _ => contDiffAt_const) out
    (hs.of_le (by decide)) (ht.of_le (by decide))

variable {b : Box} {s t : Raw}

def box (A H : ℝ) (f : ℝ → ℝ) : AP.Box := ⟨A, H, 0, f⟩

variable {A H : ℝ} {seed : Seed} {f : ℝ → ℝ}

/-- The pointwise collar input on a left neighborhood, in AP coordinates. -/
lemma collar (ha : 0 < A) (ok : seed.Ok past A) {p : AP.Pt}
    (hv : p.v ∈ Icc A (2*A)) (hw : 0 ≤ p.w) (hx : p.v * p.w ≤ 7/5) (hu : p.u ≠ 0) :
    (∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ seed.collar q) ∧
    (∀ R g, (problem seed.collar seed.trace).SolvesAt (box A R g) seed.collar p) := by
  have hpos := ha.trans_le hv.1
  have band : past.band A (fromAP p) := by
    have e : Real.exp (fromAP p).t = p.v := Real.exp_log hpos
    exact ⟨⟨hv.1.trans e.ge, ⟨mul_nonneg hpos.le hw, hx⟩, hu⟩, e.le.trans hv.2⟩
  have cd := ok.works.cd _ band
  have full := ok.works.full _ band
  rw [ap_fromAP hpos] at cd full
  exact ⟨cd, fun _ _ =>
    ⟨full, fun _ => rfl, fun e => (ok.past rfl).agree p hv e hu⟩⟩

lemma init_works (ha : 0 < A) (ok : seed.Ok past A) (H : ℝ) (f : ℝ → ℝ) (δ : ℝ) :
    (problem seed.collar seed.trace).Works ∞ (box A H f) δ where
  inv _ _ _ _ := rfl
  lapse _ _ := by simp [problem]
  spin v w d u hd hu := congrArg (fun x : State => x.ψ 4)
    ((ok.past rfl).collar_equiv ((v, w), u) hu d hd)
  equiv := (ok.past rfl).trace_equiv
  scri _ p h := ((ok.past rfl).scri p h.1.1.1 h.2 h.1.2.2).1
  corner _ := by
    refine ⟨seed.collar, ?_⟩
    intro p h
    have hv : p.v = A := h.1.2
    have hw : p.w = 0 := h.2.2
    have hv' : p.v < 2*A := by linarith only [hv, ha]
    have hx : p.v * p.w < 7/5 := by rw [hw, mul_zero]; norm_num
    have cv : Continuous AP.Pt.v := continuous_fst.fst
    have cw : Continuous AP.Pt.w := continuous_fst.snd
    have cd := (collar ha ok ⟨hv.ge, hv'.le⟩ hw.ge hx.le h.1.1.2.2).1
    filter_upwards [cd, cv.continuousAt.eventually (gt_mem_nhds hv'),
      (cv.mul cw).continuousAt.eventually (gt_mem_nhds hx)] with q hq v x
    exact ⟨hq, fun r => (collar ha ok ⟨r.1, v.le⟩ r.2.1 x.le r.2.2).2 H f⟩
  thick ne := (ne rfl).elim

/-- Smooth input on the axis and scri. -/
lemma init_smooth (ha : 0 < A) (ok : seed.Ok past A)
    (small : A * f A ≤ 7/5) :
    (problem seed.collar seed.trace).Smooth (box A H f) where
  l _ _ := .of_forall fun _ => contDiffAt_const
  bot p h := ((ok.past rfl).scri p h.1.1.1 h.2 h.1.2.2).2
  left p h := by
    have hv : p.v = A := h.2
    have hx : p.v * p.w ≤ 7/5 := by
      apply le_trans _ small
      calc
        _ ≤ p.v * f p.v := mul_le_mul_of_nonneg_left h.1.2.1.2 (hv.ge.trans' ha.le)
        _ = _ := by rw [hv]
    refine (collar ha ok ⟨hv.ge, by linarith only [hv, ha]⟩ h.1.2.1.1 hx h.1.2.2).1.mono ?_
    intro q hq
    exact (State.ψL 4).contDiff.contDiffAt.comp q hq

lemma init_thin (ha : 0 < A) (ok : seed.Ok past A) (H : ℝ) (n : ℕ) :
    Problem.ThinRegular n ({0} : Set ℝ) (box A H 0)
      (fun _ => problem seed.collar seed.trace) := by
  have smooth := init_smooth (f := 0) (H := H) ha ok (by norm_num)
  have le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine ⟨fun _ _ => contDiffAt_const, fun _ _ => contDiffAt_const, ?_, ?_⟩
  · intro y h
    exact ((smooth.left _ h.2).self_of_nhds.of_le le).comp y contDiffAt_snd
  · intro y h
    exact ((smooth.bot _ h.2).self_of_nhds.of_le le).comp y contDiffAt_snd

structure Thin (seed : Seed) (A H : ℝ) (f : ℝ → ℝ) (s : Raw) : Prop where
  good : (box A H f).Good
  small : ∀ v ∈ Icc A H, v * f v ≤ 7/5
  solves : (problem seed.collar seed.trace).Solves ∞ (box A H f) s
  cd : ∀ p ∈ (box A H f).set, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ s q
  out : (problem seed.collar seed.trace).Out (box A H f) s

lemma grow_works (ha : 0 < A) (ok : seed.Ok past A) (H : ℝ) (f : ℝ → ℝ) (δ : ℝ) :
    (problem seed.collar seed.trace).Works ∞ ((box A H f).grow δ) δ :=
  init_works ha ok (H+δ) (fun v => f v + δ) δ

/-- Smooth existence on some sufficiently thin outflow domain. -/
theorem exists_thin [GoursatAPI] (ha : 0 < A) (ok : seed.Ok past A) (hH : A < H) :
    ∃ f s, Thin seed A H f s := by
  obtain ⟨m, -, smooth⟩ := GoursatAPI.smooth
  obtain ⟨n, -, thin⟩ := GoursatAPI.thin m
  have hw := (grow_works ha ok H 0 1).of_le (j := n) (WithTop.coe_le_coe.mpr le_top)
  have hpos := ha.trans hH
  obtain ⟨f, s, good, small, -, fence, δ, hδ, solve⟩ :=
    thin isCompact_singleton (show (box A H 0).lo < _ from hH) rfl rfl
      (init_thin ha ok H n) ⟨1, one_pos, .of_forall fun _ => hw⟩
      (inv_pos.mpr hpos)
  have bound (v) (hv : v ∈ Icc A H) : v * f v ≤ 7/5 := calc
    _ ≤ v * H⁻¹ := mul_le_mul_of_nonneg_left (small v hv).le (ha.le.trans hv.1)
    _ ≤ H * H⁻¹ := mul_le_mul_of_nonneg_right hv.2 (inv_nonneg.mpr hpos.le)
    _ ≤ _ := by rw [mul_inv_cancel₀ hpos.ne']; norm_num
  rw [nhdsSet_singleton] at solve
  have fs := fence 0 rfl
  obtain ⟨t, cd, ε, hε, st, eq⟩ :=
    smooth (B := box A H f) good rfl (init_smooth ha ok (bound A ⟨le_rfl, hH.le⟩))
      fs ⟨δ, hδ, grow_works ha ok H f δ, solve.self_of_nhds⟩
  refine ⟨f, t, good, bound, st.ungrow hε.le, cd, ?_⟩
  intro p hp top
  have : p ∈ ((box A H f).grow ε).set :=
    ⟨⟨hp.1.1, hp.1.2.trans (le_add_of_nonneg_right hε.le)⟩,
      ⟨hp.2.1.1, hp.2.1.2.trans (le_add_of_nonneg_right hε.le)⟩, hp.2.2⟩
  rw [eq this]
  exact fs.out p hp top

/-- In the initial v band the thin solution and the input collar solve
the same problem. Compare them using outflow on the original thin top. -/
lemma thin_agree [GoursatAPI] (ha : 0 < A) (ok : seed.Ok past A)
    (sol : Thin seed A H f s) :
    ∀ p ∈ (box A H f).set, p.v ≤ 2*A → s p = seed.collar p := by
  let B := box A (min H (2*A)) f
  have sub : Icc B.lo B.hi ⊆ Icc A H := Icc_subset_Icc_right (min_le_left ..)
  have good : B.Good :=
    ⟨lt_min sol.good.time (show A < 2*A by linarith), fun _ hv => sol.good.depth _ (sub hv),
      fun _ hv => sol.good.cd_bot _ (sub hv), fun _ hv => sol.good.cd_top _ (sub hv)⟩
  have inc : B.set ⊆ (box A H f).set := fun _ h => ⟨sub h.1, h.2⟩
  let P := problem seed.collar seed.trace
  have atPoint (p) (h : p ∈ B.set) :
      ContDiffAt ℝ ∞ seed.collar p ∧ P.SolvesAt B seed.collar p := by
    have hv : p.v ∈ Icc A (2*A) := ⟨h.1.1, h.1.2.trans (min_le_right ..)⟩
    have hx : p.v * p.w ≤ p.v * f p.v := mul_le_mul_of_nonneg_left
      h.2.1.2 (ha.le.trans hv.1)
    have c := collar ha ok hv h.2.1.1 (hx.trans (sol.small _ (sub h.1))) h.2.2
    exact ⟨c.1.self_of_nhds, c.2 _ _⟩
  have pc : P.Solves ∞ B seed.collar :=
    ⟨(ok.past rfl).collar_equiv, fun p h => (atPoint p h).1,
      fun p h => (atPoint p h).2⟩
  have out : P.Out B s := fun p h => sol.out p (inc h)
  intro p h hv
  exact compare good out (sol.solves.mono rfl rfl inc) pc
    (show p ∈ B.set from ⟨⟨h.1.1, le_min h.1.2 hv⟩, h.2⟩)

lemma thin_width (ha : 0 < A) (sol : Thin seed A H f s) :
    ∃ x > 0, ∀ v ∈ Icc A H, x / v ≤ f v := by
  have c : ContinuousOn (fun v => f v * v) (Icc A H) :=
    fun _ hv => ((sol.good.cd_top _ hv).self_of_nhds.continuousAt.mul
      continuousAt_id).continuousWithinAt
  obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr sol.good.time.le) c
  refine ⟨_, mul_pos (sol.good.depth _ hv) (ha.trans_le hv.1), fun r hr => ?_⟩
  exact (div_le_iff₀ (ha.trans_le hr.1)).mpr (hm hr)

theorem start_past [GoursatAPI]
    (ha : 0 < A) (ok : seed.Ok past A) (v : ValidBox past A b) :
    ∃ x ∈ stages past b, ∃ s, Partial past A seed (cut b x) s := by
  have l : Real.exp b.lo = A := by rw [v.lo, Wing.start, Real.exp_log ha]
  have hH : A < Real.exp b.hi := l ▸ Real.exp_lt_exp.mpr
    ((lt_add_one _).trans_le (width v.box))
  obtain ⟨f, s, sol⟩ := exists_thin ha ok hH
  obtain ⟨y, hy, inner⟩ := thin_width ha sol
  let x := min y b.stop
  have hx : x ∈ stages past b := by
    rw [past_stages]
    exact ⟨lt_min hy v.box.1, min_le_right ..⟩
  let c := cut b x
  have hc : c.Ok past := ok_cut v.box hx
  have inc {p} (h : c.Within past p) : p.ap ∈ (box A (Real.exp b.hi) f).set := by
    obtain ⟨d, a, e⟩ := (past_within hc).mp h
    have hv : p.ap.v ∈ Icc A (Real.exp b.hi) :=
      ⟨l.ge.trans (Real.exp_le_exp.mpr a.1), Real.exp_le_exp.mpr a.2⟩
    refine ⟨hv, ?_, e⟩
    rw [ap_w]
    exact ⟨div_nonneg d.1 p.ap_v_pos.le,
      le_trans (div_le_div_of_nonneg_right (d.2.trans (min_le_left ..)) p.ap_v_pos.le) (inner _ hv)⟩
  refine ⟨x, hx, s, ?_⟩
  refine {
    box := hc
    lo := v.lo
    works := {
      cd := fun _ h => sol.cd _ (inc h)
      full := fun _ h => (sol.solves.onSet _ (inc h)).full
      equiv := fun _ h => sol.solves.equiv _ h.2.2
    }
    equiv := sol.solves.equiv
    band := fun _ h d => thin_agree ha ok sol _ (inc h) d.2
    foot := ?_
  }
  intro p h e
  exact (sol.solves.onSet _ (inc h)).bot
    (show p.x * Real.exp (-p.t) = 0 by rw [e]; exact zero_mul _)

lemma start_future (ha : 0 < A) (ok : seed.Ok future A) (v : ValidBox future A b)
    (high : 0.95 ≤ b.stop) : ∃ s, Partial future A seed b s := by
  have sub (p) (h : b.Within future p) : future.band A p :=
    ⟨inside v ha h, high.trans ((future_within v.box).mp h).1.1⟩
  -- The one-piece case of pasting, to have global equivariance.
  obtain ⟨s, works, equiv, agree⟩ := paste (ι := Unit)
    (product_box future b) v.box.uniqueDiff (fun _ => product_band future A)
    (fun _ => ok.works)
    (fun _ _ => ⟨(), .of_forall sub⟩) (fun _ _ _ _ _ _ => rfl)
  exact ⟨s, v, works, agree (), fun p h _ => agree () p h (sub p h), equiv⟩

lemma start_stage [GoursatAPI] {w : Wing} (ha : 0 < A)
    (ok : seed.Ok w A) (v : ValidBox w A b) :
    ∃ c ∈ stages w b, ∃ s, Partial w A seed (cut b c) s := by
  cases w
  · exact start_past ha ok v
  · have h : max b.stop 0.95 ∈ stages future b := by
      rw [future_stages]
      exact ⟨le_max_left .., max_lt (v.box.2.2.1 rfl) (by norm_num)⟩
    exact ⟨_, h, start_future ha ok (valid_cut v h) (le_max_right ..)⟩

end

/-!
## Extend to target stage

Prove the stage-existence predicate is locally constant, on the
half-open interval of stages. We can step between any two stages near
the same standard stage: forward, use a Cauchy strip from just behind
the first stage (`step_strip`) and glue by outflow cones (`Step.glue`).
Backward, simply restrict.
-/

open SmoothBranching.Ultra

section
variable {w : Wing} {A : ℝ} {seed : Seed} {b : Box}

variable [CauchyAPI] [Seeley.Theory]
variable (crit : Criterion 33 w A seed) (v : ValidBox w A b)
include crit v

lemma advance {z : ℝ} (hz : z ∈ stages w b)
    {c d : Hy ℝ} (hc : Near (𝓝 z) c) (hd : Near (𝓝 z) d)
    (src : Ev (c ∈ stages w b)) (dst : Ev (d ∈ stages w b)) :
    Ev (∃ s, Partial w A seed (cut b c) s) →
    Ev (∃ t, Partial w A seed (cut b d) t) := by
  intro ex
  obtain ⟨s, hs⟩ := ev_exists.mp ex
  by_cases cd : Ev (sign w * c ≤ sign w * d)
  case neg =>
    have dc := (ev_not.mpr cd).mono fun h => le_of_not_ge h
    filter_upwards [src, dst, hs, dc] with _ src dst hs dc
    refine ⟨s, smaller hs (valid_cut v dst) ?_⟩
    intro p
    rw [in_cut v.box src, in_cut v.box dst]
    exact fun h => ⟨h.1, h.2.trans dc⟩

  obtain ⟨r, hr⟩ := exists_near (𝓝[>] (0:ℝ))
  let a : Hy ℝ := c - sign w * r
  have ha : Near (𝓝 z) a := by
    simpa using hc.sub ((Near.const (sign w)).mul (hr.mono nhdsWithin_le_nhds))
  have ac : Ev (sign w * a < sign w * c) := by
    filter_upwards [hr.mem self_mem_nhdsWithin] with _ hr
    rw [show a = c - sign w * r from rfl, mul_sub, sub_lt_self_iff, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr (sign_ne _)) hr
  have ba := ((Near.const (sign w)).mul ha).ev (lt_mem_nhds hz.1)
  have pos := zero_lt_one.trans_le crit.large
  have small : Ev (w = .past →
      d / Real.exp (Real.log (2*A)/8) < a / Real.exp (b.lo/8)) := by
    rw [ev_imp, ev_const]
    rintro rfl
    refine (hd.div (.const _) (Real.exp_ne_zero _)).ev_lt
      (ha.div (.const _) (Real.exp_ne_zero _)) ?_
    rw [v.lo, Wing.start]
    have zp := stage_pos v.box hz
    gcongr
    linarith only [pos]
  have step : Ev (Step w A seed b a c d s) := by
    filter_upwards [hs, src, dst, ac, ba, cd, small] with _ hs src dst ac ba cd small
    exact ⟨pos, crit.ok, v, ⟨ba, ac.le.trans src.2⟩, src, dst, ac, cd, small, hs⟩
  filter_upwards [step, step_strip crit v hz ha hd step] with _ g strip
  exact strip.elim fun _ => g.glue

theorem finite_box [GoursatAPI] :
    ∃ s, Partial w A seed b s := by
  have cp : IsPreconnected (stages w b) := by
    cases w
    · rw [past_stages]; exact isPreconnected_Ioc
    · rw [future_stages]; exact isPreconnected_Ico
  have := Subtype.preconnectedSpace cp

  let P (z : stages w b) : Prop := ∃ s, Partial w A seed (cut b z) s
  have h : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    rw [eventually_iff_near]
    intro y hy
    simp only [eq_iff_iff, ev_iff]
    have yn := hy.map_nhds continuous_subtype_val.continuousAt
    exact ⟨advance crit v z.prop yn (.const _) (.of_forall y.prop) (.of_forall z.prop),
      advance crit v z.prop (.const _) yn (.of_forall z.prop) (.of_forall y.prop)⟩
  obtain ⟨x, hx, sol⟩ := start_stage (one_pos.trans_le crit.large) crit.ok v
  exact (IsLocallyConstant.iff_is_const.mp h ⟨x, hx⟩ ⟨_, stop_stage v.box⟩).mp sol

end

section
open Wing
variable {w : Wing} {A : ℝ} {seed : Seed}

/-- Full extension by exhaustion. -/
theorem extend [GoursatAPI] [CauchyAPI] [Seeley.Theory]
    (crit : Criterion 33 w A seed) : ∃ s, Extends w A seed s := by
  have ha := one_pos.trans_le crit.large
  let box (i : Ici (1:ℝ)) := w.grow A i
  have valid (i) : ValidBox w A (box i) := ⟨grow_ok i.property, rfl⟩
  choose s sol using fun i => finite_box crit (valid i)
  have cover (p) (hp : w.domain A p) :
      ∃ i, ∀ᶠ q in 𝓝 p, w.domain A q → (box i).Within w q := by
    obtain ⟨x, h, e⟩ := covers ha hp
    exact ⟨⟨x, h⟩, e⟩
  have overlap {i j} (le : i ≤ j) (p) (hp : (box i).Within w p) :
      s i p.ap = s j p.ap :=
    agree_box ha (sol i) (smaller (sol j) (valid i) (fun _ => grows i.prop le))
      (crit.safe (sol i)) hp
  have agree (i j p) (_ : w.domain A p) (hi : (box i).Within w p) (hj : (box j).Within w p) :
      s i p.ap = s j p.ap := by
    rcases le_total i j with h|h
    · exact overlap h p hi
    · exact (overlap h p hj).symm

  obtain ⟨t, works, equiv, eq⟩ := paste (product_domain w A) (w.uniqueDiff ha)
    (fun i => product_box w (box i)) (fun i => (sol i).works) cover agree
  refine ⟨t, works, equiv, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, e⟩ := cover p hp.1
    have h := e.self_of_nhds hp.1
    exact (eq i p hp.1 h).trans ((sol i).band p h hp)
  · intro p hp base
    obtain ⟨i, e⟩ := cover p hp
    have h := e.self_of_nhds hp
    exact (eq i p hp h).trans ((sol i).foot p h base)

end

end Continue
end

public theorem continuationTheory [AP.GoursatAPI]
    [AP.CauchyAPI] [Seeley.Theory] : ContinuationTheory := by
  exact {
    existence := ⟨33, fun crit => Continue.extend crit⟩
    thin := fun ha ws wt _ _ safe _ =>
      Continue.thin_unique (one_pos.trans_le ha) ws wt safe
  }

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
