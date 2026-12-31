module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Scale
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.CAt.AutoCAt

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Transmission Triple
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair FastNormed FastBox
set_option maxSynthPendingDepth 3
open Euler hiding State
open Hom
attribute [local instance] boxCenter

namespace Normalize

/-! ### Baseline leg -/

/-- (energy H, arm B), spin j. -/
abbrev Params := Pair × ℝ

variable (m : Wedge) (s : Side) (L : Leg)

def arm (p : Params) : W :=
  armCuts.arm s m p.1.1 p.1.2

def armNext (p : Params) : W :=
  armCuts.arm s m
    (p.1.1 * exp (2 * period m)) (p.1.2 * exp ((m.p - 1) * period m))

def start (p : Params) : FullPort :=
  (((0, p.2), 0), 0, (arm m s p).2)

def out (p : Params) : W :=
  m.frame.step s (period m) p.1.1 p.2 (arm m s p)

def fee (p : Params) : Pair :=
  m.frame.fee s (period m) p.1.1 p.2 (arm m s p)

/-- Exchange B and j. -/
def swap (p : Params) : Params :=
  ((p.1.1, p.2), p.1.2)

def includePlane : W →L[ℝ] Port 3 := Port.incl

def mixed (p : Params) : Port 3 :=
  includePlane (rise (fun q => rise (out m s) (swap q)) (swap p))

def rf (H j : ℝ) :=
  radialFee s m.frame.b H j 1 (exp (period m))

/-- Good physical leg input (energy and full-port data, in step units). -/
def Safe (y : ℝ × FullPort) : Prop :=
  L.At m s 1 s (exp (period m)) y.1 y.2 ∧ 0 < s.time (L.time y.1 y.2)

/-- Baseline properties at given parameter values. -/
structure BaseAt (p : Params) : Prop where
  cat_arm : CAt ∞ (arm m s) p
  cat_mixed : CAt ∞ (mixed m s) p
  safe : ∀ᶠ y in 𝓝 (p.1.1, start m s p), Safe m s L y
  axial : p.2 = 0 → L.AxialAt p.1.1 (start m s p)
  port :
    (L.out p.1.1 (start m s p)).2 =
     (0, (armNext m s p).2) + (p.2 * p.1.2) • mixed m s p
  hom : p.1.2 = 0 →
    start m s p = FullPort.plane (p.2, 0) ∧
    L.Planar p.1.1 p.2 0 0 (rf m s p.1.1 p.2)

variable {m s L}

lemma unit_hop {H j} {w} (h : m.frame.StepAt s (period m) H j w) :
    m.frame.On 1 H j w ∧
    m.frame.On (exp (period m)) H j (m.frame.step s (period m) H j w) ∧
    Hop m H (m.frame.slice s 1 H (j, w))
      (m.frame.slice s (exp (period m)) H (j, m.frame.step s (period m) H j w))
      (m.frame.fee s (period m) H j w) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have e : H = H * 1^2 := by rw [one_pow, mul_one]
  have a := h.source h1 e (div_one j).symm
  have b := h.target h1 e (div_one j).symm
  have p := h.hop h1 e (div_one j).symm
  rw [one_mul] at b p
  rw [one_pow, one_mul, m.frame_m] at p
  exact ⟨a, b, p⟩

lemma rise_mixed (m : Wedge) (s : Side) (H B j) :
    (j * B) • mixed m s ((H, B), j) =
      let f := out m s
      includePlane ((f ((H, B), j) - f ((H, B), 0)) - (f ((H, 0), j) - f ((H, 0), 0))) := by
  unfold mixed swap
  rw [← map_smul, mul_smul, rise_mul, smul_sub]
  dsimp only
  rw [rise_mul, rise_mul]

def At (m : Wedge) (s : Side) (p : Params) : Prop :=
  m.frame.StepAt s (period m) p.1.1 p.2 (arm m s p)

section
variable (g : Setup m) (s : Side)
include g

lemma cat_arm : CAt ∞ (arm m s) 0 :=
  (g.cat_arm s).comp (f := Prod.fst) (0 : Params) CAt.id.fst

lemma arm_zero : arm m s 0 = 0 :=
  (g.arm_zero s).self_of_nhds

lemma arm_tends : Tendsto (arm m s) (𝓝 0) (𝓝 0) :=
  arm_zero g s ▸ (cat_arm g s).continuousAt

lemma ev_at : ∀ᶠ p in 𝓝 0, At m s p := by
  have i := tendsto_id (x := 𝓝 (0 : Params))
  have h : Tendsto (fun p : Params => (period m, p.1.1, p.2, arm m s p))
      (𝓝 0) (𝓝 (period m, 0, 0, 0)) :=
    tendsto_const_nhds.prodMk_nhds (i.fst_nhds.fst_nhds.prodMk_nhds
      (i.snd_nhds.prodMk_nhds (arm_tends g s)))
  exact h.eventually (g.radial.regular g.frame s _)

lemma cat_out : CAt ∞ (out m s) 0 ∧ CAt ∞ (fee m s) 0 := by
  have hp : CAt ∞ (fun p : Params => (period m, p.1.1, p.2, arm m s p)) 0 := by
    cd [cat_arm g s]
  have h := (ev_at g s).self_of_nhds
  unfold At at h
  have ho := (AnalyticAt.cAt h.analytic).comp (0 : Params) hp
  have hf := (AnalyticAt.cAt h.fee_analytic).comp (0 : Params) hp
  exact ⟨ho, hf⟩

lemma cat_mixed : CAt ∞ (mixed m s) 0 := by
  have h1 := cat_rise (x := 0) (cat_out g s).1
  have c : CAt ∞ swap 0 := by unfold swap; cd
  have h2 := cat_rise (x := 0) (h1.fun_comp (f := swap) 0 c)
  unfold mixed
  cd [h2, c]
  rfl

/-- Plane step from the arm minus next arm. It vanishes at j=0 by the arm identity
and at B=0 by homography; hence the double rise gives a quotient by jB. -/
lemma out_mixed :
    ∀ᶠ p : Params in 𝓝 0, includePlane (out m s p) =
      (0, (armNext m s p).2) + (p.2 * p.1.2) • mixed m s p := by
  have i := tendsto_id (x := 𝓝 (0 : Params))
  have n : Tendsto (fun p : Params =>
      (p.1.1 * exp (2 * period m), p.1.2 * exp ((m.p - 1) * period m)))
      (𝓝 0) (𝓝 (0, 0)) := by
    have a : Tendsto (fun p : Params => p.1.1) (𝓝 0) (𝓝 0) := i.fst_nhds.fst_nhds
    have b : Tendsto (fun p : Params => p.1.2) (𝓝 0) (𝓝 0) := i.fst_nhds.snd_nhds
    simpa only [zero_mul] using (a.mul_const (exp (2 * period m))).prodMk_nhds
      (b.mul_const (exp ((m.p - 1) * period m)))
  have n' : Tendsto (fun p : Params => (period m, p.1)) (𝓝 0) (𝓝 (period m, 0)) :=
    tendsto_const_nhds.prodMk_nhds i.fst_nhds
  have n'' : Tendsto (fun p : Params => (p.1, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    i.fst_nhds.prodMk_nhds tendsto_const_nhds
  filter_upwards [ev_at g s, n''.eventually (ev_at g s),
    i.fst_nhds.fst_nhds.eventually (g.arm_zero s),
    n.eventually ((g.arm.open_small m).mem_nhds (g.arm.zero g.pos)),
    n'.eventually (g.radial.step_arm g.pos s _)]
    with ⟨⟨H, B⟩, j⟩ h h0 hz hs hn
  let p := ((H, B), j)
  change out m s ((H, B), 0) = armNext m s p at hn
  have hc : (armNext m s p).1 = 0 := g.arm.center_zero s hs
  have hi : includePlane (armNext m s p) = (0, (armNext m s p).2) := by
    exact Prod.ext (Prod.ext hc rfl) rfl
  change arm m s ((H, 0), j) = 0 at hz
  have z : out m s ((H, 0), j) = 0 := by rw [out, hz]; exact h.step_zero
  have z0 : out m s ((H, 0), 0) = 0 := by
    rw [out, show arm m s ((H, 0), 0) = 0 from hz]
    exact h0.step_zero
  dsimp only
  rw [rise_mixed]
  dsimp only
  rw [hn, z, z0, sub_self, sub_zero, map_sub, hi]
  exact (add_sub_cancel ..).symm

lemma ev_planar (ha : L.Around m s 1 s (exp (period m)) 0 0 (rf m s 0 0)) :
    ∀ᶠ p : Params in 𝓝 0,
      L.Planar p.1.1 p.2 (arm m s p) (out m s p) (fee m s p) := by
  have h := (ev_at g s).self_of_nhds
  have ho := (cat_out g s).1.continuousAt.tendsto
  have hf := (cat_out g s).2.continuousAt.tendsto
  rw [show out m s 0 = 0 by rw [out, arm_zero g]; exact h.step_zero] at ho
  rw [show fee m s 0 = rf m s 0 0 by rw [fee, arm_zero g]; exact h.fee_zero] at hf
  have i := tendsto_id (x := 𝓝 (0 : Params))
  have t := i.fst_nhds.fst_nhds.prodMk_nhds (i.snd_nhds.prodMk_nhds
    ((arm_tends g s).prodMk_nhds (ho.prodMk_nhds hf)))
  filter_upwards [ev_at g s, t.eventually ha.nearby] with p hp e
  exact e (unit_hop hp).2.2

/-- Spatial leg through arm data. The plane calculation transfers to space:
the input and output of that planar step match by local uniqueness (`Leg.Around`),
also giving the homographic special case. -/
lemma baseline : ∃ L, ∀ᶠ p in 𝓝 0, BaseAt m s L p := by
  have h0 := g.radial.at_zero g.frame s (period m)
  have hp := unit_hop h0
  have ht := h0.elapsed_pos g.per_pos
  rw [h0.step_zero] at hp
  rw [h0.fee_zero] at hp ht
  obtain ⟨L, ha⟩ := g.leg g.pos hp.1 hp.2.1 hp.2.2
  refine ⟨L, ?_⟩
  have safe : ∀ᶠ y in 𝓝 (0, FullPort.plane (0, 0)), Safe m s L y := ha.every ht
  have axial := ha.axial rfl
    (radialFee_yaw s (.zero g.b_pos zero_lt_one) (.zero g.b_pos (exp_pos _)))
  have i := tendsto_id (x := 𝓝 (0 : Params))
  have t := i.fst_nhds.fst_nhds.prodMk_nhds (arm_tends g s).snd_nhds
  have t' : Tendsto (fun p : Params => (p.1.1, start m s p)) (𝓝 0)
      (𝓝 (0, FullPort.plane (0, 0))) := by
    refine i.fst_nhds.fst_nhds.prodMk_nhds ?_
    exact ((tendsto_const_nhds.prodMk_nhds i.snd_nhds).prodMk_nhds tendsto_const_nhds).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (arm_tends g s).snd_nhds)
  filter_upwards [(cat_arm g s).eventually, (cat_mixed g s).eventually,
    t'.eventually safe.eventually_nhds, t.eventually axial,
    ev_planar g s ha, ev_at g s, out_mixed g s,
    i.fst_nhds.eventually ((g.arm.open_small m).mem_nhds (g.arm.zero g.pos))]
    with p c d safeP axP plan atP mixedP smallP
  have hc : (arm m s p).1 = 0 := g.arm.center_zero s smallP
  have e : start m s p = FullPort.plane (p.2, arm m s p) :=
    (send_zero p.2 _ 0 0).symm.trans (send_plane hc ..)
  refine ⟨c, d, safeP, fun hj => ?_, ?_, fun hb => ?_⟩
  · rw [start, hj]
    exact axP
  · rw [e, plan.port]
    exact mixedP
  · change armCuts.Small m p.1.1 p.1.2 at smallP
    rw [hb] at smallP
    have z : arm m s p = 0 := by rw [arm, hb, g.arm.arm_zero s smallP]
    rw [out, fee, z, atP.step_zero, atP.fee_zero] at plan
    rw [e, z]
    exact ⟨rfl, plan⟩

end

/-! ### Turn on the perturbation -/

variable (m s L)

abbrev Knob := ℝ × Pair × ℝ

def knobs (t : StepInput) : Knob := (t.1, t.2.1, t.2.2.1)

def param (q : Knob) : Params :=
  ((unitH q.2.1, unitB q.2.1), q.2.2*q.1)

/-- j l = η. -/
def lat (q : Knob) : ℝ :=
  q.2.1.1 / q.1

/-- Mixed correction from the baseline leg, normalized by η. -/
def offset (q : Knob) : Port 3 :=
  (q.1 * q.2.1.2) • mixed m s (param q)

/-- We use an extra variable to control perturbation scale. -/
def pulse (y : StepInput × ℝ) : Pulse :=
  let q := knobs y.1
  let p := param q
  (p.2, (arm m s p).2, raw m.frame.b y.1.2.2.2, lat q, y.2)

def push (y : StepInput × ℝ) : ℝ × FullPort :=
  ((param (knobs y.1)).1.1, send (pulse m s y))

def micro (y : StepInput × ℝ) : Port 3 :=
  (L.out (push m s y).1 (push m s y).2).2

def eta (t : StepInput) : ℝ := t.2.1.1 * t.2.2.1

def actual (t : StepInput) : ℝ × FullPort :=
  push m s (t, eta t)

/-- The normalized step. -/
def next (t : StepInput) : State :=
  fromCut m (exp (period m)) (offset m s (knobs t) + rise (micro m s L) (t, eta t))

def Fine (q : Knob) : Prop := BaseAt m s L (param q) ∧ q.1 ≠ 0

structure Regular (t : StepInput) : Prop where
  fine : Fine m s L (knobs t)
  smooth : ContDiffAt ℝ ∞ (next m s L) t
  cont : ContinuousAt (actual m s) t
  safe : Safe m s L (actual m s t)
  tilt_lt : |tilt (pulse m s (t, eta t))| < 1

def step : Step where
  domain := interior {t | Regular m s L t}
  next := next m s L

lemma push_zero (t) : push m s (t, 0) =
    ((param (knobs t)).1.1, start m s (param (knobs t))) :=
  Prod.ext rfl (send_zero ..)

lemma cd_knobs : ContDiff ℝ ∞ knobs := by unfold knobs; cd
lemma cd_param : ContDiff ℝ ∞ param := by unfold param; cd [cd_unitH, cd_unitB]
lemma cd_eta : ContDiff ℝ ∞ eta := by unfold eta; cd

variable {m s L} {q : Knob} {t : StepInput}

lemma regular (h : t ∈ (step m s L).domain) : Regular m s L t :=
  interior_subset (s := {t | Regular m s L t}) h

namespace Fine

lemma cat_offset (h : Fine m s L q) : CAt ∞ (offset m s) q := by
  unfold offset; cd [cd_param, h.1.cat_mixed]

lemma cat_pulse (h : Fine m s L (knobs t)) : CAt ∞ (pulse m s) (t, 0) := by
  unfold pulse lat
  cd [cd_param, cd_knobs, h.1.cat_arm]
  exact h.2

lemma cat_push (h : Fine m s L (knobs t)) : CAt ∞ (push m s) (t, 0) := by
  have hs : CAt ∞ send (pulse m s (t, 0)) := cat_send ..
  unfold push
  cd [cd_param, cd_knobs, h.cat_pulse, hs]

lemma safe (h : Fine m s L (knobs t)) :
    ∀ᶠ y in 𝓝 (push m s (t, 0)), Safe m s L y := by
  rw [push_zero]; exact h.1.safe

lemma cat_micro (h : Fine m s L (knobs t)) : CAt ∞ (micro m s L) (t, 0) := by
  have hp := h.safe.self_of_nhds.1
  have e := (AnalyticAt.cAt hp.analytic).comp (t, 0) h.cat_push
  exact e.snd

lemma cat_next (h : Fine m s L (knobs t)) (z : eta t = 0) :
    CAt ∞ (next m s L) t := by
  have hr := cat_rise h.cat_micro
  unfold next
  cd [hr, cd_knobs, cd_eta, h.cat_offset]
  rw [z]

end Fine

lemma axis_mem (he : ∀ᶠ q in 𝓝 (knobs t), Fine m s L q) (z : eta t = 0) :
    t ∈ (step m s L).domain := by
  have h := he.self_of_nhds
  have hp := h.cat_push
  have hc := h.cat_pulse
  have hs := h.safe
  rw [← z] at hp hc hs
  have ha : CAt ∞ (actual m s) t := by unfold actual; cd [hp, cd_eta]
  have ht : CAt ∞ (fun t => tilt (pulse m s (t, eta t))) t := by cd [cd_tilt, hc, cd_eta]
  have u : |tilt (pulse m s (t, eta t))| < 1 := by
    have v : tilt (pulse m s (t, 0)) = 0 := tilt_zero ..
    rw [z, v, abs_zero]; exact zero_lt_one
  refine mem_interior_iff_mem_nhds.mpr ?_
  change ∀ᶠ t in 𝓝 t, Regular m s L t
  filter_upwards [cd_knobs.continuous.continuousAt.eventually he, (h.cat_next z).ev,
    ha.eventually, ha.continuousAt.eventually hs,
    ht.continuousAt.abs.eventually (gt_mem_nhds u)] with _ g a b c d
  exact ⟨g, a, b.continuousAt, c, d⟩

/-! ### Identification on edges -/

variable (m s L)

/-- Derivative in perturbation scale of full send. -/
def delta (t : StepInput) : FullPort :=
  let w := raw m.frame.b t.2.2.2
  ((0, (lat (knobs t) * Center.area 3 w.1, 0)), w)

/-- Contribution of a state via ordinary port linearization. -/
def kick (q : Knob) : State →L[ℝ] Port 3 :=
  let D := fderiv ℝ (L.out (param q).1.1) (start m s (param q))
  ContinuousLinearMap.snd _ _ _ ∘L D ∘L ContinuousLinearMap.inr .. ∘L raw m.frame.b

lemma kick_apply (q x) :
    kick m s L q x = L.portD (param q).1.1 (start m s (param q)) (raw m.frame.b x) := rfl

lemma push_deriv (t : StepInput) :
    HasDerivAt (fun r => push m s (t, r)) (0, delta m t) 0 := by
  let p := param (knobs t)
  exact (hasDerivAt_const 0 p.1.1).prodMk (hasDerivAt_send p.2 (arm m s p).2
    (raw m.frame.b t.2.2.2) (lat (knobs t)))

variable {m s L}

namespace Fine
variable (h : Fine m s L (knobs t))
include h

lemma micro_deriv :
    HasDerivAt (fun r => micro m s L (t, r)) (rise (micro m s L) (t, 0)) 0 :=
  rise_deriv (h.cat_micro.contDiffAt.differentiableAt (by simp))

lemma rise_delta :
    rise (micro m s L) (t, 0) =
      (fderiv ℝ (L.out (param (knobs t)).1.1) (start m s (param (knobs t))) (delta m t)).2 := by
  let p := param (knobs t)
  have hf : HasDerivAt (fun r => (push m s (t, r)).2) (delta m t) 0 := (push_deriv m s t).snd
  have ha := h.1.safe.self_of_nhds.1.analytic.differentiableAt
  have hd : DifferentiableAt ℝ (L.out p.1.1) (start m s p) :=
    ha.comp (f := fun z => (p.1.1, z)) _ ((differentiableAt_const _).prodMk differentiableAt_id)
  have e : (push m s (t, 0)).2 = start m s p := by rw [push_zero]
  have hD := hd.hasFDerivAt
  rw [← e] at hD
  have dd := hD.comp_hasDerivAt (f := fun r => (push m s (t, r)).2) 0 hf
  have hd' := dd.snd
  rw [e] at hd'
  exact h.micro_deriv.unique hd'

/-- On an edge the latitude variation either vanishes (inner)
or does not contribute (outer). -/
lemma rise_kick (z : lat (knobs t) = 0 ∨ (param (knobs t)).2 = 0) :
    rise (micro m s L) (t, 0) = kick m s L (knobs t) t.2.2.2 := by
  rw [h.rise_delta, kick_apply]
  rcases z with z|z
  · simp only [delta, z, zero_mul]
    rfl
  · exact (h.1.axial z).dlat _ _

end Fine

lemma offset_zero (m s) (h : q.2.1.2 = 0) :
    offset m s q = 0 := by rw [offset, h, mul_zero, zero_smul]

lemma flip_incl (x : W) :
    Port.equator 3 (includePlane x) = includePlane x :=
  Prod.ext (Prod.ext rfl (neg_zero)) rfl

lemma flip_offset (m s q) :
    Port.equator 3 (offset m s q) = offset m s q := by
  rw [offset, mixed, map_smul, flip_incl]

variable {u v : ℝ} {a : Pair}

lemma eta_edge (u) (he : a = 0 ∨ v = 0) (x) : eta (u, a, v, x) = 0 := by
  rcases he with rfl|rfl
  · exact zero_mul _
  · exact mul_zero _

lemma edge_param (u) (he : a = 0 ∨ v = 0) :
    lat (u, a, v) = 0 ∨ (param (u, a, v)).2 = 0 := by
  rcases he with rfl|rfl
  · exact .inl (zero_div _)
  · exact .inr (zero_mul _)

lemma axis (hf : ∀ᶠ q in 𝓝 (u, a, v), Fine m s L q) (he : a = 0 ∨ v = 0) :
    (step m s L).Axis u a v := by
  let q := (u, a, v)
  have h : Fine m s L q := hf.self_of_nhds
  let K := kick m s L q
  let D := fromCut m (exp (period m))
  have f (x) : (step m s L).run u a v x = D (offset m s q + K x) := by
    change next m s L _ = _
    rw [next, eta_edge u he, Fine.rise_kick (t := (_, _, _, x)) h (edge_param u he)]
    rfl
  constructor
  · exact fun x => axis_mem hf (eta_edge u he x)
  · rw [funext f]
    exact (mixes_clm D).comp (mixes_affine _ K)
  · intro ha
    rw [f, map_zero, add_zero, offset_zero m s ha, map_zero]
  · intro hv x
    have z : (param q).2 = 0 := by change v * u = 0; rw [hv, zero_mul]
    have e : K (stateFlip x) = Port.equator 3 (K x) := by
      unfold K
      rw [kick_apply, kick_apply, raw_flip, (h.1.axial z).equiv]
    rw [f, f]
    unfold D
    rw [← fromCut_flip, map_add (Port.equator 3), flip_offset, e]

/-- Exact linear transport on an edge without arm offset. -/
lemma test (g : Setup m) (hf : Fine m s L (u, a, v)) (he : a = 0 ∨ v = 0) (hz : a.2 = 0) :
    (step m s L).Test m s u a v := by
  intro P C r r' D x
  let t := (u, a, v, x)
  have h : Fine m s L (knobs t) := hf
  have z : (param (knobs t)).1.2 = 0 := by change a.1*a.2 = 0; rw [hz, mul_zero]
  obtain ⟨h0, hp⟩ := h.1.hom z
  have e := push_zero m s t
  rw [h0] at e
  have hd := push_deriv m s t
  have hy := hd.continuousAt.eventually h.safe
  have tr := Leg.transfer (f := fun r => push m s (t, r))
    g.space g.frame C D hp e (hy.mono fun _ h => h.1) hd h.micro_deriv
  have b : (delta m t).2 = raw m.frame.b x := rfl
  dsimp only at tr
  rw [sqrt_one, one_smul, b, normalized_raw g.b_pos.ne'] at tr
  change Transfer _ _ _ _ _ x (next m s L t)
  rw [next, eta_edge u he, offset_zero m s hz, zero_add]
  exact tr

lemma good (g : Setup m) (hf : ∀ᶠ q in 𝓝 (1, 0, 0), Fine m s L q) :
    (step m s L).Good where
  isOpen := isOpen_interior
  smooth _ h := (regular h).smooth
  axes := hf.eventually_nhds.mono fun _ h he => axis h he
  corner := by
    refine ⟨saddle s 1 m.frame.k₁, μ m.frame.k₁ * period m, mul_pos (μ_pos g.k₁) g.per_pos, ?_⟩
    have i : ContinuousAt (fun u : ℝ => ((u, 0, 0) : Knob)) 1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [i.eventually hf] with u h x
    have T := test g h (.inl rfl) rfl
    unfold Step.Test at T
    rw [unitH_zero, zero_mul] at T
    have H := T _ (Track.line_complete s g.b_pos zero_lt_one) _ _
      (Track.line_span s g.b_pos zero_lt_one (one_mul _).symm) x
    rw [← neg_mul]
    exact Transfer.radial g.k₁ g.k₂ (freq_mul_period g.nu) H

/-! ### Physical realization -/

lemma base_out (h : Fine m s L (knobs t)) :
    micro m s L (t, 0) =
      (0, (armNext m s (param (knobs t))).2) + eta t • offset m s (knobs t) := by
  rw [micro, push_zero]
  dsimp only
  have e :
      (param (knobs t)).2 * (param (knobs t)).1.2 =
      eta t * ((knobs t).1 * (knobs t).2.1.2) := by
    dsimp only [param, knobs, unitB, eta]; ring
  rw [h.1.port, offset, smul_smul, e]

lemma actual_out (g : Setup m) (h : Fine m s L (knobs t)) :
    (L.out (actual m s t).1 (actual m s t).2).2 =
      (0, (armNext m s (param (knobs t))).2) +
      eta t • toCut m (exp (period m)) (next m s L t) := by
  change micro m s L (t, eta t) = _
  rw [next, g.to_from (exp_pos _), smul_add, rise_mul, ← add_assoc, ← base_out h, add_sub_cancel]

lemma physical (g : Setup m) (s : Side) (L : Leg) :
    ∃ fee, (step m s L).Physical m s fee := by
  refine ⟨fun ρ t => L.fee ρ (actual m s t).1 (actual m s t).2, ?_⟩
  intro ρ σ u c x hρ hσ t ht
  have h := regular ht
  have hp := h.safe.1
  refine ⟨?_, Leg.fee_sign h.safe.2 hρ, ?_⟩
  · exact (hp.fee_cont ρ).comp (f := actual m s) h.cont
  let p := param (knobs t)
  let j := σ/ρ*u
  let l := √ρ/u
  let a := (arm m s p).2
  let w := raw m.frame.b x
  have hu : u ≠ 0 := h.fine.2
  have hj : j ≠ 0 := mul_ne_zero (div_ne_zero hσ.ne' hρ.ne') hu
  have et : eta t = √ρ * (σ/ρ) := rfl
  have he : 1 * eta t = j*l := by
    rw [one_mul, et]
    unfold j l
    rw [mul_assoc, mul_div_cancel₀ _ hu, mul_comm]
  obtain ⟨hr, hs⟩ := send_red (a := a) (w := w) hj he h.tilt_lt
  have hh := hp.hop hρ (unitH_outer m hρ c) hr hs
  have ej : ρ * j = σ * u := by unfold j; est [hρ]
  rw [actual_out g h.fine, ej, mul_one] at hh
  have e : σ * (√ρ)⁻¹ = eta t := by rw [et]; est [hρ]
  rw [site, site, armBase_outer m hρ, armBase_next m hρ, toCut_mul m hρ,
    toCut_apply m ρ, smul_smul, smul_smul, e]
  exact hh

end Normalize

open Normalize

/-- The normalized step for each half of the Euler bridge. -/
public theorem Setup.step {m} (g : Setup m) (s : Side) : ∃ F, Step.Works m s F := by
  obtain ⟨L, hL⟩ := baseline g s
  have h : Tendsto param (𝓝 (1, 0, 0)) (𝓝 0) := by
    have z : param (1, 0, 0) = 0 := Prod.ext (Prod.ext unitH_zero unitB_zero) (zero_mul _)
    rw [← z]
    exact cd_param.continuous.continuousAt
  have hf : ∀ᶠ q in 𝓝 (1, 0, 0), Fine m s L q :=
    (h.eventually hL).and (continuousAt_fst.eventually_ne one_ne_zero)
  exact ⟨_, good g hf, physical g s L, hf.mono fun _ h => test g h⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
