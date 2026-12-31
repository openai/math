module

import Mathlib.Analysis.Calculus.Taylor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.StrongAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigNStrongTests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Lasso.RigNHingeAbel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Parameter control in the strong rig

A game produces a family of acts. This file covers

* basic estimates for these acts;
* continuity results needed in solution and marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Code Bichar Set Filter
open Hb hiding Phase
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
sb_fix_matrix

open Ultra

/-- Family of acts in a game. -/
def Game.act (G : Game) (s : Tune) (k : Seed) (M : ℝ) (x : Desk) : Act :=
  ⟨G.card x, s, k, G.dial x, M, G.index⟩

namespace Act

/-- Large shims and small jet tolerances are compatible. -/
private theorem large_shim {s : Hy Tune} (h : Tempo s) (N : ℝ) :
    Ev (N + 1 / s.b ^ 3 ≤ 1 / s.b ^ 5) := by
  ugrow [h.b_pos, h.b_small]

private theorem cheap {s : Hy Tune} (h : Tempo s) (C : ℝ) :
    Ev (C * s.b ^ 900000 ≤ min (s.ε ^ 100) (s.b ^ 500000)) := by
  have u : Ev (C * s.b ^ 900000 ≤ s.ε ^ 100) := by ugrow [h.ε_same, h.ε_pos, h.bend]
  have v : Ev (C * s.b ^ 900000 ≤ s.b ^ 500000) := by ugrow [h.b_small, h.b_pos]
  exact (u.and v).mono fun p => le_min p.1 p.2

private theorem shim_face {x y N b : ℝ} (hx : |x| = 1) (hy : |y - x / b^5| ≤ 1 / b^3)
    (h : N + 1 / b^3 ≤ 1 / b^5) : N ≤ x * y := by
  rcases (abs_eq zero_le_one).mp hx with hx | hx <;>
    rw [hx, div_eq_mul_inv] at hy <;> rw [hx] <;> simp only [div_eq_mul_inv] at h hy <;>
    linarith only [(abs_le.mp hy).1, (abs_le.mp hy).2, h]

end Act

theorem Game.basic {M : ℝ} {k : Seed} (hM : 1 ≤ M) (hk : k.Good)
    {G : Hy Game} {P : Hy Profile} {s : Hy Tune} (h : Tempo s)
    (hg : Ev (G.Play s P M k.β k.τ))
    {x : Hy Desk} (hx : Ev (x ∈ G.T))
    (hp : Player.Style (G.card x).p s M (G.card x).g) :
    Ev ((G.act s k M x).Basic ∧ (G.act s k M x).Sounds P) := by
  obtain ⟨C, -, hC⟩ := quiet_of_jet M hM
  have hδ : Ev (s.b ^ 900000 ≤ M⁻¹ / 2) := by ugrow [h.b_small, hM]
  have hw : Ev (k.R < s.b⁻¹) := by ugrow [h.b_small, h.b_pos]
  have hb : Ev (s.b⁻¹ < s.box) := by
    unfold Tune.box; ugrow [h.b_small, h.b_pos]
  have ha : Ev (s.a < 1/4) := by ugrow [h.cavity]
  have he : Ev (s.ε ≤ k.σ / 10 ∧ s.ε ≤ 1/1000) := by ugrow [h.ε_small, hk.σ_pos]
  filter_upwards [h.good, hg, hx, hp.gain, hδ, hw, hb, ha, he, Act.cheap h C,
      Act.large_shim h (1 + M * k.R + k.R)]
    with i hs hg hx gain hδ hw hb ha he cheap large
  have hr := hg.ready x hx
  have hsounds : (G.act s k M x).Sounds P := hg.pulses x hx
  refine ⟨⟨hs, hr, hk, hg.cube hx, ?_, ?_, hM, ha, le_min he.1 he.2, hw, hb, fun ht => gain _ ht,
    ?_, ?_⟩, hsounds⟩
  · exact fun ht h y => (hg.player.coord ht x hx h y).contDiffAt
  · exact fun ht h y => (hg.player.space ht x hx h y).contDiffAt
  · intro t q ht hq
    exact (hC _ _ _ _ (hr.player.cd_E ht hq) (gain t ht) hδ (hr.player.jet ht hq)).mono cheap
  · exact fun ht h => Act.shim_face h (hsounds.delay ht) large

namespace Act

/-- Convergence of the data needed across solutions, at fixed tune and seed. -/
structure Tends {ι : Type*} (l : Filter ι) (F : ι → Act) (a : Act) : Prop where
  fine : a.Fine
  s (i : ι) : (F i).s = a.s
  k (i : ι) : (F i).k = a.k
  index (i : ι) : (F i).index = a.index
  d : Tendsto (fun i => (F i).d) l (𝓝 a.d)
  z {t} : a.s.Post t → Tendsto (fun i => (F i).p.z t) l (𝓝 (a.p.z t))
  seat {e} : e ∈ a.s.c.links → Tendsto (fun i => (F i).seat e) l (𝓝 (a.seat e))
  want {b} : b ∈ a.s.c.arms → Tendsto (fun i => (F i).want b) l (𝓝 (a.want b))
  target {b} : b ∈ a.s.c.gates → Tendsto (fun i => (F i).target b) l (𝓝 (a.target b))
  coord {t} : a.s.Leg t → ∀ h y, TendsCAt 6 l (fun i => ((F i).p.cut t h).coord)
    (a.p.cut t h).coord y
  space {t} : a.s.Leg t → ∀ h y, TendsCAt 6 l (fun i => ((F i).p.cut t h).space)
    (a.p.cut t h).space y
  E {t q} : a.s.Leg t → ‖q‖ ≤ a.s.box → TendsCAt 6 l (fun i => (F i).p.E t) (a.p.E t) q
  metric : TendsCOn 12 l (fun i => (F i).g) a.g Player.arena

namespace Tends

variable {ι : Type*} {l : Filter ι} {F : ι → Act} {a : Act} {t : Tick} (h : Tends l F a)
include h

theorem mono {l' : Filter ι} (hl : l' ≤ l) : Tends l' F a :=
  let he := tendsto_id'.mpr hl
  ⟨h.fine, h.s, h.k, h.index, h.d.mono_left hl, fun ht => (h.z ht).mono_left hl,
    fun hb => (h.seat hb).mono_left hl, fun hb => (h.want hb).mono_left hl,
    fun hb => (h.target hb).mono_left hl,
    fun ht e y => (h.coord ht e y).reindex he, fun ht e y => (h.space ht e y).reindex he,
    fun ht hq => (h.E ht hq).reindex he, fun y hy => (h.metric y hy).reindex he⟩

theorem stamp (ht : a.s.Post t) :
    Tendsto (fun i => (F i).p.stamp t) l (𝓝 (a.p.stamp t)) :=
  tendsto_pi_nhds.mp (h.z ht) _

theorem strings : Strings.Tends a.s.box l (fun i => (F i).X) a.X := by
  classical
  refine ⟨h.fine.clean, fun i => congrArg Tune.toScore (h.s i), fun i => congrArg Tune.ε (h.s i),
    h.k, h.d, h.E, ?_⟩
  intro t _ p
  change TendsCAt 6 l (fun i => (F i).jump t) (a.jump t) p
  simp only [Act.jump, Act.lo, Act.hi, h.s]
  split
  next ht =>
    exact ((h.space (h.fine.lo_leg ht) _ p).andThen
      (h.coord (h.fine.hi_leg ht) _ _)).fst
  exact tendsCAt_id.fst

end Tends
end Act

theorem Game.Play.tends {G : Game} {s : Tune} {P : Profile} {M β τ : ℝ}
    (h : G.Play s P M β τ) {k : Seed} {x : Desk} (hx : x ∈ G.T)
    (hf : (G.act s k M x).Fine) :
    Act.Tends (𝓝[G.T] x) (G.act s k M) (G.act s k M x) :=
  ⟨hf, fun _ => rfl, fun _ => rfl, fun _ => rfl, h.continuous x hx,
   fun ht => (Vertex.continuous_x.tendsto _).comp (h.player.v ht x hx),
   fun he => h.seat _ he x hx, fun hb => h.want _ hb x hx, fun hb => h.gate _ hb x hx,
   fun ht => h.player.coord ht x hx, fun ht => h.player.space ht x hx,
   fun ht hq => h.player.E ht hq x hx, h.player.metric x hx⟩

namespace Act

variable (a : Act)

def time (w : Cord) : ℝ := a.toScorecard.time a.s w

def ask (b : Arm) : Phase := a.toScorecard.ask a.s b

def aim (b : Arm) : Hb.Phase := a.toScorecard.aim a.s b

def pitch (b : Arm) : ℝ := a.toScorecard.pitch a.s b

def unit : ℝ := a.s.r * a.s.L

/-- Normalized gate pitch. -/
def rate (b : Arm) : ℝ := a.toScorecard.budgeted a.s b

/-- The end of the cord at the gate, in cut coordinates. -/
def net (b : Arm) : Hb.Phase :=
  match b.gateSide with
  | .past => a.X.right (a.s.armLeg b 0)
  | .future => a.X.left (a.s.armLeg b 0)

def turn (b : Arm) : V 2 := (a.aim b).2 - (a.net b).2

variable {a} {b : Arm}

namespace Fine

variable (h : a.Fine)
include h

theorem unit_pos : 0 < a.unit := mul_pos h.tune.r_pos h.tune.L_pos

theorem rate_pos (hb : b ∈ a.s.c.arms) : 0 < a.rate b :=
  (inv_pos.mpr (zero_lt_one.trans_le h.M)).trans_le (h.card.frequency _ hb).1

theorem pitch_pos (hb : b ∈ a.s.c.arms) : 0 < a.pitch b :=
  (div_pos_iff_of_pos_right h.unit_pos).mp (h.rate_pos hb)

theorem aim_pos (hb : b ∈ a.s.c.arms) : (a.aim b).1 = 0 := by
  have e := h.player.center (h.score.armLeg_leg hb 0) b.gateSide
  rw [Score.armLeg_tip] at e
  exact e

theorem turn_out (hb : b ∈ a.s.c.arms) (i : Fin 2) :
    Out ((Key.turn b i).read a.d) (a.turn b i) := by
  refine h.card.turns _ hb (a.net b).2 ?_ _
  have q := h.quiet (h.score.armLeg_leg hb 0) (h.chord_box (a.s.armLeg b 0)).le
  apply le_trans (b := a.buzz) _ (min_le_right ..)
  unfold net
  cases b.gateSide with
  | past => exact q.land_small
  | future => exact q.launch_small

theorem net_eq (hb : b ∈ a.s.c.arms) (ho : a.X.offset (a.s.armLeg b 0) = 0)
    (ht : a.turn b = 0) : a.net b = a.aim b := by
  refine Prod.ext ?_ (sub_eq_zero.mp ht).symm
  rw [h.aim_pos hb]
  have hn := a.s.not_corner_gate b 0
  cases b with
  | into u => exact (a.X.right_pos ho).trans (a.X.note_zero hn)
  | away g => exact h.good.after_zero hn

end Fine

namespace Tends

variable {ι : Type*} {l : Filter ι} {F : ι → Act} {t : Tick} (h : Tends l F a)
include h

theorem net (hb : b ∈ a.s.c.arms) :
    Tendsto (fun i => (F i).net b) l (𝓝 (a.net b)) := by
  have ht := h.fine.score.armLeg_leg hb 0
  simp only [Act.net, h.s]
  cases b.gateSide with
  | past => exact h.strings.right ht
  | future => exact h.strings.left ht

theorem cut (ht : a.s.Leg t) (e : Half) (x : V 3) :
    Cut.Tends ((5 : ℕ∞ω) + 1) l (fun i (_ : ℝ) => (F i).p.cut t e) (fun _ => a.p.cut t e) 0 x :=
  ⟨tendsCAt_id.snd.andThen (h.coord ht e _), tendsCAt_id.snd.andThen (h.space ht e _)⟩

theorem ask (hb : b ∈ a.s.c.arms) :
    Tendsto (fun i => (F i).ask b) l (𝓝 (a.ask b)) := by
  simp only [Act.ask, Scorecard.ask, h.s]
  refine Tendsto.prodMk_nhds ?_ (h.want hb)
  exact tendsto_pi_nhds.mpr fun _ =>
    tendsto_pi_nhds.mp (h.z (h.fine.score.gate_post hb 0)) _

theorem pitch (hb : b ∈ a.s.c.arms) :
    Tendsto (fun i => (F i).pitch b) l (𝓝 (a.pitch b)) := by
  change Tendsto (fun i => ((F i).p.cut ((F i).s.armLeg b 0) b.gateSide).omega ((F i).ask b)) _ _
  simp only [h.s]
  have hc := (h.cut (h.fine.score.armLeg_leg hb 0) b.gateSide (a.ask b).1).omega (e := a.ask b)
  have ht := hc.tendsto_apply ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (h.ask hb))
  exact ht

theorem aim (hb : b ∈ a.s.c.arms) :
    Tendsto (fun i => (F i).aim b) l (𝓝 (a.aim b)) := by
  change Tendsto (fun i => ((F i).p.cut ((F i).s.armLeg b 0) b.gateSide).chart ((F i).ask b)) _ _
  simp only [h.s]
  have hc := (h.cut (h.fine.score.armLeg_leg hb 0) b.gateSide (a.ask b).1).chart
    (e := a.ask b) (h.fine.pitch_pos hb).ne'
  have ht := hc.tendsto_apply ((tendsto_const_nhds (x := (0:ℝ))).prodMk_nhds (h.ask hb))
  exact ht

theorem unit : Tendsto (fun i => (F i).unit) l (𝓝 a.unit) := by
  simp only [Act.unit, h.s]
  exact tendsto_const_nhds

theorem rate (hb : b ∈ a.s.c.arms) :
    Tendsto (fun i => (F i).rate b) l (𝓝 (a.rate b)) :=
  (h.pitch hb).div h.unit h.fine.unit_pos.ne'

theorem turn (hb : b ∈ a.s.c.arms) :
    Tendsto (fun i => (F i).turn b) l (𝓝 (a.turn b)) :=
  (h.aim hb).snd_nhds.sub (h.net hb).snd_nhds

theorem time {w : Cord} (hw : w ∈ a.s.c.cords) :
    Tendsto (fun i => (F i).time w) l (𝓝 (a.time w)) := by
  cases w with
  | link => exact h.seat (a.s.c.link_mem_cords.mp hw)
  | arm =>
    simp only [Act.time, Scorecard.time, h.s]
    exact h.stamp (h.fine.score.gate_post (a.s.c.arm_mem_cords.mp hw) _)

end Tends
end Act

/-! ## Banks, speeds and pitches -/

/-- Act with tuned cycles and their spindles. -/
structure Show extends Act where
  K : ℝ
  κ : ℝ
  Y : Node → Spindle

namespace Show

variable (a : Show)

/-- Scalar recurrence solved and the spindles controlled. -/
structure Ready : Prop extends a.Fine where
  K_lower : 8 ≤ a.K
  K_upper : a.K ≤ a.s.b⁻¹
  K_tilt : a.K * a.κ ≤ 1 / 10
  K_gain : a.K ^ 2 * a.s.ε ≤ 1
  cycles {j} : j ∈ a.s.c.nodes → a.X.InTune j
  spindle {j : Node} : j ∈ a.s.c.nodes → (a.Y j).Good a.X j a.K a.κ
  verdict {j} : j ∈ a.s.c.nodes → a.X.Verdict a.s.box j

variable (j : Node)

def density (e : End) : ℝ := Lasso.density (a.Y j).f e (a.X.key e)

/-- Phase speed to use for reading the sockets at this bridge. -/
def speed : ℝ := a.unit / (a.s.P * a.density j .stable)

variable (x : Socket)

/-- Leg data at a socket. At the base point p=(key, x), these yield the reply;
also needed as a function of p to differentiate. -/
def edge : Pos → Ends :=
  (a.Y (x.bridge a.s.c)).bank x.side (a.s.neckIndex x 0)

/-- State in shared cut at socket. -/
def socket : Hb.Phase :=
  (a.Y (x.bridge a.s.c)).dock a.X (x.bridge a.s.c) x.side
    (a.s.neckIndex x 0) (a.X.pick x)

/-- Derivative of the socket longitudinal position in the label direction,
holding the transverse coordinate constant. -/
def wind : ℝ :=
  dw ((a.Y (x.bridge a.s.c)).w a.X (x.bridge a.s.c) x.side (a.s.neckIndex x 0))
    (a.X.pick x)

/-- Normalized frequency bid in socket cut. -/
def bid : ℝ :=
  a.density (x.bridge a.s.c) x.side / a.density (x.bridge a.s.c) .stable / a.wind x

/-- Normalized frequency bids at both ends of a cord. -/
def offer (e : End) : Cord → ℝ
  | .arm b => if b.side = e then a.bid (.arm b) else a.rate b
  | .link l => a.bid (.link l e)

/-- The exact frequency test uses log(right) - log(left) + total;
each longitudinal derivative times the next frequency equals the current
frequency. -/
def reply : Reply where
  socket := a.socket
  adjust w := Real.log (a.offer .stable w) - Real.log (a.offer .unstable w)
  place := a.target
  turn := a.turn

structure Done : Prop extends a.Ready where
  solved : a.X.Done a.reply

theorem offer_bid : a.offer x.side x.cord = a.bid x := by
  cases x
  · simp [offer]
  · rfl

variable {a j x}

namespace Ready

variable (h : a.Ready)
include h

theorem K_pos : 0 < a.K := by linarith only [h.K_lower]

theorem K_box : a.K < a.s.box := h.K_upper.trans_lt h.box

theorem lasso (hj : j ∈ a.s.c.nodes) : Lasso.Good a.K a.X.span (a.Y j).f := by
  have hy := h.spindle hj
  refine ⟨by linarith [h.K_lower], h.good.span_pos, ⟨hy.strict.injective, hy.onto⟩,
    hy.zero, hy.linear, fun _ ht => hy.cd_f ht, fun _ ht => le_trans ?_ (hy.slope ht).1, ?_⟩
  · rw [inv_eq_one_div, div_le_iff₀ h.K_pos]; linarith only [h.K_lower]
  · intro t ht
    have hb := hy.bulge ht
    rw [Spindle.curvature, mem_Icc, one_div, le_neg, neg_le] at hb
    exact ⟨hb.2, hb.1⟩

theorem label (e : End) : signed e (a.X.key e) ∈ Ioo 0 a.X.span := by
  cases e <;> simp [Strings.key, signed, Strings.span, h.good.height_pos]

/-- Longitudinal loss by Taylor. -/
theorem sag (hj : j ∈ a.s.c.nodes) {t} (ht : |t| ≤ a.X.span) :
    ∃ z : ℝ, |z| ≤ a.X.span ∧ t - (a.Y j).f t = (a.Y j).curvature z * (|t| ^ 2 / 2) := by
  have hy := h.spindle hj
  rcases eq_or_ne 0 t with h0 | hne
  · exact ⟨_, ht, by simp [← h0, hy.zero]⟩
  have hs {z : ℝ} (hz : z ∈ uIcc 0 t) : |z| ≤ a.X.span :=
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp h.good.zero_small) (abs_le.mp ht) hz)
  have hd := ((hy.cd_f h.good.zero_small).differentiableAt
      (by decide)).hasDerivAt.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_uIcc hne) _ left_mem_uIcc)
  obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := (a.Y j).f) (n := 1) hne (fun _ hz => (hy.cd_f (hs hz)).contDiffWithinAt)
  refine ⟨z, hs (Ioo_subset_Icc_self hz), ?_⟩
  rw [taylorWithinEval_succ _ 0, iteratedDerivWithin_one, hd, hy.linear,
    iteratedDeriv_succ, iteratedDeriv_one] at he
  norm_num [hy.zero] at he
  rw [sq_abs, Spindle.curvature]
  linarith only [he]

theorem socket_node (hx : x ∈ a.s.c.sockets) : x.bridge a.s.c ∈ a.s.c.nodes :=
  h.score.valid.socket_bridge hx

theorem wind (hx : x ∈ a.s.c.sockets) : a.wind x ∈ Icc (9/10) (11/10) :=
  ((h.spindle (h.socket_node hx)).bounds _ _
    (mem_of_mem_nhds (h.good.pick_mem x))).dw

theorem wind_pos (hx : x ∈ a.s.c.sockets) : 0 < a.wind x :=
  (show (0:ℝ) < 9/10 by norm_num).trans_le (h.wind hx).1

variable [Lasso.API]

theorem positive (hj : j ∈ a.s.c.nodes) (e : End) : 0 < a.density j e :=
  (Lasso.API.density_bound (h.lasso hj) (h.label e)).1

theorem speed_pos (hj : j ∈ a.s.c.nodes) : 0 < a.speed j :=
  div_pos h.unit_pos (mul_pos h.tune.P_pos (h.positive hj _))

theorem bid_pos (hx : x ∈ a.s.c.sockets) : 0 < a.bid x :=
  div_pos (div_pos (h.positive (h.socket_node hx) _) (h.positive (h.socket_node hx) _))
    (h.wind_pos hx)

private theorem log_density (hj : j ∈ a.s.c.nodes) (e : End) :
    ∃ c : ℝ, 1 / a.K ≤ c ∧ |c - (a.Y j).curvature 0| ≤ a.κ ∧
      |Real.log (a.density j e) + Real.log c + Real.log (a.X.height ^ 2 / 2)| ≤ 1 := by
  obtain ⟨z, hz, he⟩ := h.sag hj (h.good.key_small e).le
  rw [h.good.key_abs] at he
  have hc := (h.spindle hj).bulge hz
  refine ⟨_, hc.1, (h.spindle hj).close hz, ?_⟩
  have hh : 0 < a.X.height ^ 2 / 2 := by have := h.good.height_pos; positivity
  have hc' := lt_of_lt_of_le (one_div_pos.mpr h.K_pos) hc.1
  rw [add_assoc, ← Real.log_mul hc'.ne' hh.ne',
    ← Real.log_mul (h.positive hj e).ne' (mul_pos hc' hh).ne', ← he]
  apply (Lasso.API.density_bound (h.lasso hj) (h.label e)).2.trans
  rw [h.good.key_abs]
  apply le_trans _ h.K_gain
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left h.ε_pos.le h.seed.h_lt.le) (sq_nonneg _)

omit h [Lasso.API] in
private theorem log_half {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : x ≤ 2 * y) :
    Real.log x - Real.log y ≤ 1 := by
  rw [← Real.log_div hx.ne' hy.ne']
  linarith only [Real.log_le_sub_one_of_pos (div_pos hx hy), (div_le_iff₀ hy).mpr he]

private theorem log_ratio (hj : j ∈ a.s.c.nodes) (e e' : End) :
    Real.log (a.density j e) - Real.log (a.density j e') ≤ 3 := by
  obtain ⟨c, hc, hcc, hlog⟩ := h.log_density hj e
  obtain ⟨c', hc', hcc', hlog'⟩ := h.log_density hj e'
  have hk : 2 * a.κ ≤ 1 / a.K := by rw [le_div_iff₀ h.K_pos]; linarith only [h.K_tilt]
  have hl := log_half ((one_div_pos.mpr h.K_pos).trans_le hc')
    ((one_div_pos.mpr h.K_pos).trans_le hc)
    (by linarith only [(abs_le.mp hcc).1, (abs_le.mp hcc').2, hk, hc])
  linarith only [hl, (abs_le.mp hlog).2, (abs_le.mp hlog').1]

theorem bid_log (hx : x ∈ a.s.c.sockets) : |Real.log (a.bid x)| ≤ 4 := by
  have hj := h.socket_node hx
  have h₁ := h.positive hj x.side
  have h₂ := h.positive hj .stable
  have hw := h.wind hx
  have hp := h.wind_pos hx
  have hup := log_half hp zero_lt_one (by linarith only [hw.2])
  have hlow := log_half zero_lt_one hp (by linarith only [hw.1])
  rw [Real.log_one] at hup hlow
  rw [bid, Real.log_div (div_pos h₁ h₂).ne' hp.ne', Real.log_div h₁.ne' h₂.ne', abs_le]
  constructor
  · linarith only [h.log_ratio hj .stable x.side, hup]
  · linarith only [h.log_ratio hj x.side .stable, hlow]

theorem offer {w : Cord} (hw : w ∈ a.s.c.cords) (e : End) :
    0 < a.offer e w ∧ |Real.log (a.offer e w)| ≤ a.M + 10 := by
  have hs (x : Socket) (hx : x.cord = w) :
      0 < a.bid x ∧ |Real.log (a.bid x)| ≤ a.M + 10 := by
    have hx := a.s.c.mem_sockets.mpr (hx.symm ▸ hw)
    exact ⟨h.bid_pos hx, (h.bid_log hx).trans (by linarith only [h.M])⟩
  cases w with
  | link l => exact hs (.link l e) rfl
  | arm b =>
    rw [Show.offer]
    split
    · exact hs _ rfl
    have hb := a.s.c.arm_mem_cords.mp hw
    have hz : a.rate b ∈ Icc a.M⁻¹ a.M := h.card.frequency _ hb
    have hp := h.rate_pos hb
    have hi := Real.log_le_log (inv_pos.mpr (zero_lt_one.trans_le h.M)) hz.1
    rw [Real.log_inv] at hi
    refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hi, Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h.M)]
    · linarith only [Real.log_le_sub_one_of_pos hp, hz.2]

section
omit [Lasso.API]

theorem near (hx : x ∈ a.s.c.sockets) :
    a.X.NearLip x (a.reply.socket x).1.1 :=
  Strings.nearLip_dock h.good x (h.spindle (h.socket_node hx))

theorem edge_bounds (hx : x ∈ a.s.c.sockets) {p : Pos} (hp : p ∈ a.X.patch) :
    (a.Y (x.bridge a.s.c)).Bounds a.X (x.bridge a.s.c) a.K a.κ x.side
      (a.s.neckIndex x 0) p :=
  (h.spindle (h.socket_node hx)).bounds _ _ hp

theorem edge_box (hx : x ∈ a.s.c.sockets) {p : Pos} (hp : p ∈ a.X.patch) :
    ‖a.edge x p‖ < a.s.box :=
  (h.edge_bounds hx hp).fits.1.trans_lt h.K_box

end

theorem answers : a.X.Answers a.reply a.budget := by
  constructor
  · intro x hx
    change (a.X.port x.side (a.s.neck x 0) (a.edge x (a.X.pick x))).1.2 = _
    rw [Strings.port_x]
    exact (h.edge_bounds hx (mem_of_mem_nhds (h.good.pick_mem x))).outer_eq
  · intro x hx
    exact h.ctrl.port_small x.side (h.score.neck_leg hx 0)
      (h.edge_box hx (mem_of_mem_nhds (h.good.pick_mem x))).le
  · intro x hx; exact h.ctrl.gap_out hx (h.cycles (h.socket_node hx)) (h.near hx)
  · intro w hw
    exact (abs_sub _ _).trans ((add_le_add (h.offer hw .stable).2 (h.offer hw .unstable).2).trans
      (by rw [Act.budget, two_mul]))
  · exact fun hb => h.card.marks _ hb
  · exact fun hb => h.turn_out hb

end Ready

/-- Convergence through one step of the solution. We include the eventual
spindle bounds with one fixed K to use continuity of Abel density. -/
structure Tends {ι : Type} (l : Filter ι) (F : ι → Show) (a : Show) : Prop
    extends Act.Tends l (fun i => (F i).toAct) a.toAct where
  ready : a.Ready
  eventually_ready : ∀ᶠ i in l, (F i).Ready ∧ (F i).K = a.K
  spindle {j : Node} : j ∈ a.s.c.nodes → Spindle.Tends a.X l (fun i => (F i).Y j) (a.Y j)

namespace Tends

variable {ι : Type} {l : Filter ι} {F : ι → Show} (h : Tends l F a)
include h

theorem mono {l' : Filter ι} (hl : l' ≤ l) : Tends l' F a :=
  ⟨h.toTends.mono hl, h.ready, h.eventually_ready.filter_mono hl,
    fun hj => (h.spindle hj).mono hl⟩

theorem socket (hx : x ∈ a.s.c.sockets) :
    Tendsto (fun i => (F i).socket x) l (𝓝 (a.socket x)) := by
  have hj := h.ready.socket_node hx
  simp only [Show.socket, h.s]
  exact ((h.spindle hj).dock h.strings (h.ready.spindle hj) hj h.ready.K_box.le _ _
    (mem_of_mem_nhds (h.ready.good.pick_mem x))).tendsto_apply (h.strings.pick hx)

theorem wind (hx : x ∈ a.s.c.sockets) :
    Tendsto (fun i => (F i).wind x) l (𝓝 (a.wind x)) := by
  have hj := h.ready.socket_node hx
  simp only [Show.wind, h.s]
  exact (tends_dw ((h.spindle hj).dock h.strings (h.ready.spindle hj) hj h.ready.K_box.le
    x.side (a.s.neckIndex x 0) (mem_of_mem_nhds (h.ready.good.pick_mem x))).fst.fst
    (m := 0) (by decide)).tendsto_apply (h.strings.pick hx)

theorem height (i : ι) : (F i).X.height = a.X.height := by
  rw [Strings.height, Strings.height, h.strings.k, h.strings.ε]

variable [Lasso.API]

theorem density (hj : j ∈ a.s.c.nodes) (e : End) :
    Tendsto (fun i => (F i).density j e) l (𝓝 (a.density j e)) := by
  refine Lasso.API.density_tends (h.ready.lasso hj) ?_ (fun t ht =>
    ((h.spindle hj).f (abs_le.mpr ht)).of_le (by decide)) (h.ready.label e) ?_
  · filter_upwards [h.eventually_ready] with i hi
    rw [← hi.2, Strings.span, ← h.height i]
    exact hi.1.lasso (by rw [h.s]; exact hj)
  · simp only [Strings.key, h.height]
    exact tendsto_const_nhds

theorem speed (hj : j ∈ a.s.c.nodes) :
    Tendsto (fun i => (F i).speed j) l (𝓝 (a.speed j)) := by
  simp only [Show.speed, h.s]
  exact h.unit.div (tendsto_const_nhds.mul (h.density hj _))
    (mul_pos h.ready.tune.P_pos (h.ready.positive hj _)).ne'

theorem bid (hx : x ∈ a.s.c.sockets) :
    Tendsto (fun i => (F i).bid x) l (𝓝 (a.bid x)) := by
  have hj := h.ready.socket_node hx
  simp only [Show.bid, h.s]
  exact ((h.density hj x.side).div (h.density hj _) (h.ready.positive hj _).ne').div
    (h.wind hx) (h.ready.wind_pos hx).ne'

theorem offer {w : Cord} (hw : w ∈ a.s.c.cords) (e : End) :
    Tendsto (fun i => (F i).offer e w) l (𝓝 (a.offer e w)) := by
  cases w with
  | link l => exact h.bid (x := .link l e) (a.s.c.mem_sockets.mpr hw)
  | arm b =>
    simp only [Show.offer]
    split
    · exact h.bid (a.s.c.mem_sockets.mpr hw)
    · exact h.rate (a.s.c.arm_mem_cords.mp hw)

theorem reply : a.X.ReplyTends l (fun i => (F i).reply) a.reply := by
  refine ⟨h.socket, ?_, h.target, h.turn⟩
  intro w hw
  exact ((h.offer hw .stable).log (h.ready.offer hw _).1.ne').sub
    ((h.offer hw .unstable).log (h.ready.offer hw _).1.ne')

end Tends
end Show

/-! ## The second stage -/

/-- Spindles for a game, routing solutions through the second test. -/
structure Venue where
  game : Game
  s : Tune
  k : Seed
  M : ℝ
  K : ℝ
  κ : ℝ
  Y : Desk → Node → Spindle

namespace Venue

variable (v : Venue)

def f (x : Desk) : Show :=
  ⟨v.game.act v.s v.k v.M x, v.K, v.κ, v.Y x⟩

def seats : Set Desk := Strings.round v.game.T fun x => (v.f x).X

structure Good : Prop where
  fine {x} : x ∈ v.game.T → (v.f x).Fine
  play : ∃ P, v.game.Play v.s P v.M v.k.β v.k.τ
  ready {x} : x ∈ v.seats → (v.f x).Ready
  tends {x} : x ∈ v.seats → ∀ j ∈ v.s.c.nodes,
    Spindle.Tends (v.f x).X (𝓝[v.seats] x) (fun y => v.Y y j) (v.Y x j)

structure Pass (W : Set Desk) : Prop where
  reap : Reap v.game.T v.game.dial W
  done {x} : x ∈ W → (v.f x).Done
  tends {x} : x ∈ W → Show.Tends (𝓝[W] x) v.f (v.f x)

namespace Good

variable {v} (h : v.Good) {x : Desk}
include h

theorem tends_act (hx : x ∈ v.game.T) :
    Act.Tends (𝓝[v.game.T] x) (fun y => (v.f y).toAct) (v.f x).toAct :=
  let ⟨_, hp⟩ := h.play
  hp.tends hx (h.fine hx)

theorem tends_show (hx : x ∈ v.seats) : Show.Tends (𝓝[v.seats] x) v.f (v.f x) :=
  ⟨(h.tends_act hx.1).mono (nhdsWithin_mono x fun _ hy => hy.1), h.ready hx,
    eventually_mem_nhdsWithin.mono (fun _ hy => ⟨h.ready hy, rfl⟩), fun hj => h.tends hx _ hj⟩

theorem perform [Lasso.API] : ∃ W, v.Pass W := by
  obtain ⟨W, hr, hw, hd⟩ := Strings.perform (Y := fun x => (v.f x).X)
    (R := fun x => (v.f x).reply) (B := v.s.box) (J := 2 * (v.M + 10))
    v.s.toScore (fun _ => rfl) (fun _ hx => (h.fine hx).ctrl)
    (fun _ hx => (h.tends_act hx).strings)
    (fun _ hx => (h.ready hx).answers)
    (fun _ hx => (h.tends_show hx).reply)
  exact ⟨W, hr, fun hx => ⟨h.ready (hw hx), hd _ hx⟩,
    fun hx => (h.tends_show (hw hx)).mono (nhdsWithin_mono _ hw)⟩

end Good
end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong
