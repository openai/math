module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Journey
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
import Mathlib.Order.Monotone.Union

/-! # Macro tour, clocks and global motion

Between release and replay we use

* approach;
* joint excursion (up; hold; down);
* return.

In r the motion is simply up then down (continuing down through replay).
In w: down on approach; up then down on excursion; parked.

Up/down allows pauses. We'll use this structure to book the checkpoints
and build a controlled integrating factor.
-/

open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

open LocalizedVorticity.Lens Unroll

namespace Venue

/-! ## Appointments -/

/-- Joint start. -/
def joinTime : ℝ := 0.22

variable (v : Venue)

def burst : ℝ := (v.p.tierBudget 98900)⁻¹

def pivot := joinTime + v.burst
def ringOut := v.pivot + 0.01
def leave := v.ringOut + v.burst

def hold := Icc v.pivot v.ringOut
def joint := Icc joinTime v.leave

attribute [scoped trop_rule] burst.eq_1

theorem approach : release ≤ joinTime := by norm_num [release, joinTime]
theorem rise : joinTime ≤ v.pivot := le_add_of_nonneg_right (by bill [])
theorem ringing : v.pivot ≤ v.ringOut := le_add_of_nonneg_right (by norm_num)
theorem fall : v.ringOut ≤ v.leave := le_add_of_nonneg_right (by bill [])
theorem leave_small : v.leave ≤ 0.24 := by
  unfold leave ringOut pivot joinTime
  linarith [show v.burst ≤ 0.001 by bill []]
theorem return_leg : v.leave ≤ v.s :=
  (v.leave_small.trans (by norm_num : (0.24 : ℝ) ≤ 0.27)).trans v.ok.begin_time
theorem replay_time : v.s ≤ v.f := v.ok.event.order

theorem depart : v.pivot ≤ v.leave := v.ringing.trans v.fall
theorem joint_time : joinTime ≤ v.leave := v.rise.trans v.depart
theorem until_s : release ≤ v.s := approach.trans (v.joint_time.trans v.return_leg)

theorem hold_sub : v.hold ⊆ v.joint := Icc_subset_Icc v.rise v.fall

theorem joint_sub : v.joint ⊆ Icc release v.s := Icc_subset_Icc approach v.return_leg

/-! ## The composite tour

We use two geometric win conditions P (apart) and Q (together).
The tour:

    x → z → h [hold] → z → y

The excursion z→h→z (joint interval) is the “together” part.
The “apart” legs are the approach x→z and return z→y.
-/

abbrev red (J : ℝ → Pose) := fun t => (J t).r
abbrev white (J : ℝ → Pose) := fun t => (J t).w

/-- P, Q are geometric win conditions for *anchors*, in two regions.
x, h, y are our three principal anchors (release,
hold, ready to replay). Red = data depth, white = spectator depth. -/
structure Tour (P Q : Pose → Prop) (x h y : Pose) (J : ℝ → Pose) : Prop extends
    Journey v 12 release v.s x y J where
  hold {t} : t ∈ v.hold → J t = h
  off {t} : t ∉ v.joint → Near v P (J t)
  joint {t} : t ∈ v.joint → Near v Q (J t)
  peak (t) : red J t ≤ h.r
  high {t} : t ≤ v.leave → x.r ≤ red J t
  down : AntitoneOn (red J) (Ici v.leave)
  below (t) : white J t ≤ x.w
  approach : AntitoneOn (white J) (Iic joinTime)
  band {t} : t ∈ v.joint → white J t ≤ h.w
  parked {t} : v.leave ≤ t → white J t = 1
  inc : ∃ B, Dial B v.p.geom joinTime v.pivot 1 h.w ∧ Monotone B ∧
    Antitone (fun t => white J t / B t)

private theorem braking {j u q : ℝ} {A B D AB W}
    (bd : Dial B v.p.geom j u 1 q) (ma : Antitone A) (md : Antitone D)
    (one : Glue j A B AB) (two : Glue u AB D W) :
    Antitone (fun t => W t / B t) := by
  have ab : Antitone (fun t => AB t / B t) := by
    refine Glue.anti (b := j) (g := fun _ => 1) ?_ ma antitone_const
    constructor
    · intro t ht; simp only [one.left ht, bd.left _ ht, div_one]
    · intro t ht; simp only [one.right ht, div_self (show B t ≠ 0 by bill [bd.ge t])]
  have late : Antitone (fun t => D t / q) :=
    fun _ _ ht => div_le_div_of_nonneg_right (md ht) (by bill [bd.ge u, bd.right _ le_rfl])
  refine Glue.anti (b := u) ⟨?_, ?_⟩ ab late
  · intro t ht; simp only [two.left ht]
  · intro t ht; simp only [two.right ht, bd.right _ ht]

private theorem after {Q : Pose → Prop} {h z : Pose}
    (down : Leg v Q .down .down 3 v.ringOut v.leave h z) :
    ∃ C, Journey v 4 v.pivot v.leave h z C ∧ (∀ t, Near v Q (C t)) ∧
      Antitone (red C) ∧ Antitone (white C) ∧ ∀ t ∈ v.hold, C t = h := by
  obtain ⟨_, j, cert, r, w⟩ := down
  have start := j.left le_rfl
  have chr := j.r.ge v.ringOut
  have chw := j.w.ge v.ringOut
  rw [start] at chr chw
  have near : Near v Q h := start ▸ cert _
  obtain ⟨_, k, d⟩ := (Journey.hold v v.ringing chr chw).join j
  exact ⟨_, k, d.all (fun _ => near) cert, (d.map _).anti antitone_const r,
    (d.map _).anti antitone_const w, fun _ ht => d.left ht.2⟩

variable {v} {P Q : Pose → Prop} {x z h y : Pose}

/-- From the individually certified legs we can make a tour. -/
theorem tour
    (z1 : z.w = 1) (y1 : y.w = 1) (stores : h.w ≤ x.w)
    (approach : Leg v P .up .down 3 release joinTime x z)
    (venture : ∀ a, Leg v Q .up .up 3 a (a + v.burst) z h)
    (last : Leg v P .down .down 2 v.leave v.s z y) :
    ∃ J, v.Tour P Q x h y J := by
  obtain ⟨C, c, cq, cr, cw, held⟩ := v.after (venture v.ringOut).reverse
  obtain ⟨B, b, bq, br, bw⟩ : Leg v Q .up .up 3 joinTime v.pivot z h := venture joinTime
  obtain ⟨A, a, ap, ar, aw⟩ := approach
  obtain ⟨E, e, ep, er, ew⟩ := last
  obtain ⟨U, u, ab⟩ := a.join b
  obtain ⟨D, d, ce⟩ := c.join e
  obtain ⟨J, j, ud⟩ := u.join d

  have onA : EqOn J A (Iic joinTime) := fun _ ht =>
    (ud.left (le_trans ht v.rise)).trans (ab.left ht)
  have onE : EqOn J E (Ici v.leave) := fun _ ht =>
    (ud.right (le_trans v.depart ht)).trans (ce.right ht)
  have ur : Monotone (red U) := (ab.map _).mono ar br
  have dr : Antitone (red D) := (ce.map _).anti cr er
  have dw : Antitone (white D) := (ce.map _).anti cw ew

  have both t (ht : t ∈ v.joint) : Near v Q (J t) ∧ (J t).w ≤ h.w := by
    rcases le_total t v.pivot with lo | hi
    · rw [ud.left lo, ab.right ht.1]; exact ⟨bq _, (b.w.up bw t).2⟩
    · rw [ud.right hi, ce.left ht.2]; exact ⟨cq _, (c.w.down cw t).2⟩
  refine ⟨J, {
    toJourney := j
    hold := fun ht =>
      (ud.right ht.1).trans ((ce.left (v.hold_sub ht).2).trans (held _ ht))
    joint := fun ht => (both _ ht).1
    band := fun ht => (both _ ht).2
    peak := ud.all (P := fun k => k.r ≤ h.r) (fun t => (u.r.up ur t).2) (fun t => (d.r.down dr t).2)
    below := ud.all (P := fun k => k.w ≤ x.w)
      (ab.all (P := fun k => k.w ≤ x.w)
        (fun t => (a.w.down aw t).2) (fun t => (b.w.up bw t).2.trans stores))
      (fun t => (d.w.down dw t).2.trans stores)
    approach := fun _ hs _ ht h => by
      simp only [white, onA hs, onA ht]; exact aw h
    down := fun _ hs _ ht h => by
      simp only [red, onE hs, onE ht]; exact er h
    off := ?_
    high := ?_
    parked := ?_
    inc := ?_
  }⟩
  · intro t ht
    rcases le_total t joinTime with lo | hi
    · rw [onA lo]; exact ap t
    · have late : v.leave ≤ t := le_of_not_ge fun e => ht ⟨hi, e⟩
      rw [onE late]; exact ep t
  · intro t ht
    rcases le_total t v.pivot with lo | hi
    · rw [red, ud.left lo]
      exact (u.r.up ur t).1
    · have early := a.r.up ar t
      rw [red, ud.right hi, ce.left ht]
      exact early.1.trans (early.2.trans (c.r.down cr t).1)
  · intro t ht
    rw [white, onE ht]
    have range := e.w.down ew t
    rw [z1, y1] at range
    exact range.2.antisymm range.1
  · have rise := b.w
    rw [z1] at rise
    exact ⟨_, rise, bw, v.braking rise aw dw (ab.map _) (ud.map _)⟩

variable {J : ℝ → Pose}

/-! ## Gain during the fast period

If W is the spectator clock and B is the bit going up,
$W/B$ is nonincreasing and $B$ is nondecreasing.
Use $(R_t / W)^2 B^4$ for the gain. Unlike $W$, $B$ is
capped at the much lower scale q.
-/

private theorem brake_rate {W B : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (inc : Monotone B) (dec : Antitone (fun t => W t / B t))
    {t} (bw : 0 < W t) (bb : 0 < B t)
    (dw : DifferentiableAt ℝ W t) (db : DifferentiableAt ℝ B t) :
    let g := fun t => (r / W t) ^ 2 * B t ^ 4
    2 * |logDeriv W t| ≤ logDeriv g t := by
  have sign : 0 ≤ logDeriv B t := div_nonneg inc.deriv_nonneg bb.le
  have ratio : logDeriv (fun t => W t / B t) t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg dec.deriv_nonpos (div_nonneg bw.le bb.le)
  erw [logDeriv_div t bw.ne' bb.ne' dw db] at ratio
  have k := differentiableAt_const (𝕜 := ℝ) (x := t) r
  have k' := k.fun_div dw bw.ne'
  dsimp only
  erw [logDeriv_mul t (by positivity) (by positivity) (k'.fun_pow 2) (db.fun_pow 4),
    logDeriv_fun_pow k', logDeriv_fun_pow db, logDeriv_div t hr.ne' bw.ne' k dw, logDeriv_const]
  norm_num
  rcases abs_cases (logDeriv W t) with h | h <;> linarith

theorem Tour.gain (T : v.Tour P Q x h y J)
    (cap : Within v.p.geo h.w v.p.q₀) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧
      ∀ t, 1 ≤ g t ∧
        g t ≤ v.p.E ^ (1000 : ℝ) * (white J release / white J t) ^ 2 ∧
        g t * 2 * |deriv (white J) t / white J t| ≤ deriv g t := by
  obtain ⟨B, b, inc, dec⟩ := T.inc
  have w : Dial (white J) _ _ _ _ _ := T.w
  have pos t : 0 < white J t := by bill [w.ge t]
  let g t := (white J release / white J t) ^ 2 * B t ^ 4
  refine ⟨g, ((contDiff_const.div w.smooth (fun _ => (pos _).ne')).pow 2).mul (b.smooth.pow 4),
    fun t => ?_⟩
  have bt := b.up inc t
  have wt := T.below t
  rw [← w.left _ le_rfl] at wt
  have low : 1 ≤ g t := by unfold g; bill [bt.1, wt, pos t]
  refine ⟨low, by unfold g; bill [bt.2, bt.1, cap, pos t, pos release], ?_⟩
  rw [mul_assoc, mul_comm (g t)]
  exact (le_div_iff₀ (by bill [low])).mp
    (brake_rate (pos release) inc dec (pos t) (by bill [bt.1]) (w.diff t) (b.diff t))

/-! ## Checkpoints -/

theorem replay_dial (v : Venue) :
    Dial v.R v.p.geom v.s v.f v.U.r (v.depth v.fin) :=
  v.ok.drop.toDial

/-- Checkpoints and combined red dial, including replay. -/
structure Tuned (v : Venue) (J : ℝ → Pose) (R : ℝ → ℝ) (g b : ℝ) : Prop where
  link : Glue v.s (red J) v.R R
  dial : Dial R v.p.geom release v.f (R release) (v.depth v.fin)
  past : v.leave ≤ g
  gb : g ≤ b
  bs : b ≤ v.s
  anti : AntitoneOn R (Ici g)
  at_g : R g = v.p.Rg
  at_b : R b = v.p.Rb
  before {t} : t ≤ g → v.p.Rg ≤ R t

/-- Tune checkpoints g (switch from Fast to Graph) and b by IVT
on the declining data dial in the last leg. Since depth gaps there
are large, we can also lower bound time gaps (below). -/
theorem Tour.tune (T : v.Tour P Q x h y J)
    (hx : v.p.Rg ≤ x.r) (hy : y.r = v.U.r) :
    ∃ R g b, v.Tuned J R g b := by
  have j : Dial (red J) v.p.geom release v.s x.r v.U.r := hy ▸ T.r
  obtain ⟨R, d⟩ := Glue.mk_of_eq ((j.right _ le_rfl).trans (v.replay_dial.left _ le_rfl).symm)
  have dial := j.append v.replay_dial v.until_s v.replay_time d
  have lane : ∀ {t}, t ≤ v.leave → v.p.Rg ≤ R t := fun ht => by
    rw [d.left (ht.trans v.return_leg)]
    exact hx.trans (T.high ht)
  have anti : AntitoneOn R (Ici v.leave) := by
    have p : AntitoneOn R (Icc v.leave v.s) :=
      (T.down.mono Icc_subset_Ici_self).congr (d.left.symm.mono Icc_subset_Iic_self)
    have q : AntitoneOn R (Ici v.s) :=
      (v.ok.drop.anti.antitoneOn _).congr d.right.symm
    rw [← Icc_union_Ici_eq_Ici v.return_leg]
    exact p.union_right q (isGreatest_Icc v.return_leg) isLeast_Ici
  have ready := (d.left self_mem_Iic).trans (j.right _ le_rfl)
  have a : R v.s ≤ v.p.Rb := by bill [ready]
  have c : v.p.Rb ≤ v.p.Rg := by bill []
  obtain ⟨g, hg, eg⟩ := intermediate_value_Icc' v.return_leg dial.smooth.continuous.continuousOn
    ⟨a.trans c, lane le_rfl⟩
  obtain ⟨b, hb, eb⟩ := intermediate_value_Icc' hg.2 dial.smooth.continuous.continuousOn
    ⟨a, c.trans eg.ge⟩
  refine ⟨R, g, b, d, ?_, hg.1, hb.1, hb.2, anti.mono (Ici_subset_Ici.mpr hg.1), eg, eb, ?_⟩
  · rw [dial.left _ le_rfl]; exact dial
  · intro t ht
    exact (le_total t v.leave).elim (fun lo => lane lo)
      (fun hi => eg.ge.trans (anti hi hg.1 ht))

namespace Tuned
variable {R : ℝ → ℝ} {g b : ℝ} (k : v.Tuned J R g b)
include k

theorem gs : g ≤ v.s := k.gb.trans k.bs

theorem after : release ≤ g := approach.trans (v.joint_time.trans k.past)

theorem at_s : R v.s = v.U.r := (k.link.right self_mem_Ici).trans (v.replay_dial.left _ le_rfl)
theorem at_f : R v.f = v.depth v.fin := k.dial.right _ le_rfl

theorem red_depth (T : v.Tour P Q x h y J) (t) : v.U.r ≤ red J t := by
  rcases le_total t g with tg | gt
  · rw [← k.link.left (tg.trans k.gs)]
    exact le_trans (by bill []) (k.before tg)
  rcases le_total t v.s with ts | st
  · rw [← k.link.left ts, ← k.at_s]
    exact k.anti gt k.gs ts
  · have tail : red J t = red J v.s := (T.r.right _ st).trans (T.r.right _ le_rfl).symm
    rw [tail, ← k.link.left self_mem_Iic, k.at_s]

theorem floor (t) : v.T.r ≤ R t := by
  rcases le_total t g with tg | gt
  · exact le_trans (by bill []) (k.before tg)
  rcases le_total t v.f with tf | ft
  · exact (show _ ≤ R v.f by rw [k.at_f]; bill []).trans (k.anti gt (le_trans gt tf) tf)
  · rw [k.dial.right _ ft]; bill []

theorem delay {t u} (tu : t ≤ u) (gap : 3 * R u < R t) :
    v.p.geo⁻¹ ≤ u - t := by
  by_contra! ht
  refine gap.not_ge (k.dial.toClocked.ratio (convex_univ) trivial trivial ?_)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr tu)]
  bill [ht]

theorem early : v.p.geo⁻¹ ≤ b - g := k.delay k.gb (by bill [k.at_g, k.at_b])
theorem late : v.p.geo⁻¹ ≤ v.s - b := k.delay k.bs (by bill [k.at_b, k.at_s])

theorem first : v.p.geo⁻¹ ≤ g - release := by
  refine le_trans ?_ (sub_le_sub (v.joint_time.trans k.past) le_rfl)
  norm_num [joinTime, release]
  bill []

end Tuned
end Venue

/-! ## Global pose and periodization

Splice in any purification before a journey and replay after it.
Global pose uses a fixed world coordinate so downstream chart
definitions naturally agree exactly.

We check the coarse price inequality for the periodization using
the journey toll and replay ride. This is the only place charging
the high price scale.

Finally we record some consequences of the deployment budget.

-/

/-- Frozen transition. -/
def changePose (F : Motion) (u t : ℝ) : Motion :=
  (F.symm.freeze u).trans (F.freeze t)

theorem period_price {F : Motion} {L r P : ℝ} (s : F.SupportedIn (closedBall 0 r))
    (l : 0 < L) (h : r < L / 2)
    {u t} (b : (changePose F u t).Bound P) :
    (changePose (F.per L) u t).Bound P := by
  rw [changePose, s.symm_per l h, s.symm.freeze_per l h, s.freeze_per l h,
    (s.symm.freeze u).trans_per l h (s.freeze t)]
  exact b.to_periodic ((s.symm.freeze u).trans (s.freeze t)) l h

namespace Venue
variable (v : Venue)

def total (pur sail : Motion) := (pur.trans sail).trans v.M

def globe (pur sail : Motion) := (v.total pur sail).per v.L

/-- Placement of world coordinates along a voyage including replay.
Canvas *is* a motion, but need not start at identity. -/
structure Sea (pur sail C : Motion) : Prop where
  purification : Purification v.p v.booth pur
  sails : v.Event release v.s sail
  move (u t : ℝ) (x : R3) :
    v.total pur sail t ((v.total pur sail).symm u (C u x)) = C t x

variable {v} {pur sail C : Motion}

theorem canvas {x y : Pose} {J} (p : Journey v 12 release v.s x y J)
    (h : Purification v.p v.booth pur) (Y : Motion) (endpt : y.f = Y 1) :
    ∃ sail C : Motion, v.Sea pur sail C ∧ ∀ t ∈ Icc release v.s, C t = (J t).f := by
  obtain ⟨sail, leg, pos⟩ := p.motion
  let F := v.total pur sail
  have mid t (ht : t ∈ Icc release v.s) : F t = sail t ∘ pur release :=
    (v.ok.event.left _ ht.2).trans (h.right sail ht.1)
  let C := ((Y.freeze 1).trans (F.symm.freeze v.s)).trans F
  have c t z : C t z = F t (F.symm v.s (Y 1 z)) := rfl
  refine ⟨sail, C, ⟨h, leg, ?_⟩, ?_⟩
  · change ∀ u t x, F t (F.symm u (C u x)) = _
    intro u t z; rw [c, F.symm_apply_apply, c]
  · intro t ht
    funext z
    rw [c, mid t ht, pos t, Function.comp_apply, Function.comp_apply]
    apply congrArg (sail t)
    apply (sail.bijective v.s).1
    change (sail v.s ∘ pur release) _ = (sail v.s ∘ x.f) z
    rw [← mid v.s ⟨leg.order, le_rfl⟩, F.apply_symm_apply, ← pos, p.right le_rfl, endpt]

namespace Sea
variable (s : v.Sea pur sail C)
include s

theorem pre : v.Event start v.s (pur.trans sail) :=
  EventAPI.seq (EventAPI.widen s.purification (by bill [])) s.sails

theorem whole : v.Event start v.f (v.total pur sail) :=
  EventAPI.seq s.pre v.ok.event

theorem purge {t} (ht : t ≤ release) : v.total pur sail t = pur t :=
  (v.ok.event.left _ (ht.trans s.sails.order)).trans (s.sails.left _ ht)

theorem replays {t} (ht : v.s ≤ t) (x) : C t x = v.M t (C v.s x) := by
  have ms : v.total pur sail v.s = (pur.trans sail) v.s :=
    v.ok.event.left _ le_rfl
  have met : v.total pur sail t = v.M t ∘ v.total pur sail v.s := by
    rw [ms, total, s.pre.right v.M ht]
  rw [← s.move v.s t x, met, Function.comp_apply, Motion.apply_symm_apply]

/-! ### Coarse transitions -/

theorem per : (v.globe pur sail).Per v.L :=
  (s.whole.supp.periodization (by bill []) (by bill [])).per

theorem velocity :
    (v.globe pur sail).velocity = fun t => periodize v.L ((v.total pur sail).velocity t) :=
  funext (s.whole.supp.velocity_per (by bill []) (by bill []))

theorem globe_price {u t P}
    (ride : Ride (C u) (C t) P) :
    (changePose (v.globe pur sail) u t).Bound P :=
  period_price s.whole.supp (by bill []) (by bill [])
    (ride.cost (C.bijective _).2 (fun _ => s.move u t)).bound

theorem coarse {x y J} (p : Journey v 12 release v.s x y J)
    (agrees : ∀ t ∈ Icc release v.s, C t = (J t).f) :
    ∃ Θ : ℝ → ℝ, Continuous Θ ∧ Monotone Θ ∧
      (∀ t ∈ Icc release v.f, Θ t ∈ Icc 1 (v.p.tierBudget 251000)) ∧
      Θ v.f / Θ v.s ≤ v.p.tierBudget 221000 ∧
      ∀ u t, release ≤ u → u ≤ t → t ≤ v.f →
        (changePose (v.globe pur sail) u t).Bound (v.p.geo * (Θ t / Θ u) ^ (0.01 : ℝ)) := by
  obtain ⟨θ, T⟩ := p.toll
  obtain ⟨φ, L⟩ := v.replay_toll
  have late := L.pre ((v.stack v.is).symm 1 ∘ C v.s) (g := C) (fun t ht => by
    funext x; simp [s.replays ht.1 x])
  obtain ⟨ψ, h, b⟩ := (T.pre id agrees).append late s.sails.order v.ok.event.order
    (h := C) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨fun t => (ψ t / ψ release) ^ 100, (h.cont.div_const _).pow _,
    fun {i} _ le => pow_le_pow_left₀ (by bill [h.pos i, h.pos release])
      (div_le_div_of_nonneg_right (h.mono le) (h.pos _).le) _,
    fun t ht => ?_, by bill [b, h.pos v.f, h.pos v.s, h.pos release], ?_⟩
  · constructor
    · exact one_le_pow₀ ((one_le_div (h.pos _)).mpr (h.mono ht.1))
    · bill [h.total, h.pos t, h.pos release, h.mono ht.2]
  intro u t hu ut tf
  exact (s.globe_price (h.ride hu ut tf)).mono (by bill [h.pos u, h.pos t, h.pos release])

/-! ### Staying in the inner region -/

/-- An interior point cannot visit the exterior: pull any exterior
image back through the tether and use that the motion agrees there. -/
theorem near {x u} (hu : ‖C u x‖ ≤ v.p.tierBudget 69000) (t) :
    ‖C t x‖ ≤ v.p.seat := by
  obtain ⟨U, h, e⟩ := EventAPI.tether s.whole
  obtain ⟨y, hy⟩ := (U.bijective t).surjective (C t x)
  have rad i := abs_le.mp (h.pose i y)
  by_contra! far
  rw [← hy] at far
  have out : v.p.tierBudget 60000 < ‖y‖ := by
    linarith only [rad t, far, show v.p.tierBudget 60000 + v.booth.H⁻¹ ≤ v.p.seat by bill []]
  have g i := e i y (mem_closedBall_zero_iff.not.mpr out.not_ge)
  rw [← s.move t u, ← hy, ← g t, Motion.symm_apply_apply, g] at hu
  linarith only [rad t, rad u, hu, far,
    show v.p.tierBudget 69000 + 2 * v.booth.H⁻¹ ≤ v.p.seat by bill []]

theorem transport {x u} (hu : ‖C u x‖ ≤ v.p.seat) (t) :
    C t x = v.globe pur sail t ((v.globe pur sail).symm u (C u x)) := by
  have box := ball_subset_perBox v.L
    (mem_ball_zero_iff.mpr (hu.trans_lt (by bill [])))
  have length : 0 < v.L := by bill []
  have room : v.booth.W < v.L / 2 := by bill []
  rw [globe, s.whole.supp.symm_per length room, s.whole.supp.symm.per_apply length room _ box,
    s.whole.supp.per_apply length room _ (s.whole.supp.symm.mapsTo_perBox room _ box), s.move]

end Sea
end Venue
end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes
