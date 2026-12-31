module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.StitchingEquations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.BasicsAndNominalTransport
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Step

section
variable [Scale] [Params]

/-! ## Response before calibration -/

/-- One pulse per tier. -/
abbrev Lineup := Tier → Pulse

namespace Lineup

def effect (p : Lineup) : Height := ∑ i, (p i).effect

def Suits (j : ℕ) (p : Lineup) := ∀ i, Pulse.Suits j i (p i)
def Plot (p : 𝓡 → Lineup) := ∀ i, Pulse.Plot (fun z => p z i)

end Lineup

/-- Actual lineup given controls. -/
def lineup (c : Ctrl) : Lineup := fun i => ⟨amplitude i, c.actuator i⟩

end

namespace Stitch

section

/-- Recurrence through the tiers with given initial value and step map.
Opaque to avoid reducing long recursions in definitional equality tests. -/
opaque march {X : Type} (x : X) (f : Tier → X → X) :
    {g : ℕ → X // g 0 = x ∧ ∀ i : Tier, g (i.val + 1) = f i (g i)} :=
  let step (n : ℕ) := if h : n < numTiers then f ⟨n, h⟩ else id
  let g := Nat.rec (motive := fun _ => X) x step
  ⟨g, rfl, fun i => congrFun (dite_eq_left i.isLt) _⟩

theorem tier_induction {P : ℕ → Prop} (z : P 0)
    (s : ∀ i : Tier, P i → P (i.val + 1)) {n} (hn : n ≤ numTiers) :
    P n := by
  induction n with
  | zero => exact z
  | succ i ih => exact s ⟨i, hn⟩ (ih (Nat.le_of_succ_le hn))

end

variable [Scale]

namespace Trial

/-! ## Itinerary -/

variable [Layout] [Pattern] [Routes] [Times]

/-- Horizontal course. -/
def H : Course :=
  ⟨false, Layout.geo.h, Pattern.h, Routes.horizontal, Times.d⟩

/-- Vertical course. -/
def V : Course :=
  ⟨true, Layout.geo.v, Pattern.v, Routes.vertical, Times.d⟩

/-- Seam shape at the junction, through trim. -/
abbrev junction := H.s H.n

/-- Context of one trim step (tier `i`). -/
def slot (i : Tier) : Slot :=
  ⟨i, junction, Routes.trim i, Times.d⟩

section
variable [KnotCrossingOperators] [Spans]

/-- Horizontal solve. -/
def outward (u : Input) : Reach := stretch H u.stress u.state

/-- Knots along the trim steps. -/
def trim (u : Input) (p : Lineup) : ℕ → Knot :=
  (march (outward u).stop (fun i x => (stroke (slot i) (p i) u.stress x).stop)).1

/-- Solver input and result for a trim step. -/
def play (u : Input) (p : Lineup) (i : Tier) :=
  stroke (slot i) (p i) u.stress (trim u p i)

theorem trim_zero (u p) : trim u p 0 = (outward u).stop :=
  (march _ _).2.1

theorem trim_step (u p) (i : Tier) : trim u p (i.val + 1) = (play u p i).stop :=
  (march _ _).2.2 i

/-- Last trim knot. -/
def last (u : Input) (p : Lineup) := trim u p numTiers

/-- Vertical BVP solve: ignore mismatch of height. -/
def expect (u : Input) (p : Lineup) :=
  stretch V u.stress (last u p).1

/-- Height mismatch at junction. -/
def discrepancy (u : Input) (p : Lineup) := (last u p).2 - (expect u p).start.2

/-- Adjusted vertical solve: accommodate mismatch (if tiny). -/
def inward (u : Input) (p : Lineup) :=
  adjust V u.stress (last u p).1 (discrepancy u p)

/-- Trial exit data (used if mismatch is tiny). -/
def destination (u : Input) (p : Lineup) := world exit (inward u p).stop

/-- Trial programs (used if mismatch is tiny). -/
def journey (u : Input) (p : Lineup) : Voyage :=
  ⟨(outward u).routes, fun i => (play u p i).route, (inward u p).routes⟩

end

variable [Params] [FeedPlan]

/-- What this stage uses of layout, pattern and program validity. -/
structure Outlook : Prop where
  horiz : H.Good
  vert : V.Good
  entry : H.s 0 = entrance
  tie : junction = V.s 0
  m : junction.m = 1
  here : ∀ i, (slot i).Good
  exit_gap : OpenGap exit

theorem outlook [TurnPlan] [LayoutOK] [PatternOK] [RoutesOK] : Outlook := by
  have hc : H.Good :=
    ⟨fun _ => LayoutOK.good.horizontal, (fun h => by cases h), PatternOK.carries.horizontal,
      RoutesOK.horizontal, Times.norm_d⟩
  have vc : V.Good :=
    ⟨(fun h => by cases h), fun _ => LayoutOK.good.vertical, PatternOK.carries.vertical,
      RoutesOK.vertical, Times.norm_d⟩
  have m := hc.m_one rfl le_rfl
  refine ⟨hc, vc, PatternOK.carries.entry, PatternOK.carries.junction, m, ?_,
    fun _ hx => PatternOK.carries.exit.gap hx⟩
  intro i
  refine ⟨hc.node le_rfl, m, ?_, Times.norm_d⟩
  change PrescribedStep.TrimProgram (H.s H.n).radius _ _
  rw [hc.shape.radius le_rfl]
  exact RoutesOK.trim i

/-- Valid trial inputs with `j` tiers allowed to play. -/
structure Fit (j : ℕ) (u : Input) (p : Lineup) : Prop extends Outlook where
  bound : j ≤ numTiers
  valid : u.Valid entrance
  suits : p.Suits j

namespace Fit

variable {j : ℕ} {u : Input} {p : Lineup} (h : Fit j u p)
include h

theorem rate : HRate (freq j) := HRate.freq' h.bound
theorem range : InRange u.stress := h.valid.stress

theorem secure : Data.Secure (H.s 0) u.state :=
  h.entry.symm ▸ ⟨h.valid.ready.splits, h.valid.ready.guard⟩

variable [Solver] [KnotCrossingOperators] [Spans] [SpansOK]

theorem first :
    (outward u).Success (freq j) H u.stress u.state ∧ (outward u).start.2 = 0 :=
  let r := SpansOK.stretches h.horiz h.range h.rate h.secure
  ⟨r.1, r.2.1 rfl⟩

variable [BridgeOK]

theorem broad {n} (hn : n ≤ numTiers) :
    Knot.Broad junction (freq j) (trim u p n) := by
  refine tier_induction (P := fun n => Knot.Broad junction (freq j) (trim u p n)) ?_ ?_ hn
  · rw [trim_zero]; exact h.first.1.stop.broad
  · intro i k
    rw [trim_step]
    exact (BridgeOK.strokes (h.here i) h.range h.bound (h.suits i) k).broad

theorem played (i : Tier) :
    Stroke (freq j) (slot i) (p i) u.stress (trim u p i) (play u p i) :=
  BridgeOK.strokes (h.here i) h.range h.bound (h.suits i) (h.broad i.isLt.le)

theorem sent : Data.Secure (V.s 0) (last u p).1 :=
  h.tie ▸ (h.broad le_rfl).secure

theorem expected : (expect u p).Success (freq j) V u.stress (last u p).1 :=
  (SpansOK.stretches h.vert h.range h.rate h.sent).1

/-- Summed error estimate. -/
theorem error :
    Height.Fits 1 (freq j) hSlim (discrepancy u p - p.effect) := by
  let y n := (trim u p n).2
  have telescopes : ∑ i : Tier, (y (i.val + 1) - y i) = y numTiers - y 0 :=
    (Fin.sum_univ_eq_sum_range (fun i => y (i + 1) - y i) _).trans (Finset.sum_range_sub y _)
  have total : Height.Fits 1 (freq j) hSlim (y numTiers - y 0 - p.effect) := by
    rw [← telescopes, Lineup.effect, ← Finset.sum_sub_distrib]
    refine (Height.Fits.box zero_le_one (by trop)).sum (fun i _ => ?_)
    dsimp only [y]
    rw [trim_step]
    exact (h.played i).error
  have start : Height.Fits 1 (freq j) hSlim (y 0) := by
    dsimp only [y]
    rw [trim_zero, ← norm_one (α := 𝓡), ← h.m]
    exact h.first.1.stop.height
  have other := h.expected.start.height
  rw [← h.tie, h.m, norm_one] at other
  change Height.Fits _ _ _ (y numTiers - _ - _)
  rw [sub_right_comm]
  rw [sub_right_comm] at total
  simpa only [sub_add_cancel] using (total.add start).sub other

theorem alike {q : Lineup} (hq : q.Suits j) (a : ∀ i, (p i).Alike (q i)) :
    discrepancy u p = discrepancy u q := by
  have e : last u p = last u q := by
    refine tier_induction (P := fun n => trim u p n = trim u q n) ?_ ?_ le_rfl
    · rw [trim_zero, trim_zero]
    · intro i k
      rw [trim_step, trim_step, play, play, ← k]
      exact BridgeOK.alike (h.here i) h.range h.bound (h.suits i) (hq i) (h.broad i.isLt.le) (a i)
  rw [discrepancy, discrepancy, expect, expect, e]

end Fit

variable [Solver] [KnotCrossingOperators] [Spans] [BridgeOK] [SpansOK]

/-- A successful trial, all tiers allowed. -/
structure Matched (u : Input) (p : Lineup) : Prop extends Fit numTiers u p where
  tiny : Tiny (freq numTiers) (discrepancy u p)

/-- Use perturbed vertical solve to absorb a tiny discrepancy. -/
theorem Matched.adjusted {u p} (h : Matched u p) :
    (inward u p).Success (freq numTiers) V u.stress (last u p).1 ∧
    (inward u p).start = last u p := by
  obtain ⟨s, e⟩ := SpansOK.adjusts h.vert rfl h.range h.rate h.sent h.tiny
  exact ⟨s, Prod.ext s.initial (e.trans (add_sub_cancel (expect u p).start.2 _))⟩

theorem Matched.safe {u p} (h : Matched u p) :
    Data.Secure exit (destination u p) :=
  BridgeOK.land (h.vert.node le_rfl) h.exit_gap h.rate h.adjusted.1.stop

theorem Matched.pass {u c} (h : Matched u (lineup c)) :
    (journey u (lineup c)).Pass u c (destination u (lineup c)) := by
  refine ⟨fun n => world junction (trim u (lineup c) n), ?_, ?_, ?_⟩
  · obtain ⟨s, e⟩ := h.first
    have l := s.leg
    have d : (outward u).start = (u.state, 0) := Prod.ext s.initial e
    rw [d, BridgeOK.plain] at l
    dsimp only
    rw [trim_zero]
    exact l
  · intro i
    dsimp only
    rw [trim_step]
    exact (h.played i).hop
  · obtain ⟨s, e⟩ := h.adjusted
    have l := s.leg
    rw [e, ← h.tie] at l
    exact l

/-- Plotted trial inputs. -/
structure Family (j : ℕ) (u : 𝓡 → Input) (p : 𝓡 → Lineup) : Prop where
  fit : ∀ z, ‖z‖ < 1 → Fit j (u z) (p z)
  pu : Input.Plot u
  pp : Lineup.Plot p

namespace Family

variable {j u p} (h : Family j u p)
include h

omit [BridgeOK] in
theorem first : Reach.Plot H (fun z => outward (u z)) :=
  let g := h.fit 0 (by simp)
  SpansOK.plot_stretch g.horiz g.rate
    (fun z hz => ⟨(h.fit z hz).range, (h.fit z hz).secure⟩) h.pu.stress h.pu.state

theorem plays (i : Tier) (t : Knot.Plot (fun z => trim (u z) (p z) i)) :
    Crossing.Plot (fun z => play (u z) (p z) i) :=
  let g := h.fit 0 (by simp)
  BridgeOK.plot_stroke (g.here i) g.bound
    (fun z hz => ⟨(h.fit z hz).range, (h.fit z hz).suits i, (h.fit z hz).broad i.isLt.le⟩)
    (h.pp i) h.pu.stress t

theorem track {n} (hn : n ≤ numTiers) : Knot.Plot (fun z => trim (u z) (p z) n) := by
  refine tier_induction (P := fun n => Knot.Plot (fun z => trim (u z) (p z) n)) ?_ ?_ hn
  · simp only [trim_zero]; exact h.first.stop
  · intro i k
    simp only [trim_step]
    exact (h.plays i k).stop

theorem plot : Height.Plot (fun z => discrepancy (u z) (p z)) := by
  have g := h.fit 0 (by simp)
  have t := h.track le_rfl
  have e := SpansOK.plot_stretch g.vert g.rate
    (fun z hz => ⟨(h.fit z hz).range, (h.fit z hz).sent⟩) h.pu.stress t.data
  exact fun b x => (t.height b x).sub (e.start.height b x)

end Family

theorem Matched.plot {u p} (pu : Input.Plot u) (pp : Lineup.Plot p)
    (good : ∀ z, ‖z‖ < 1 → Matched (u z) (p z)) :
    Data.Plot (fun z => destination (u z) (p z)) ∧
    Voyage.Plot (fun z => journey (u z) (p z)) := by
  have h : Family numTiers u p := ⟨fun z hz => (good z hz).toFit, pu, pp⟩
  have g := h.fit 0 (by simp)
  have a := SpansOK.plot_adjust g.vert rfl g.rate
    (fun z hz => ⟨(h.fit z hz).range, (h.fit z hz).sent, (good z hz).tiny⟩)
    h.pu.stress (h.track le_rfl).data h.plot
  exact ⟨BridgeOK.plot_land (g.vert.node le_rfl) g.exit_gap g.rate
    (fun z hz => (good z hz).adjusted.1.stop) a.stop,
    h.first.routes, fun i => (h.plays i (h.track i.isLt.le)).route, a.routes⟩

end Trial
end Stitch

open Stitch
namespace Stitch
open Trial

/-! ## Calibration -/

variable [Scale] [Params]

namespace Calibration

/-- Amplitude ratio and actuator budget. -/
abbrev gain := de (-0.005)
/-- Mismatch budget after the first n tiers. -/
def budget (n : ℕ) := ‖amplitude n‖ ^ 2 * gain
/-- Scale of max admissible pulse amplitude. -/
def scale := ds (-0.86)

theorem amplitude_pos (n : ℕ) : 0 < ‖amplitude n‖ := by
  rw [amplitude, ds, norm_cpowN]
  exact Real.exp_pos _

theorem amplitude_ne (n : ℕ) : amplitude n ≠ 0 :=
  norm_pos_iff.mp (amplitude_pos n)

omit [Scale] in
theorem gain_le : gain ≤ 1 := by trop [d_big]

theorem fraction (n : ℕ) : ‖amplitude n / scale‖ < 1 := by
  rw [norm_div, div_lt_one (by unfold scale; trop)]
  rw [scale, ds, norm_cpowN]
  exact amplitude_lt n

theorem step_gain (n : ℕ) : ‖amplitude n / scale‖ ^ 2 * hSlim ≤ budget (n + 1) := by
  have e : ‖amplitude (n + 1)‖ = ‖amplitude n‖ * gain := by
    rw [amplitude, amplitude, ds, ds, gain, de, norm_cpowN, norm_cpowN, ← Real.exp_add]
    push_cast
    congr 1
    ring
  rw [budget, e, norm_div, scale]
  trop [d_big]

omit [Params] in
theorem constant (p : Lineup) : Lineup.Plot (fun _ => p) :=
  fun _ => ⟨Disc.const _, fun _ _ => Disc.const _⟩

omit [Params] in
theorem sharpen {R A B} {y : Height} (h : Height.Fits 1 R A y)
    (k : ∀ b x, ‖y b x‖ ≤ B) :
    Height.Fits 1 R B y :=
  fun b => Level.one (h b).ni (h b).rig (h b).radial (k b)

variable [Layout] [Pattern] [Routes] [Times] [KnotCrossingOperators] [Spans]

/-- Mismatch minus model. -/
def noise (u : Input) (p : Lineup) := discrepancy u p - p.effect

section
variable [Solver] [FeedPlan] [BridgeOK] [SpansOK]

/-- Budget an error change along a trial family, in height disk. -/
theorem shift {j u p} (h : Family j u p)
    {z} (hz : ‖z‖ < 1) :
    let f t := noise (u t) (p t)
    Height.Fits 1 (freq j) (‖z‖ * hSlim) (f z - f 0) ∧
      (f (-z) = f z → Height.Fits 1 (freq j) (‖z‖ ^ 2 * hSlim) (f z - f 0)) := by
  intro f
  have b t ht := (h.fit t ht).error
  have d := h.plot
  have g i x : BDisc (fun t => f t i x) hSlim := by
    have s : Disc (fun t => (p t).effect i x) := by
      simp only [Lineup.effect, Finset.sum_apply]
      exact Disc.sum _ (fun k _ => ((h.pp k).a.pow _).smul ((h.pp k).w i x))
    exact ((d i x).sub s).bdisc (fun t ht => ((b t ht) i).bound x)
  have z0 : ‖(0 : 𝓡)‖ < 1 := by simp
  have k : Height.Fits _ _ _ (f z - f 0) := (b z hz).sub (b 0 z0)
  exact ⟨sharpen k (fun i x => by
      simpa only [Pi.sub_apply, sub_zero] using (g i x).norm_sub_le hz z0),
    fun he => sharpen k (fun i x => Asymptotic.BDisc.quadratic
      (g i x) hz (congrFun (congrFun he i) x))⟩

/-- A successful match survives a tiny variation in input. -/
theorem freeze {u p} (hu : Input.Plot u)
    (h : ∀ z, ‖z‖ < 1 → (u z).Valid entrance) (hp : Matched (u 0) p)
    {z} (hz : ‖z‖ ≤ de (-400)) :
    Matched (u z) p := by
  have l : ‖z‖ < 1 := by trop [hz, d_big]
  have ft t ht : Fit numTiers (u t) p := { hp.toFit with valid := h t ht }
  have e := (shift ⟨ft, hu, constant p⟩ l).1
  simp only [noise, sub_sub_sub_cancel_right] at e
  have t := (e.mono zero_le_one (by trop [hz, d_big])).add hp.tiny
  rw [sub_add_cancel] at t
  exact ⟨ft z l, t⟩

end

/-- Chosen actuator for the next tier: cancel the mismatch by its model effect. -/
def w (i : Tier) (u : Input) (p : Lineup) : Height :=
  (-(amplitude i ^ 2)⁻¹) • discrepancy u p

/-- Insert this actuator at a tier, leaving amplitude variable. -/
def set (i : Tier) (u : Input) (p : Lineup) (a : 𝓡) : Lineup :=
  fun k => if k = i then ⟨a, w i u p⟩ else p k

/-- Insert the actuator at actual amplitude. -/
def activate (i : Tier) (u : Input) (p : Lineup) := set i u p (amplitude i)

theorem set_plot {i : Tier} {u : 𝓡 → Input} {p a} (hp : Lineup.Plot p)
    (hd : Height.Plot (fun z => discrepancy (u z) (p z))) (ha : Disc a) :
    Lineup.Plot (fun z => set i (u z) (p z) (a z)) := by
  intro k
  simp only [set]
  split
  · exact ⟨ha, fun b x => (Disc.const (-(amplitude i ^ 2)⁻¹)).smul (hd b x)⟩
  · exact hp k

/-- Idle lineup. -/
def idle : Lineup := fun _ => ⟨0, 0⟩

/-- Lineup tuned up to each tier. -/
def score (u : Input) : ℕ → Lineup := (march idle (fun i => activate i u)).1

variable [FeedPlan]

/-- Inductive goal: through first j tiers. Later tiers idle. Actuators small;
mismatch sufficiently small to proceed to the next tier. -/
structure Hit (j : ℕ) (u : Input) (p : Lineup) : Prop extends Fit j u p where
  actual : ∀ k : Tier, k.val < j → (p k).a = amplitude k
  size : ∀ k : Tier, Height.Fits 1 (freq k) gain (p k).w
  win : Height.Fits 1 (freq j) (budget j) (discrepancy u p)

namespace Hit

variable {i : Tier} {u p} (h : Hit i u p)
include h

theorem ready : Height.Fits 1 (freq i) gain (w i u p) :=
  (h.win.smul _).mono zero_le_one (by rw [budget]; trop [amplitude_pos i])

theorem advance {k : Tier} : (p k).Suits (i.val + 1) k :=
  let j := h.suits k
  ⟨j.amp, j.fits, fun e => j.idle (Nat.le_of_succ_le e)⟩

theorem stage {a} (ha : ‖a‖ ≤ de (-0.86)) :
    Fit (i.val + 1) u (set i u p a) := by
  refine ⟨h.toOutlook, i.isLt, h.valid, ?_⟩
  intro k
  simp only [set]
  split
  · subst k
    exact ⟨ha, h.ready.mono zero_le_one gain_le,
      fun e => False.elim ((Nat.lt_succ_self _).not_ge e)⟩
  · exact h.advance

theorem effect (a : 𝓡) : (set i u p a).effect = a ^ 2 • w i u p + p.effect := by
  rw [← sub_eq_iff_eq_add, Lineup.effect, Lineup.effect, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [set, ite_eq_left rfl]
    simp [Pulse.effect, (h.suits i).idle le_rfl]
  · intro k _ ne
    rw [set, ite_eq_right ne, sub_self]

variable [Solver] [BridgeOK] [SpansOK]

theorem even {a} (ha : ‖a‖ ≤ de (-0.86)) :
    noise u (set i u p (-a)) = noise u (set i u p a) := by
  rw [noise, noise, h.effect, h.effect, neg_sq]
  congr 1
  refine (h.stage (by simpa)).alike (h.stage ha).suits ?_
  intro k
  simp only [set]
  split
  · exact .inr (.inr rfl)
  · exact .inl rfl

/-- The new mismatch is exactly a noise change. -/
theorem change :
    discrepancy u (activate i u p) = noise u (set i u p (amplitude i)) - noise u (set i u p 0) := by
  have e : discrepancy u (set i u p 0) = discrepancy u p := by
    refine (h.stage (by trop)).alike (fun _ => h.advance) ?_
    intro k
    simp only [set]
    split
    · subst k
      exact .inr (.inl ⟨rfl, (h.suits i).idle le_rfl⟩)
    · exact .inl rfl
  have k : amplitude i ^ 2 • w i u p = -discrepancy u p := by
    rw [w, neg_smul, smul_neg, smul_inv_smul₀ (pow_ne_zero _ (amplitude_ne i))]
  rw [noise, noise, h.effect, h.effect, k, e, zero_pow (by decide), zero_smul, activate]
  abel

/-- Improve mismatch by activating the next tier. Evenness in amplitude
lets us get the necessary quadratic gain on noise change. -/
theorem next : Hit (i.val + 1) u (activate i u p) where
  toFit := h.stage (amplitude_lt i).le
  actual k hk := by
    simp only [activate, set]
    split
    · subst k; rfl
    next ne => exact h.actual _ ((Nat.le_of_lt_succ hk).lt_of_ne (Fin.val_ne_of_ne ne))
  size k := by
    simp only [activate, set]
    split
    · subst k; exact h.ready
    · exact h.size _
  win := by
    -- Vary amplitude analytically on the larger disk.
    have r := (shift (u := fun _ => u) (p := fun z => set i u p (z * scale))
      ⟨fun z hz => h.stage (by unfold scale; trop [hz]),
        ⟨fun _ => Disc.const _, Disc.const _⟩,
        set_plot (constant p) (fun _ _ => Disc.const _) (Disc.id.mul (Disc.const _))⟩
      (fraction i)).2
    have ne : scale ≠ 0 := norm_pos_iff.mp (by unfold scale; trop)
    simp only [neg_mul, zero_mul, div_mul_cancel₀ _ ne] at r
    rw [h.change]
    exact (r (h.even (amplitude_lt i).le)).mono zero_le_one (step_gain i)

end Hit

section
variable [Solver] [BridgeOK] [SpansOK]

variable (o : Outlook)
include o

theorem base {u} (h : Input.Valid entrance u) : Hit 0 u idle := by
  have s : idle.Suits 0 := fun _ => ⟨show ‖(0 : 𝓡)‖ ≤ _ from by trop,
    Height.Fits.zero zero_le_one zero_le_one, fun _ => rfl⟩
  have f : Fit 0 u idle := ⟨o, Nat.zero_le _, h, s⟩
  refine ⟨f, fun _ lt => False.elim ((Nat.not_lt_zero _) lt),
    fun _ => Height.Fits.zero zero_le_one (by trop), ?_⟩
  have r := f.error
  simp only [Lineup.effect, idle, Pulse.effect, smul_zero, Finset.sum_const_zero, sub_zero] at r
  exact r.mono zero_le_one (by
    rw [budget, amplitude, Nat.cast_zero, mul_zero, sub_zero]
    trop [d_big])

theorem hit {u} (h : Input.Valid entrance u) {n} (hn : n ≤ numTiers) :
    Hit n u (score u n) := by
  refine tier_induction (P := fun n => Hit n u (score u n)) ?_ ?_ hn
  · rw [score, (march _ _).property.1]
    exact base o h
  · intro i hi
    rw [score, (march _ _).property.2 i]
    exact hi.next

theorem score_plot {u} (pu : Input.Plot u) (h : ∀ z, ‖z‖ < 1 → (u z).Valid entrance)
    {n} (hn : n ≤ numTiers) :
    Lineup.Plot (fun z => score (u z) n) := by
  refine tier_induction (P := fun n => Lineup.Plot (fun z => score (u z) n)) ?_ ?_ hn
  · simp only [score, (march _ _).property.1]
    exact constant _
  · intro i hi
    simp only [score, (march _ _).property.2 i]
    exact set_plot hi (Family.plot ⟨fun z hz =>
      (hit o (h z hz) i.isLt.le).toFit, pu, hi⟩) (Disc.const _)

end

end Calibration

/-! ## Control readout and voyages -/

open Calibration BoundedContinuousFunction

/-- Package an actuator function in the space used by the controls. -/
def wrap (y : AsymptoticVector2 → 𝓡) : AsymptoticVector2 →ᵇ 𝓡 :=
  Function.invFun (fun f : AsymptoticVector2 →ᵇ 𝓡 => (f : AsymptoticVector2 → 𝓡)) y

omit [Params] in
theorem wrap_eq {R A y} (hr : 0 < R) (h : Level 1 R A y) :
    (wrap y : AsymptoticVector2 → 𝓡) = y :=
  Function.invFun_eq ⟨ofNormedAddCommGroup y
    (continuousOn_univ.mp (h.reg hr).continuousOn) _ h.bound, rfl⟩

theorem control_plot {c} (hc : Disc c) : Lineup.Plot (lineup ∘ c) :=
  fun i => ⟨Disc.const _, fun b x => ((hc.apply i).apply b).map (evalCLM 𝓡 x)⟩

omit [Scale] in
theorem freq_pos (n : ℕ) : 0 < freq n :=
  zero_lt_one.trans (one_lt_freq _)

theorem budget_final : budget numTiers ≤ de (-390) := by
  rw [budget, amplitude, numTiers]
  push_cast
  trop [d_big]

variable [FeedPlan] [Layout] [Pattern] [Routes] [Times] [KnotCrossingOperators] [Spans]

/-- Control selection and tuned solve. -/
abbrev rigging : Rigging where
  tune u i b := wrap ((score u numTiers i).w b)
  runs u c := Matched u (lineup c)
  send u c := destination u (lineup c)

/-- Voyage from a match. -/
abbrev sail : Sail where
  voyage u c := journey u (lineup c)

attribute [local instance] rigging sail

variable [Solver] [BridgeOK] [SpansOK]

variable (o : Outlook)
include o

theorem tuned_lineup {u} (h : Input.Valid entrance u) :
    lineup (tune u) = score u numTiers := by
  funext i
  have k := hit o h le_rfl
  have a := k.actual i i.isLt
  have w : (tune u).actuator i = (score u numTiers i).w :=
    funext (fun b => wrap_eq (freq_pos _) (k.size i b))
  rw [lineup, ← a, w]

theorem matched {u} (h : Input.Valid entrance u) : Matched u (lineup (tune u)) := by
  rw [tuned_lineup o h]
  have k := hit o h le_rfl
  exact ⟨k.toFit, k.win.mono zero_le_one budget_final⟩

theorem tuned : Tuned where
  runs_valid _ _ h := h.valid
  runs_good _ _ h i b := ((h.suits i).fits b).actuator (freq_pos _)
  tune_tiny u h i b := by
    have k := hit o h le_rfl
    rw [← tuned_lineup o h] at k
    have l := k.size i b
    exact ((l.smul ((ds (-0.005))⁻¹)).mono zero_le_one (by trop)).actuator (freq_pos _)
  tune_disc u pu h := by
    apply Disc.pi
    intro i
    apply Disc.pi
    intro b
    apply (disc_iff_family (evalCLM 𝓡) (fun _ _ => norm_le_of_nonempty)).mpr
    intro x
    refine ((score_plot o pu h le_rfl i).w b x).congr ?_
    intro z hz
    dsimp only
    rw [← tuned_lineup o (h z hz)]
    rfl
  runs_tune _ h := matched o h
  runs_frozen _ pu h _ hz := freeze pu h (matched o (h 0 (by simp))) hz
  send_splits _ _ h := (Matched.safe h).splits
  send_guard _ _ h := (Matched.safe h).guard
  send_plot _ _ pu pc h := (Matched.plot pu (control_plot pc) h).1

omit o in
theorem sails : Sails where
  pass h := Matched.pass h
  plot pu pc h := (Matched.plot pu (control_plot pc) h).2

end Stitch

public theorem calibrate :
    WStep (LayoutOK PatternOK RoutesOK Times BridgeOK SpansOK) (Rigging Sail Tuned : Sails) := by
  filter_upwards with p
  intros
  exact ⟨rigging, sail, tuned Trial.outlook, sails⟩

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
