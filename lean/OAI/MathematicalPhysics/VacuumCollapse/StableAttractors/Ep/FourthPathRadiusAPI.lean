module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadius
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Goal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadius -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan.FourthRaysFreq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysKnots -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Epoch.EpochBundle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMarginSat -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims

-- internal

/-!
# Bend neighborhoods

We choose the subpower radius small compared to nominal placement margins.
Exclusion is needed also after a forward release (EBad), with the radius already
fixed; here `bendGoal` encodes a support set for that use.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section
open scoped VDom VPrice
open Fourth Scan

@[expose] public section

variable [Epoch]

/-- The union, over bends with a given upper bound on remaining duration,
of a neighborhood of the bend and forward ruling releases. -/
def bendGoal [Cur] (d : ℝ) : Set (X 4) :=
  {p | ∃ w ∈ bends, w.remaining ≤ d * b * Real.log K.val ∧
    (dist p w.pt ≤ 20 * bendRadius ∨
      ∃ l ∈ Region.interior.rulings, ∃ u ∈ l.times, ∃ v ∈ l.times,
        dist (l.pt u) w.pt ≤ 20 * bendRadius ∧
        u ≤ v + bendRadius ∧ dist p (l.pt v) ≤ bendRadius)}

/-- At the chosen radius: separation, wedge margins, and exclusion
between entry rays and bend releases across a duration gap. -/
structure BendZones : Prop where
  margin : Margin bendRadius
  cv : Cv bendRadius 0
  separate : Ev (∀ v ∈ bends, ∀ w ∈ bends,
    v ≠ w → 100 * bendRadius ≤ dist v.pt w.pt)
  inside : Ev (∀ w ∈ bends, Metric.closedBall w.pt (100 * bendRadius) ⊆ Wpunct 20)
  entryInside {x : ℋ Node} {t : ℝ} : EntryRay t x →
    ∃ δ : ℋ ℝ, Margin δ ∧ Ev (Metric.closedBall x.pt δ ⊆ Wpunct 20)
  entryGap {x : ℋ Node} {d t : ℝ} : EntryRay t x →
    d ≤ t - 0.00001 → Ev (∀ p ∈ bendGoal d, bendRadius ≤ dist x.pt p)

end

-- begin internal

namespace Bias
open scoped Dominance Epoch EvRW Price

open Kit
local notation "I" => Region.interior.scene

/-!
## Nominal encounters

"Contact" is equality up to a power error. By placement, if a cast
(non-rule, on its specified interval) contacts a ruling at a live point,
this can only be at the ruling's origin.
-/

epoch_bundle Desk where
  rate := Scan.rates
  wedge := Ep.wedges
  space := Kit.spacing
  room := Ep.flatStation_roomy

attribute [local instance] Desk.rate

variable [Epoch]

theorem ruling {l : ℋ Ruling} (h : Ev (l ∈ Region.interior.rulings)) :
    ∃ m : ℋ Lens, Ev m.Ok ∧ Ev (l = m.ruling .interior) := by
  simpa only [Ev.exists_iff, Ev.and_iff] using h.mono Region.mem_rulings.mp

theorem bends_lens {w : ℋ Bend} (h : Ev (w ∈ bends)) :
    ∃ m : ℋ Lens, Ev m.Ok ∧ Ev (m.bend = w) := by
  simpa only [Ev.exists_iff, Ev.and_iff] using h.mono mem_bends.mp

variable [Desk]

theorem future_space {c : ℋ Cast} {t : ℋ ℝ} (h : Cast.Here c t)
    (hn : Ev (¬ c.Printing)) (ht : ¬ K.Lo 0 (min 0 (t - c.u))) :
    Spacious (c.pt t) :=
  Spacious.future Desk.space h hn (by vdom [ht, Desk.room.wide.time])

theorem contact {l : ℋ Lens} {c : ℋ Cast} {s t : ℋ ℝ}
    (hl : Cast.Here (.rule l) s)
    (hc : Cast.Here c t) (hn : Ev (¬ c.Rule)) (far : Spacious (c.pt t))
    (meet : Close (c.pt t) ((Cast.rule l).pt s)) : Close (c.pt t) l.pt :=
  (far.contact Desk.space Desk.wedge.toRims hc (by vdom) hl meet
    (hn.mono fun h e => h ⟨_, e⟩)).1

/-! ## Selection of margins

First choose τ such that a free path between points within O(τ) of
bends enforces the ordering of remaining times, by the contact
case. Then σ smaller: chasing forward along a ruling from near a bend,
to end near a cast, leaves the cast point within τ of that bend.
This is obtained again by underspill. For applying to peeling we also
choose a clearance for rulings outside σ (necessarily even smaller
than σ). Only σ itself becomes part of the propagation setup.
-/

theorem center_inside {w : ℋ Bend} (hw : Ev (w ∈ bends)) :
    ∃ δ : ℋ ℝ, Margin δ ∧ Ev (Metric.closedBall w.pt δ ⊆ Wpunct 20) := by
  obtain ⟨m, h, e⟩ := bends_lens hw
  obtain ⟨C, pos, a⟩ := Desk.space.atlas_pos
  evrw [← e]
  apply Desk.wedge.inside (levN 20) (by norm_num)
  · evt [a, h]
    exact (a.knot (k := .bend m) h).inside.trans (neg_nonpos.mpr (inv_pos.mpr pos).le)
  · exact (Spacious.knot Desk.space (k := .bend m) h).off

theorem get_room {τ : ℋ ℝ} (hs : ¬ K.Lo 0 τ) : Ev (Room τ) := by
  refine Ev.imp_iff.mp (Ev.imp_iff.mp (Ev.imp_iff.mp (Ev.all Room.mk) ?sep) ?inside) ?link
  case sep =>
    refine Ev.forall_imp.mpr fun v hv => Ev.forall_imp.mpr fun w hw => ?_
    obtain ⟨m, h₁, e₁⟩ := bends_lens hv
    obtain ⟨n, h₂, e₂⟩ := bends_lens hw
    evrw [← e₁, ← e₂]
    refine Ev.imp_iff.mpr fun hne => ?_
    by_contra he
    have meet : Close m.bend.pt n.bend.pt := by vdom [he, hs]
    have z := Desk.space.wiring.knot (a := Knot.bend m) (b := Knot.bend n) h₁ h₂ meet
    apply Ev.not_iff.mp hne
    evt [z]
    rw [Knot.bend.inj z]
  case inside =>
    refine Ev.forall_imp.mpr fun w hw => ?_
    obtain ⟨δ, m, h⟩ := center_inside hw
    have hd : Ev (100*τ ≤ δ) := by vdom [hs, m.1, m.2]
    evt [hd, h]
    exact (Metric.closedBall_subset_closedBall hd).trans h
  case link =>
    simp only [Ev.forall_iff, Ev.imp_iff]
    intro v hv w hw x y hf hx hy
    have free : PFree I x y := ⟨τ, hs, hf⟩
    obtain ⟨-, ord⟩ := Rates.bends free.reach hv hw
      (by vdom [hs, hx]) (by vdom [hs, hy])
    evt [ord]
    price only [ord]

theorem get_pursuit {σ τ : ℋ ℝ} (mt : Margin τ) (hs : ¬ K.Lo 0 σ) :
    Ev (Pursuit σ τ) := by
  refine Ev.forall_imp.mpr fun w hw => Ev.forall_imp.mpr fun l hl => ?_
  obtain ⟨m, hm, e⟩ := bends_lens hw
  obtain ⟨n, hj, e'⟩ := ruling hl
  evrw [← e, e']
  refine Ev.forall_imp.mpr fun u hu => Ev.forall_imp.mpr fun v hv =>
    Ev.imp_iff.mpr fun au => Ev.imp_iff.mpr fun ord =>
    Ev.forall_imp.mpr fun c hc => Ev.imp_iff.mpr fun hn =>
    Ev.forall_imp.mpr fun t ht => Ev.imp_iff.mpr fun av => ?_
  -- Meeting the bend forces us onto its own ruling.
  have a : Close ((Cast.rule n).pt u) (Knot.bend m).pt := by
    change Ev (dist ((Cast.rule n).pt u) (Knot.bend m).pt ≤ _) at au
    vdom [au, hs]
  have z := Desk.space.silence.knot (rule_here hj hu) (a := Knot.bend m) hm a
  have ze := z.mono Knot.bend.inj
  evrw [ze] at a
  -- Further contact with a non-rule cast is spacious and also at the bend.
  have when_ : Close u (Cast.rule n).u := by
    change Close (((Cast.rule n).pt u) 0) ((Knot.bend n).pt 0)
    vdom [a]
  have far := future_space (rule_here hj hv) rule_not_printing (by vdom [when_, ord, hs])
  change Ev (dist (c.pt t) ((Cast.rule n).pt v) ≤ _) at av
  have meet : Close (c.pt t) ((Cast.rule n).pt v) := by vdom [av, hs]
  have near := contact (rule_here hj hv) ⟨hc, ht⟩ hn (far.move Desk.wedge.toRims meet) meet
  evrw [ze]
  change Ev (dist (c.pt t) n.pt ≤ τ)
  vdom [near, mt.1, mt.2]

theorem choice : Choice bendRadius := by
  refine Classical.epsilon_spec (p := Choice) ?_
  obtain ⟨τ, m, -, r⟩ := Margin.saturate_ev (P := Room) fun _ _ => get_room
  obtain ⟨σ, m', cv, q⟩ := Margin.saturate_ev (P := fun σ => σ ≤ τ ∧ Pursuit σ τ)
    (fun _ _ hs => Ev.and_iff.mpr ⟨by vdom [m.1, m.2, hs], get_pursuit m hs⟩)
  exact ⟨σ, m', cv, τ, m, r, Ev.and_iff.mp q⟩

/-! ## PFree endpoints

At a PTurn take the fan direction it represents and change our start
to the exact launch from the bend (matching frequency). This is just
a jump of power size. Thus at a free-linked event in the past or
future as in Entry or Peel, shadow gives contact with a point of this
fan. We can arrange respectively nonpositive and nonnegative time
offsets by the power-ordering property.
-/

def launch [Cur] (c : Cast) : Node := (c.u, c.z)

theorem launch_ok {c : ℋ Cast} (hc : Ev c.Ok) : Ev (launch c).ok := by
  refine (Desk.space.cast_unit hc).mono ?_
  intro _ h
  change (launch c).freq = 1 at h
  unfold Node.ok
  rw [h]; norm_num

theorem start_fan {x : ℋ Node} {w : ℋ Bend} (h : PTurn I w x x) :
    ∃ c : ℋ Cast, Ev c.Ok ∧ Ev (¬ c.Stem) ∧ Ev (¬ c.Rule) ∧ Ev (¬ c.Printing) ∧
      PJump ((launch c).dil x.freq) x := by
  obtain ⟨l, hl, e⟩ := bends_lens h.mem
  evrw [← e] at h
  obtain ⟨p, hp, d⟩ := h.left_fan
  change Ev (∃ θ ∈ Set.Icc 0 1, (Cast.fan l θ).z.2 = p) at hp
  simp only [Ev.exists_iff, Ev.and_iff] at hp
  obtain ⟨θ, t, e'⟩ := hp
  let c : ℋ Cast := .fan l θ
  have ok : Ev c.Ok := hl.and t
  refine ⟨c, ok, .all ?_, .all ?_, .all ?_, ?_⟩
  · rintro _ ⟨_, _, e⟩; cases e
  · rintro _ ⟨_, e⟩; cases e
  · rintro _ ⟨_, _, e, _⟩; cases e
  apply PJump.symm
  apply pjump_iff.mpr
  refine ⟨h.left, (h.left.and (launch_ok ok)).mono
    (fun ⟨a, b⟩ => Node.ok_dil b a.pos), ?_⟩
  obtain ⟨_, a⟩ := Desk.space.atlas
  have gap : Ev (x.gap ((launch c).dil x.freq) =
      max (dist x.pt l.bend.pt) (max (dist x.dir p) 0)) := by
    evt [a, ok, h.left, e'] with a o ox ep
    have one : (launch c).freq = 1 := (a.flight o).unit
    have pt : ((launch c).dil x.freq).pt = l.bend.pt := (a.flight o).launch
    have dir : (launch c).dir = p := by
      rw [Node.dir, one, inv_one, one_smul]
      exact ep
    rw [Node.gap_max, pt, Node.dir_dil _ ox.pos, dir, Node.lf, Node.lf,
      Node.freq_dil _ ox.pos, one, mul_one, sub_self, abs_zero]
  vdom [gap, d, h.left_pt]

omit [Epoch] [Desk] in
theorem time_adj {s t : ℋ ℝ} (h : K.Mag 0 (Real.exp t))
    (he : ¬ K.Lo 0 (s-t)) : K.Mag 0 (Real.exp s) := by
  have a : K.Mag 0 (Real.exp (s-t)) := K.mag_exp_zero (by vdom [he])
  simpa only [zero_add, sub_add_cancel] using a.exp_add h

theorem carried {x : ℋ Node} {c : ℋ Cast} (hc : Ev c.Ok) {k : ℋ ℝ}
    (hk : Ev (0 < k))
    (h : PJump (flow (I).g x.t ((launch c).dil k)) x) {t : ℋ ℝ}
    (ht : Close t x.t) : Close (c.pt t) x.pt := by
  obtain ⟨_, a⟩ := Rates.reg .interior
  have e : Ev ((flow (I).g x.t ((launch c).dil k)).pt = c.pt x.t) := by
    evt [launch_ok hc, a, hk] with o a hk
    rw [flow_dil a o hk]; rfl
  vdom [h.pt, e, (Desk.space.cast_close hc ht).1]

theorem entry_contact {x : ℋ Node} {d : ℝ} (hx : EntryRay d x) :
    (∃ δ : ℋ ℝ, Margin δ ∧ Ev (Metric.closedBall x.pt δ ⊆ Wpunct 20)) ∧
    ∃ (c : ℋ Cast) (t : ℋ ℝ), Cast.Here c t ∧ Ev (¬ c.Rule) ∧ Close (c.pt t) x.pt := by
  obtain ⟨_, y, -, turn, f, dur⟩ := hx
  obtain ⟨c, hc, ns, nr, np, j⟩ := start_fan turn
  have time : ¬ K.Lo 0 (c.u - y.t) := j.time
  have dh : K.Mag 0 (Real.exp (c.u - x.t)) := time_adj dur (by vdom [time])
  let t : ℋ ℝ := min x.t c.u
  have tt : Close t x.t := by unfold t; vdom [time, f.forward]
  have near := carried hc turn.left
    ((f.trans j.symm.free).shadow_back (Rates.reg _) dh) tt
  -- The fan runs at least this far back and stays live there.
  obtain ⟨_, pos, a⟩ := Desk.space.cast_flight hc
  have has : Ev (c.Has t) := by
    evt [a, ns]
    have z := a.exit (levN 20)
    refine z.has _ (le_trans (min_le_right ..) ?_) (fun h => (ns h).elim)
    price only [z.start, inv_pos.mpr pos]
  refine ⟨?_, c, t, ⟨hc, has⟩, nr, near⟩
  have off : OffAxis (c.pt t) := by
    apply (Desk.space.depth.axis (c := c) ⟨hc, has⟩ np).mp
    apply (Desk.space.depth.live_iff ⟨hc, has⟩).mpr
    have fwd : K.Mag 0 (Real.exp (c.u - t)) := time_adj dh (by vdom [tt])
    simpa only [neg_zero, ← Real.exp_neg, neg_sub] using fwd.inv
  have past : Ev (Cyl.gap (station.H .inner) (c.pt t) ≤ 0) :=
    a.mono fun a => a.past _ (min_le_right ..)
  obtain ⟨δ, m, ball⟩ := Desk.wedge.inside (levN 20) (by norm_num) past off
  refine ⟨(1/2)*δ, m.mul (by norm_num) (by norm_num), ?_⟩
  have v : Ev ((1/2)*δ + dist x.pt (c.pt t) ≤ δ) := by vdom [near, m.1, m.2]
  evt [v, ball]
  exact (Metric.closedBall_subset_closedBall' v).trans ball

theorem peel_contact {x : ℋ Node} {d : ℝ} (hx : PeelRay d x)
    (hw : Ev (x.pt ∈ work 58)) :
    Spacious x.pt ∧ ∃ (c : ℋ Cast) (t : ℋ ℝ), Cast.Here c t ∧ Ev (¬ c.Rule) ∧
      Ev (¬ c.Printing) ∧ Ev (c.u ≤ t) ∧ Close (c.pt t) x.pt := by
  obtain ⟨_, y, -, turn, f, dur⟩ := hx
  obtain ⟨c, hc, ns, nr, np, j⟩ := start_fan turn
  have time : ¬ K.Lo 0 (c.u - y.t) := j.time
  have dh : K.Mag 0 (Real.exp (x.t - c.u)) := time_adj dur (by vdom [time])
  let t : ℋ ℝ := max x.t c.u
  have tt : Close t x.t := by unfold t; vdom [time, f.forward]
  have near := carried hc turn.left
    ((j.free.trans f).shadow (Rates.reg _) dh) tt
  obtain ⟨_, pos, a⟩ := Desk.space.cast_flight hc
  have has : Ev (c.Has t) := by
    -- Still on the fan, by work margin.
    have hw' : Ev (c.pt t ∈ work 60) := by
      obtain ⟨_, hc, bd⟩ := Scale.not_lo_iff.mp near
      exact Desk.wedge.toRims.work_near (levN 58) (levN 60) (by norm_num) hw (by vdom [bd]) hc
    evt [a, ns, hw']
    have z := a.exit (levN 60)
    exact z.has _ (le_add_of_le_of_nonneg ((z.work_iff _).mp hw')
      (inv_pos.mpr pos).le) (fun h => (ns h).elim)
  have u : Ev (c.u ≤ t) := Ev.all (le_max_right ..)
  refine ⟨?_, c, t, ⟨hc, has⟩, nr, np, u, near⟩
  exact (future_space ⟨hc, has⟩ np (by vdom [u])).move Desk.wedge.toRims (by vdom [near])

/-! ## Entry gap -/

omit [Desk] in
theorem to_room {τ : ℋ ℝ} (m : Margin τ) {x y : ℋ Node} (f : PFree I x y) :
    Ev (Free I τ x y) := by
  obtain ⟨ε, s, f⟩ := f
  have a : Ev (ε ≤ τ) := by vdom [s, m.1, m.2]
  evt [f, a]
  exact f.mono a

omit [Desk] in
theorem b_pos : 0 < b :=
  mul_pos (Epoch.tiny_pos _) (by have := κ_pos; unfold Ep.s; positivity)

theorem zones : BendZones := by
  obtain ⟨m, cv, τ, m', room, le, pursuit⟩ := choice
  refine ⟨m, cv, ?_, ?_, ?_, ?_⟩
  · evt [room, le]
    intro v hv w hw ne
    price only [le, room.separate _ hv _ hw ne]
  · evt [room, le]
    intro w hw
    exact (Metric.closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_left le (by norm_num))).trans (room.inside _ hw)
  · intro x t h
    exact (entry_contact h).1
  -- Entry gap: pursuit localizes the start if near a release.
  -- Thus remaining times are ordered.
  intro x d e h he
  obtain ⟨c, t, hc, hn, z⟩ := (entry_contact h).2
  have close : Ev (dist (c.pt t) x.pt ≤ bendRadius) := by vdom [m.1, m.2, z]
  obtain ⟨w, y, late, turn, f, -⟩ := h
  have near : Ev (dist y.pt w.pt ≤ 100*τ) := by vdom [turn.left_pt, m'.1, m'.2]
  have lt : d < e := by linarith only [he]
  have kp : Ev (1 < K.val) := by dominance only
  evt [room, le, pursuit, hc.ok, hc.has, hn, close, late, turn.mem, to_room m' f, near, kp]
    with room le pursuit ho ht hn close late hw f near kp
  intro p hp
  by_contra! tiny
  obtain ⟨v, hv, early, side⟩ := hp
  have gap : v.remaining < w.remaining := lt_of_le_of_lt early
    (lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right lt b_pos)
      (Real.log_pos kp)) late)
  refine gap.not_ge (room.link _ hv _ hw _ _ f ?_ near)
  rcases side with g | ⟨l, hl, u, hu, u', hu', r, ord, endp⟩
  · vprice only [tiny, g, le]
  · have a := pursuit _ hv _ hl _ hu _ hu' r ord _ ho hn _ ht
      (by vprice only [tiny, endp, close])
    vprice only [le, close, a]

/-! ## Peel locus

Uniform angle-independent estimate. Turns near the end of the wire
can shed fields whose last short propagation tube is contained in
this locus, after restriction to work 20. Outside bend neighborhoods
the endpoint itself clears rulings by the same margin.
-/

def Peeling (ε : ℋ ℝ) : Prop :=
  ∀ x : ℋ Node,
    PeelRay 1.025 x → Ev (x.pt ∈ work 58) →
    ∀ y : ℋ (X 4), Ev (dist y x.pt ≤ ε) →
      (Ev (y ∈ work 20) → PeelZone bendRadius y) ∧
      (¬ NearAny bendRadius y → Ev (Away Region.interior.rulings ε x.pt))

def collar [Cur] (ε : ℝ) : Prop :=
  ∀ c : Cast, c.Ok → ¬ c.Rule → ¬ c.Printing →
    ∀ t, c.Has t → c.u ≤ t →
      ∀ l ∈ Region.interior.rulings, ∀ v ∈ l.times,
        dist (l.pt v) (c.pt t) ≤ 4*ε →
          ∃ w ∈ bends, dist (c.pt t) w.pt ≤ bendRadius / 2

theorem get_collar {ε : ℋ ℝ} (h : ¬ K.Lo 0 ε) : Ev (collar ε) := by
  refine Ev.forall_imp.mpr fun c hc => Ev.imp_iff.mpr fun hn => Ev.imp_iff.mpr fun hnp =>
    Ev.forall_imp.mpr fun t ht => Ev.imp_iff.mpr fun u =>
    Ev.forall_imp.mpr fun l hl => ?_
  obtain ⟨m, hm, e⟩ := ruling hl
  evrw [e]
  refine Ev.forall_imp.mpr fun v hv => Ev.imp_iff.mpr fun d => ?_
  change Ev (dist ((Cast.rule m).pt v) _ ≤ _) at d
  have space := future_space ⟨hc, ht⟩ hnp (by vdom [u])
  have meet := contact (rule_here hm hv) ⟨hc, ht⟩ hn space (by vdom [h, d])
  have ok : Ev (dist (c.pt t) m.pt ≤ bendRadius / 2) := by
    vdom [meet, choice.1.1, choice.1.2]
  evt [hm, ok]
  exact ⟨m.bend, mem_bends.mpr ⟨_, hm, rfl⟩, ok⟩

theorem peel_late {x : ℋ Node} (hx : PeelRay 1.025 x)
    {y : ℋ (X 4)} (hy : Ev (dist y x.pt ≤ bendRadius)) (h : NearAny (3*bendRadius) y) :
    NearBend 1.025 (4*bendRadius) y := by
  obtain ⟨v, z, late, turn, f, -⟩ := hx
  obtain ⟨-, -, τ, m, room, le, -⟩ := choice
  have at_v : Ev (dist z.pt v.pt ≤ 100*τ) := by vdom [m.1, m.2, turn.left_pt]
  evt [turn.mem, at_v, to_room m f, room, le, hy, h, late] with hv hz f room le hy h late
  obtain ⟨w, hw, d⟩ := h
  have earlier := room.link _ hv _ hw _ _ f hz (by vprice only [d, le, hy])
  exact ⟨w, hw, earlier.trans late, by vprice only [d]⟩

omit [Desk] in
theorem clear_haze {ε : ℋ ℝ} (m : Margin ε)
    {x : ℋ (X 4)} (ax : AxisClear x) (away : Ev (Away Region.interior.rulings ε x)) :
    Clear x := by
  obtain ⟨δ, p, q, u⟩ := ax
  refine ⟨min δ ε, ?_, ?_, ?_⟩
  · vdom [p, m.pos]
  · vdom [p, q, m.pos, m.2]
  · evt [u, away]
    rintro _ (a | ⟨_, b, _, c, rfl⟩)
    · exact min_le_of_left_le (u _ a)
    · exact min_le_of_right_le (away _ b _ c)

theorem peeling_here :
    ∃ ε : ℋ ℝ, Margin ε ∧ ∀ ν : ℋ ℝ, Ev (ν ≤ ε) → Peeling ν := by
  obtain ⟨ε, m, cv, cl⟩ := Margin.saturate_ev (P := fun ε => ε ≤ bendRadius / 10 ∧ collar ε)
    fun _ _ h => Ev.and_iff.mpr ⟨by vdom [h, choice.1.1, choice.1.2], get_collar h⟩
  refine ⟨ε, m, ?_⟩
  intro ν le x hx hw y hy₀
  have hy : Ev (dist y x.pt ≤ ε) := (hy₀.and le).mono fun h => h.1.trans h.2
  obtain ⟨s, c, t, hc, n, np, u, z⟩ := peel_contact hx hw
  have small : Ev (dist (c.pt t) x.pt ≤ ε) := by vdom [z, m.1, m.2]
  have clear (h : ¬ NearAny bendRadius y) :
      Ev (Away Region.interior.rulings (2*ε) x.pt) := by
    unfold NearAny at h
    evt [cl, hc.ok, n, np, hc.has, u, hy, small, Ev.not_iff.mpr h] with cl o n np g u hy small h
    intro l hl v hv
    by_contra! q
    obtain ⟨w, w₁, w₂⟩ := cl.2 _ o n np _ g u _ hl _ hv (by vprice only [small, q])
    exact h ⟨w, w₁, by vprice only [cl.1, w₂, small, hy]⟩
  constructor
  · intro yw
    have r := s.move_small Desk.wedge.toRims (y := y) (by vdom [hy, cv_zero_iff.mp cv])
    have yp := Desk.wedge.away_cavity (levEv 20) yw
      (fun h => by
        unfold Spacious at r
        vdom! [r, cv_zero_iff.mp h])
    have ax : AxisClear y := (Desk.wedge.off_iff _ (levEv 55)).mp r.off
    refine ⟨?_, ax, ?_, peel_late hx (by vdom [hy, cl.mono And.left])⟩
    · exact yp.mono fun h => Wpunct_subset _ h
    · intro h
      apply clear_haze m ax
      evt [clear h, hy] with a hy
      intro l hl v hv
      vprice only [hy, a _ hl _ hv]
  · intro h
    evt [clear h, le, m.pos] with a le p
    intro l hl v hv
    price only [a _ hl _ hv, le, p]

end Bias

-- end internal

public section

theorem bendZones : Usually BendZones := /-impl-/ Bias.Desk.usually.mono (by
  intro _ h
  exact Bias.zones)

variable [Epoch]

/-- Bend-localized support may use a special erasure, with release
support still in `bendGoal` and thus still separated from early entry. -/
theorem BendZones.release (h : BendZones)
    (inc : Ev (Wpunct 20 ⊆ Wpunct 46))
    {S : ℋ (Set (X 4))} {d : ℝ}
    (hs : ∀ p : ℋ (X 4), Ev (p ∈ S ∩ wedge 43) → NearBend d (10 * bendRadius) p) :
    Bad.MacroStart S ∧ Bad.Admits S (bendGoal d) := /-impl-/ by
  have pos := h.margin.pos
  constructor
  · intro p hp
    refine ⟨bendRadius, ⟨pos, h.margin.2⟩, ?_⟩
    evt [hs p hp, h.inside, inc] with hb wi inc
    obtain ⟨w, hw, _, ww⟩ := hb
    intro x hx
    apply inc
    apply wi w hw
    rw [Metric.mem_closedBall] at hx ⊢
    vprice only [ww, hx]
  constructor
  · refine Ev.forall_imp.mpr fun p hp => ?_
    evt [hs p hp] with hb
    obtain ⟨w, hw, ht, ww⟩ := hb
    exact ⟨w, hw, ht, .inl (by vprice only [ww])⟩
  · have halo {x y : ℋ (X 4)} (ht : Bad.Touch x y) :
        Ev (dist x y ≤ bendRadius) := by
      have t : ¬ K.Lo 0 (x-y) := Scale.not_lo_iff.mpr ht
      vdom [pos, h.margin.2, t]
    intro p q l hp _ hl p' q' ord segment
    have tm : Ev (p 0 ≤ q 0 + bendRadius) := by
      rcases ord with t | t
      · vdom [t, pos]
      · vdom [halo t]
    evt [hs p hp, hl, halo p', halo q', tm, segment] with hb hl p' q' tm seg
    obtain ⟨w, hw, ht, ww⟩ := hb
    refine ⟨w, hw, ht, .inr ⟨l, hl, p 0, (seg _ Set.left_mem_uIcc).1, q 0,
      (seg _ Set.right_mem_uIcc).1, ?_, tm, q'⟩⟩
    vprice only [ww, p']

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
