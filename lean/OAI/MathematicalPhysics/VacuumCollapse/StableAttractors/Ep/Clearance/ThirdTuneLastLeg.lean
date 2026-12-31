module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneClearance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryRoomy

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board

/-!
# The last leg

Clearance for all stems near their gate, and on the free stretch
of a non-wire stem from its gate on (including the extension after
a wire reception). The key separation claim is quietness: missing
the visible part of the rulings, by kit spacing. Ordinary stems
then have a clear window to the host metric; the printing ones
have lower order comparison on an H^(-.01)-tube.
Here, "printing" means this port must send into the print box.
See `Guide.dry_clear`, `Guide.tube_clear`, and (for precise
aiming of the print rays) `Guide.sharp_print`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance

set_option autoImplicit false

public section
noncomputable section
open scoped Price Tactic.Generic VDom VPrice

open scoped Accelerate
open Kit Set Ray

section
variable [Epoch]

structure Guide : Prop extends Desk where
  flat_room : flatStation.Roomy design
  room : Ev (station.Roomy design)

end

theorem guide : Usually Guide := by
  generic[8] e =>
    exact ⟨demand% desk, demand% flatStation_roomy, demand% station_roomy⟩

variable [Epoch]

/-- We use a small power overshoot of the exit time. -/
@[expose]
def Before (c : ℋ Cast) (t : ℋ ℝ) : Prop :=
  ¬ K.Lo 0 (max 0 (t - c.stop 50))

/-- Free leg, with a slight overshoot either way. -/
structure Last (p : ℋ Port) (i : ℋ ℤ) (t : ℋ ℝ) : Prop where
  port : Ev (board.HasPort p)
  time : Close t (Cast.stem p i).u ∨
    (Ev (¬ board.IsWire p) ∧ Ev ((Cast.stem p i).u ≤ t) ∧ Before (.stem p i) t)

/-- Where we will have the stronger, off-axis clearance. -/
@[expose]
def Dry (p : ℋ Port) (i : ℋ ℤ) (t : ℋ ℝ) : Prop :=
  Close t (Cast.stem p i).u ∨ Ev (¬ board.Printing p)

variable {p : ℋ Port} {i : ℋ ℤ} {t s : ℋ ℝ} {c : ℋ Cast}
local notation "stem" => (Cast.stem p i)

theorem port_gate (hp : Ev (board.HasPort p)) : Ev (p.gate ∈ board.gates) :=
  hp.mono fun e => e.gate

omit [Epoch] in
theorem close_seg {u : ℋ ℝ} (ht : Close t u) (hs : Ev (s ∈ uIcc u t)) : Close s u := by
  change Ev (min u t ≤ s ∧ s ≤ max u t) at hs
  vdom [hs, ht]

theorem Dry.sub (h : Dry p i t) (hs : Ev (s ∈ uIcc (stem).u t)) : Dry p i s :=
  Or.imp_left (fun ht => close_seg ht hs) h

theorem Before.mono (ht : Before c t) (hs : Ev (s ≤ t)) : Before c s := by
  unfold Before at *
  vdom [ht, hs]

namespace Last

theorem ok (h : Last p i t) : Ev (stem).Ok := h.port

theorem sub (h : Last p i t) (hs : Ev (s ∈ uIcc (stem).u t)) : Last p i s := by
  refine ⟨h.port, ?_⟩
  rcases h.time with ht|⟨final, ht, hb⟩
  · exact Or.inl (close_seg ht hs)
  have hseg : Ev ((stem).u ≤ s ∧ s ≤ t) := by
    evt [hs, ht]
    exact (uIcc_of_le ht ▸ hs : s ∈ Icc _ _)
  exact Or.inr ⟨final, hseg.mono fun e => e.1, hb.mono (hseg.mono fun e => e.2)⟩

end Last

namespace Guide
variable (g : Guide)
include g

theorem τpos : 0 < design.τ := g.flat_room.wide.time
theorem Bbig : 2 ≤ design.B := g.flat_room.wide.large

theorem start (hc : Ev c.Ok) : Ev (c.u ≤ c.stop 50) := by
  obtain ⟨C, pos, h⟩ := g.spacing.cast_flight hc
  exact h.mono fun e =>
    (le_add_of_nonneg_right (inv_nonneg.mpr pos.le)).trans (e.exit (levN 50)).start

theorem before (h : Last p i t) : Before stem t := by
  rcases h.time with ht|⟨_, _, hb⟩
  · unfold Before
    vdom! [ht, g.start h.ok]
  exact hb

theorem before_work (hc : Ev c.Ok) (hb : Before c t) : Ev (c.pt t ∈ work 51) := by
  unfold Before at hb
  let r : ℋ ℝ := min t (c.stop 50)
  have hr : Close r t := by vdom! [hb]
  have hn := (g.spacing.cast_close hc hr).1
  refine g.toDesk.work_near (levN 50) (levN 51) (by norm_num) ?_ hn
  obtain ⟨_, _, h⟩ := g.spacing.cast_flight hc
  exact h.mono fun e => ((e.exit (levN 50)).work_iff _).mpr (min_le_right _ _)

theorem not_early (h : Last p i t) : Ev ((stem).u - design.τ / 3 ≤ t) := by
  have hp : 0 < design.τ / 3 := div_pos g.τpos (by norm_num)
  rcases h.time with ht|⟨_, ht, _⟩
  · vdom [ht, hp]
  exact ht.mono fun he => (sub_le_self _ hp.le).trans he

theorem before_here (hc : Ev c.Ok) (hb : Before c t)
    (he : Ev (c.Stem → c.u - design.τ / 3 ≤ t)) : Cast.Here c t := by
  unfold Before at hb
  obtain ⟨C, pos, h⟩ := g.spacing.cast_flight hc
  have ht : Ev (t ≤ c.stop 50 + C⁻¹) := by vdom! [hb, inv_pos.mpr pos]
  refine ⟨hc, ?_⟩
  evt [h, ht, he]
  exact (h.exit (levN 50)).has _ ht he

theorem here (h : Last p i t) : Cast.Here stem t :=
  g.before_here h.ok (g.before h) ((g.not_early h).mono fun he _ => he)

private theorem track (h : Last p i t) : ∃ (q : ℋ Port) (j : ℋ ℤ), Ev (OnTrack q j stem t) := by
  obtain ⟨_, _, ha⟩ := g.spacing.atlas_pos
  suffices Ev (∃ q j, OnTrack q j stem t) by simpa only [Ev.exists_iff] using this
  evt [ha, h.port, (g.here h).has] with ha hp ht
  rcases hp with hi|ho
  · let q : Port := board.src p
    let j : ℤ := i - board.shift q
    obtain ⟨hw, he⟩ : board.IsWire q ∧ board.dst q = p := ha.board.src_spec hi
    have ec : Cast.stem (board.dst q) (j + board.shift q) = stem := by
      unfold j; rw [sub_add_cancel, he]
    rw [← ec] at ht ⊢
    exact ⟨q, j, .arrive hw ht⟩
  · exact ⟨p, i, .launch ho ht⟩

theorem short (h : Last p i t) : Ev (|t - (stem).u| ≤ design.τ) := by
  obtain ⟨_, _, ha⟩ := g.spacing.atlas_pos
  obtain ⟨_, _, on⟩ := g.track h
  have tau := g.τpos
  evt [ha, on]
  exact (ha.track on).2.2.trans (by price only [tau])

/-- A final stem can come close to a lens point only if the stem
is at the receiving gate of the corresponding wire; in this case
the lens precedes that gate. -/
private theorem earlier (h : Last p i t) (final : Ev (¬ board.IsWire p))
    {l : ℋ Kit.Lens} (hl : Ev l.Ok) (hn : Close ((stem).pt t) l.pt) :
    Ev (l.t < (stem).u) := by
  obtain ⟨C, _, ha⟩ := g.spacing.atlas_pos
  obtain ⟨q, j, on⟩ := g.track h
  have hit := g.spacing.traffic.lens on hl hn
  evt [ha, hl, on, hit, final]
  rw [← hit.1, ← hit.2] at on
  generalize (p : Port) = P, (i : ℤ) = I at on final
  cases on with
  | launch => exact (final hl.1).elim
  | arrive => exact sub_pos.mp (ha.lens hl).remaining

/-- Nominal ruling spacing on the free portion. Near launch this is
gate clearance. Otherwise an encounter between stem and visible
ruling would have to be at the base time of the ruling (within a
power). By `earlier` we would be near launch anyway. -/
theorem quiet (h : Last p i t) : Quiet ((stem).pt t) := fun {l s} live close => by
  by_cases early : Close t (stem).u
  · have qgate : Quiet (stem).knot.pt := (g.toDesk.gate (port_gate h.port) i).1
    exact qgate.near (g.spacing.cast_base h.ok early).1 live close
  obtain ⟨final, ht, _⟩ := h.time.resolve_left early
  have neq : Ev (stem ≠ Cast.rule l) := .all (by rintro _ h; cases h)
  have hbase := (g.spacing.silence.cast live (g.here h) neq close).1
  have hrule : Close ((Cast.rule l).pt s) l.pt :=
    (g.spacing.cast_base live.ok hbase).1
  have hearlier := g.earlier h final (l := l) live.ok (by vdom [close, hrule])
  have hts : Close t s := by
    change Close ((stem).pt t 0) ((Cast.rule l).pt s 0)
    vdom [close]
  apply early
  vdom [hts, hbase, ht, hearlier]

theorem away (h : Last p i t) (dry : Dry p i t) : Spacious ((stem).pt t) := by
  rcases dry with early|regular
  · have agate : Spacious (stem).knot.pt := (g.toDesk.gate (port_gate h.port) i).2.1
    exact agate.move g.wedge.toRims (g.spacing.cast_base h.ok early).1
  obtain ⟨_, _, on⟩ := g.track h
  apply Spacious.track g.spacing on
  evt [regular]
  rintro ⟨_, _, ⟨⟩, hp⟩
  exact regular hp

end Guide

/-! ## Printing rays -/

@[expose] def printT [Cur] (late : Bool) (i : ℤ) := printTime late + mark i
@[expose] def xy [Cur] (c : Cast) (t : ℝ) := rel (station.orbit.psi (c.pt t))

variable {late : ℋ Bool}
local notation "crossT" => (printT late i)

namespace Guide

variable (g : Guide)
include g

theorem left_stat : Ev (Function.LeftInverse station.orbit.psi station.orbit.phi) := by
  obtain ⟨_, h⟩ := g.wedge.point
  evt [h]
  exact fun x => Source.unchart_chart ((h.fits h.station_near).valid _)

theorem arrival (hp : Ev (board.Prints p late)) (i : ℋ ℤ) :
    ∃ C : ℝ, 0 < C ∧ Ev ((Cast.stem p i).Arrival (nominal (.print late) i) C) := by
  obtain ⟨C, pos, ha⟩ := g.spacing.atlas_pos
  exact ⟨C, pos, (ha.and hp).mono fun h => h.1.arrival h.2 i⟩

theorem hit_axis (hp : Ev (board.Prints p late)) :
    Ev ((stem).pt crossT = station.orbit.ray crossT) := by
  obtain ⟨_, _, h⟩ := g.arrival hp i
  exact h.mono fun e => e.hit.trans e.axis

theorem hit_zero (hp : Ev (board.Prints p late)) :
    Ev (xy stem crossT = 0) := by
  evt [g.hit_axis (i := i) hp, g.left_stat] with h hl
  rw [xy, h, Aug.Play.ray, hl _, rel, X.tail_cons, sub_self]

theorem hit_last (hp : Ev (board.Prints p late)) :
    Last p i crossT ∧ Ev ((stem).u ≤ crossT) := by
  obtain ⟨C, pos, h⟩ := g.arrival hp i
  have hn : Ev (¬ board.IsWire p) := hp.mono fun h w => w.regular.2 h.printing
  have ht : Ev ((stem).u ≤ crossT) := h.mono fun e =>
    sub_nonneg.mp ((inv_pos.mpr pos).le.trans e.short.1)
  have hb : Ev (crossT ≤ (stem).stop 50) := h.mono fun e =>
    (le_add_of_nonneg_right (div_pos rimDelta_pos pos).le).trans (e.buffer (levN 50))
  refine ⟨⟨hp.mono (fun e => e.1.port), Or.inr ⟨hn, ht, ?_⟩⟩, ht⟩
  unfold Before
  vdom! [hb]

theorem secant (hp : Ev (board.Prints p late)) (hs : Last p i s) (ht : Last p i t)
    (hle : Ev (s ≤ t)) :
    Ev (let v := xy stem t - xy stem s
        t - s ≤ design.B * v 0 ∧ ‖v‖ ≤ design.B * v 0) := by
  obtain ⟨_, _, arr⟩ := g.arrival hp i
  have hb := g.Bbig
  evt [arr, g.short hs, g.short ht, hle] with arr hs ht hle
  let v := xy stem t - xy stem s
  have h : t - s ≤ design.B * v 0 ∧ ‖X.tail v‖ ≤ design.B * v 0 :=
    arr.ink.secant s t hs ht hle
  refine ⟨h.1, ?_⟩
  have hv : ‖v‖ = max |v 0| ‖X.tail v‖ := by
    simpa only [X.cons_tail, Real.norm_eq_abs] using X.norm_cons (v 0) (X.tail v)
  change ‖v‖ ≤ design.B * v 0
  price only [h, hv, hb, hle]

theorem print_cone (hp : Ev (board.Prints p late)) (h : Last p i t) :
    ordinary.Dom (xy stem t) (xy stem t 0) := by
  have hl := (g.hit_last (i := i) hp).1
  have hz := g.hit_zero (i := i) hp
  refine ⟨design.B, ?_⟩
  have hb := g.Bbig
  rcases Ev.or_iff.mp (Ev.all (le_total crossT t)) with he|he
  · evt [g.secant hp hl h he, hz] with hs hz
    vprice only [hs, hz, hb]
  · evt [g.secant hp h hl he, hz] with hs hz
    vprice only [hs, hz, hb]

variable {x : ℋ (X 4)}

theorem cone (hp : Ev (board.Prints p late)) (h : Last p i t)
    (hx : H.Bd (-0.01) (dist x ((stem).pt t))) :
    Cone (chartInv x) (H.val ^ (-0.01 : ℝ)) := by
  have hp' := g.print_cone hp h
  have hh : H.Bd (-0.01) (dist (chartInv x) (station.orbit.psi ((stem).pt t))) := by
    vdom [hx, g.toDesk.chart_gap_inv x, g.wedge.lip_stat_inv x ((stem).pt t)]
  have htail : H.Bd (-0.01) (dist (rel (chartInv x)) (xy stem t)) := by
    unfold xy rel
    vdom! [hh, dist_split (chartInv x) (station.orbit.psi ((stem).pt t))]
  unfold Cone
  vdom! [hp', htail]

theorem near_work (h : Last p i t) (hx : Close x ((stem).pt t)) :
    Ev (x ∈ work 58) :=
  g.toDesk.work_near (levN 51) (levN 58)
    (by norm_num) (g.before_work h.ok (g.before h)) (by vdom [hx])

variable [Ladder]

theorem dry_clear (h : Last p i t) (dry : Dry p i t) (hx : Close x ((stem).pt t)) :
    Window x := by
  have q : Quiet x := Quiet.near (g.quiet h) hx
  have a := (g.away h dry).move g.wedge.toRims hx
  exact window g.toDesk q a (g.near_work h hx)

theorem tube_clear (h : Last p i t) (hx : H.Bd (-0.01) (dist x ((stem).pt t))) :
    Clearance.Regular x := by
  have hn : Close x ((stem).pt t) := by vdom [hx]
  by_cases hp : Ev (board.Printing p)
  · obtain ⟨_, hp⟩ := Ev.exists_iff.mp hp
    exact regular g.toDesk (work_larger (g.near_work h hn) (by norm_num))
      (Or.inr ⟨Quiet.near (g.quiet h) hn, g.cone hp h hx⟩)
  exact (g.dry_clear h (Or.inr (Ev.not_iff.mpr hp)) hn).toRegular

end Guide

open Wedge

/-- Wedge inclusion from a one-sided longitudinal bound. -/
theorem below (d : Desk) {x : ℋ (X 4)} (hx : Ev (x ∈ work 60)) {L : ℝ}
    (hv : Ev (rel (chartInv x) 0 ≤ L * rho rates (X.tail (rel (chartInv x))))) :
    Ev (x ∈ wedge 60) := by
  obtain ⟨C, h⟩ := d.wedge.geom
  have weights := d.good.weights
  have hL : Ev (L + 1 ≤ 0.01 * 60 * rimWidth) :=
    (d.wedge.widthLarge ((L+1)/(0.01*60))).mono fun hl => by price only [hl]
  have hc : Ev (C * rimDelta < 1) := by
    have sg := cv_zero_iff.mp d.wedge.deltaCv
    vdom [sg]
  evt [h, hx, hv, hL, hc]
  have hs := h.play h.near 60 (levN 60)
  let D := play chart 60
  let y := chartInv x
  have hlvl := h.level 60 (levN 60)
  have hy : y ∈ D.full := (hlvl.full x).mp hx
  refine (hlvl.wedge_mem x).mpr ⟨hy, ?_⟩
  change ‖D.rel y‖ < D.patch → D.v y ≤ D.hi (D.θ y)
  intro hr
  by_contra! hn
  have hρ := (hs.cavity y hy hr.le hn.le).1
  have hρs : D.ρ y ≤ 1 := le_trans (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hρ) hc.le
  exact hn.not_ge (hv.trans (weights.mul_le_barrier hρs (le_sub_iff_add_le.mpr hL)))

/-- Sharp gap for a close approach to the print point: the
secant error assumed here will follow from a velocity comparison
and an exact endpoint alignment on a *host* ray. -/
theorem Guide.sharp_print [Ladder] (g : Guide) (hp : Ev (board.Prints p late))
    (ht : Ev (t ∈ Icc (stem).u crossT))
    {x : ℋ (X 4)} (hx : Close x ((stem).pt t))
    (he : Ev (2 * design.B * dist (rel (chartInv x)) (xy stem t) ≤ crossT - t)) :
    Gap g0 gHost x (K.val ^ (-80 * theta)) := by
  have hT := (g.hit_last (i := i) hp).1
  have last := hT.sub (ht.mono fun h => Icc_subset_uIcc h)
  have neg : Ev (rel (chartInv x) 0 ≤ 0 ∧
                 ‖rel (chartInv x)‖ ≤ 3 * design.B * -rel (chartInv x) 0) := by
    have B := g.Bbig
    evt [he, g.secant hp last hT (ht.mono fun h => h.2), g.hit_zero (i := i) hp] with he hs hz
    simp only [hz, zero_sub, Pi.neg_apply, norm_neg] at hs
    vprice only [he, hs, B]
  have cone : Cone (chartInv x) 0 := by
    unfold Cone
    vdom! [neg]
  have clear := Clear.of_cone g.toDesk (Quiet.near (g.quiet last) hx) cone
  refine clear.sharp g.toDesk <| below g.toDesk
    (work_larger (g.near_work last hx) (by norm_num)) (L := 0) ?_
  exact neg.mono fun h => by simpa only [zero_mul] using h.1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance
