module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BPeelDirty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Crown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase.Corridor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Permit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Broker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoWarrant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Aura
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Cape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Serve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerDocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoiceGuarantee
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Polish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Curtain
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase.Exchange
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Doors
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Attached
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Identity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.FoyerFacing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bundle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Invoice.RSiloInvoicePremium
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Passage through the gates

Closure of the erasure contracts (`Corridor`, `Lease`, `Part`).
Compare ADS dann.
In this file:

* geometry for the guest,
* certifying erasure stations against all motion and taper issues for
  the ordinary packets,
* funding, and crossing between the crops without a loss,
* rollover earnings,
* certifying the fee even for the guest,
* assembling all the proofs.

Geometry for using a guest in erasure (`Corridor`). Even at stations
reaching down to the floor, where movement through one of the long chords
might look particularly dangerous, **all** the movement tests pass. Besides
the motion we need good width of admission in pocket coordinates. The width
needed there for the idle applications is especially cheap in depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open scoped Doors KArith

open ZoomCalc Silo Stage

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall

section
open Geo G G.Head E.Place T.Glide
open EraRates

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

local notation "i" => nowTicket.filmIssue
local notation "wEra" => Scope.Weather Scenario.hall.ann z
local notation "p" => nextTicket.slip.dialPrices

namespace Gate

variable {U : Set K4} {s : Station}

/-! ## Passing through a book -/

private theorem dial : (i).d = (z).dial := dial_step.symm

private theorem ann : (i).ann = (a).ann := rfl

omit [T.Glide.Early] in
private theorem bay (w : wEra) {t : K}
    (h : Price (2 * (p).δ) t) : |t| < 1e-6 * (z).dial.W := by
  ezprice +sign [h, w.W_le_δ, w.ladder.W_pos, (z).scale.W, (z).scale.W_pos]

variable {b : Book}

private theorem book (hb : b.yr = y) : b.d = (p).δ := by
  rw [prices]
  exact congrArg (fun t : Slip => t.f * db t.page) hb

private theorem band (w : wEra) (hb : b.yr = y) {q} (h : b.Shutter q) :
    q ∈ (a).ann.pocketBand := by
  refine Door.band w.ann (le_trans ?_ w.band_depth)
  have hsmall := bay w (book hb ▸ h.depth)
  doors [hsmall, (z).W_Hdiam, (z).scale.W_pos]

private theorem near (w : wEra) (hb : b.yr = y) {q : K4}
    (h : Price (0.8 * b.d) q) : High (p).W q :=
  h.high (by rw [book hb]; linarith only [w.ladder.W_δ, w.ladder.W_pos])

private theorem space (w : wEra) (hb : b.yr = y) (ha : b.ann = (a).ann)
    (h : Spacious (a).ann z U) :
    b.PocketWide U ∧ Avg.Wide (2.15 * b.d) U := by
  constructor
  · intro q r hq hr hx m l
    rw [ha] at hx ⊢
    exact h.pocket w (band w hb hq) (band w hb hr) hx
      (near w hb m) (book hb ▸ l)
  · rw [book hb]
    exact h.wide w

private theorem steps (w : wEra) (h : Here (a).ann (z).dial s U)
    (hb : b.yr = y) (ha : b.ann = (a).ann) :
    ∀ ⦃X Y⦄, X ∈ U → b.Step X Y → Y ∈ U := by
  rintro _ _ hx ⟨q, r, hq, hr, rfl, rfl, m, l⟩
  rw [ha] at hx ⊢
  exact h.pocket w (band w hb hq) (band w hb hr) hx (near w hb m) l

variable {k : Aisle}

private theorem deep (w : wEra) (h : Here (a).ann (z).dial (.band .wall k) U)
    (hb : b.yr = y) (ha : b.ann = (a).ann) :
    ∀ X ∈ U, ¬Price (2 * b.d) (b.ann.level X) := by
  rw [ha, book hb]
  intro X hx bad
  apply (bay w bad).not_ge
  exact le_trans (by doors [h.wall hx, (z).scale.W_pos]) (le_abs_self _)

private theorem cold (h : Here (a).ann (z).dial (.band .wall k) U) :
    U ⊆ (i).cold := by
  intro X hx e pos
  change _ * (i).d.W ≤ (a).ann.level X
  rw [dial]
  have he := K.real_strictMono pos
  rw [map_zero] at he
  apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ he.le) (z).scale.W_pos.le)
  doors [h.wall hx, (z).scale.W_pos]

/-! ## Sweeping through long chords -/

private theorem journey (w : wEra) (h : Here (a).ann (z).dial s U)
    {X Y} (hx : X ∈ U) (j : Wx.Journey y (a).ann X Y) (hr : Y ∈ Wx.hall y (a).ann) :
    Y ∈ U := by
  apply h.advance w hx
  · exact fun _ _ _ f => f.trans j.fuzzy
  · intro _
    have e := hr.2 1 one_pos
    rw [map_one, ← dial_step] at e
    apply Fuzzy.of_le
    norm_num at e
    apply (le_abs_self _).trans (e.trans _)
    doors [(z).W_Hdiam, (z).scale.W_pos]
  · intro _ t
    rw [dial_step]
    exact (j.admit t).mpr

variable [Flute] [Camera] [G.Calendar] [G.Fares]

/-- Movement allowed for a guest of any of the transition hues. -/
private theorem passes (w : wEra) (h : Here (a).ann (z).dial s U)
    (cred : (i).Credible) (e) {l r t} (ha : Lyre.Attached ((i).roll.wing e) (l, r))
    (hx : ((i).roll.wing e).chart.pos (l, r) ∈ U)
    (m : ((i).roll.wing e).Pass l r t) :
    ((i).roll.wing e).chart.pos (l, t) ∈ U := by
  obtain ⟨f, hf⟩ := G.Calendar.launch y (i).concert cred.ready rfl
  have hw : (i).roll.wing e = ((f e.band).coil e.seat).wing :=
    congrArg Spindle.wing (hf.stage.spindle e)
  have hs := ha.swoop (by
    rw [hw]
    have he := hf.valid e.band
    exact ((he.tuned e.seat).legal (he.fits e.seat) (fun _ _ => rfl)).aperture) m
  apply journey w h hx _ (hf.stage.lamp e _ hs.lamp_start)
  have b := hf.stage.outfit.fly.ladder (r := 1) ⟨le_rfl, by norm_num⟩
  exact (b.swoop ((congrArg (fun u => Swoop u _ _) hw).mp hs)).toJourney

/-- Proof of the movement and width conclusions. -/
theorem ramp (w : wEra) (cred : (i).Credible) : Ramp where
  weather := w
  solidGC h _ e _ _ _ ha hx _ m := passes w h cred e ha hx.1 m
  space h _ hb ha := space w hb ha h
  steps h _ hb ha := steps w h hb ha
  blank h hi hs X hx := by rw [dial, ann]; exact h.skip_idle hi hs hx
  deep h _ hb ha := deep w h hb ha
  cold h := cold h

end Gate

variable {s : Station} {U : Set K4}

/-- Station skips never look into the active region of
a half-session guest. -/
theorem Here.away (h : Here (a).ann (z).dial s U) (hs : s.skip) :
    Disjoint U (i).area := by
  refine Set.disjoint_left.mpr ?_
  intro X hx ha
  have e : (z).dial.Admit (a).ann 810 X := by rw [dial_step]; exact ha.1
  rcases h.skip hs hx with deep | out
  · have f := ha.2 1 one_pos
    change |(a).ann.level X| ≤ _ * (y).nextDial.W at f
    rw [map_one, ← dial_step, show (4:K)+1=5 by norm_num] at f
    apply (le_trans (le_abs_self _) f).not_gt
    doors [deep, (z).scale.W_pos]
  · exact out (e.mono (z).scale.Δ_pos.le (by norm_num))

variable [Cast] [Hand] [Flute] [Corridor] [E.Size] [Maker] [Office] [Company]

/-- Motion criterion in terms of the data stored in the
solver's office. -/
theorem Here.move (h : Here (a).ann (z).dial s U) {X Y}
    (hx : X ∈ U) (m : Office.move i X Y) : Y ∈ U := by
  rw [Company.move] at m
  rcases m with ⟨e, l, r, t, rfl, rfl, hb, ha, m⟩
  exact h.solidGC none ((i).east e) (.inr rfl) l r ha ⟨hx, hb⟩ t m

end

/-! ## Barrier rights for ordinary waves

These are instead the duties on the ordinary cohort; we exploit the small
discrete encoding of what a comparison can ask of any one cell. For
example, if one side omits a low cell but we need the earnings of an
expensive tier at a station, we'll have to show complete darkness of that
low cell, not just its movement through the station.

The short D packets in general need not be dark (but will respect
movement). The lip is always dark down to our floor stations; the low
packets are dark at wall or outer stations. So a station touching the
floor can be important for comparing engine charges or with the side,
but one needs more depth to reach back and compare even with the paid
solve.

We're using geometry of the full packet survey here; crop change between
the paid and other cohorts is separate.
-/

section
open Scope Geo Rotate T.Glide

namespace Barrier

variable [Request] [Design] [Forecast] [Zoom]
variable {ann : Ann K} {s : Slip}

variable {t : Terrace} {k : Aisle} {U : Set K4}
variable (hw : Weather ann s) (h : Here ann s.dial (.band t k) U)

include hw

private theorem lip_gap : 30 * s.dial.a ≤ 1e-19 * s.dial.Ldiam := by
  have e := hw.lipDiam_Ldiam
  change 1e40 * (20 * _) ≤ _ at e
  linarith only [e, s.scale.a_pos]

private theorem threshold {b} (hb : t.Bound s.dial b) : Threshold s.dial b where
  pos := lt_of_lt_of_le (mul_pos (by norm_num) s.scale.Ldiam_pos) (hb.mark hw)
  cap := by doors [hb.top hw, s.W_Hdiam, s.scale.W_pos]
  lip := Or.inr ((lip_gap hw).trans (hb.mark hw))

variable {i : Year.Cell} {w : Wing K} (p : Profile ann s.dial i w)

include h p

private theorem fence_short (r : i.rank.val < 3) : Fenced w U := by
  cases h with
  | above hb => exact p.fenced_above hw (threshold hw hb)
  | shady hb =>
    obtain ⟨_, e⟩ := p.short r
    exact e.fenced_shady hw (fun _ => (threshold hw hb).lip) (by
      doors [hw.diam_le (row i), s.scale.Hdiam_pos])

private theorem fence_all (line : k = .radial ∨ k = .dark) : Fenced w U := by
  cases h with
  | above hb => exact p.fenced_above hw (threshold hw hb)
  | shady hb hj =>
    rcases line with (rfl | rfl)
    · cases hj
    exact p.fenced_belt hw (threshold hw hb)
      ((by norm_num : (0:K) ≤ 350).trans hj.1) (hj.2.trans (by norm_num))

omit hw in
private theorem dark_far (dk : k = .dark) (r : 3 ≤ i.rank.val) (ne : i.rank.val ≠ 4) :
    Dark w U := by
  subst k
  cases h with
  | shady hb hj =>
    refine p.dark_belt r ?_ (hj.2.trans (by norm_num))
    exact fun eq => ne (congrArg Fin.val eq)

private theorem dark_lip (l : isLip i) : Dark w U := by
  obtain ⟨hi, hc⟩ := isLip_iff.mp l
  obtain ⟨_, e⟩ := p.short (by rw [hi]; decide)
  have hr : row i = .lip := by simp [row, hi, hc]
  exact (e.dark_lip_above hr (lip_gap hw)).sub fun _ hx => h.mark hw hx

private theorem dark_low (tall : t ≠ .floor) (small : i.rank.val < 2) : Dark w U := by
  have bot : U ⊆ above ann (1.67e-6 * s.dial.W) :=
    fun _ hx => h.paid (by simpa [Station.allowsPaid]) hx
  obtain ⟨_, e⟩ := p.short (by omega)
  refine (e.dark_above ?_).sub bot
  have r := tier_row i (by omega)
  generalize row i = j at *
  cases j
  · change _ * s.dial.lipDiam ≤ _
    doors [hw.lipDiam_Ldiam, hw.mark_Ldiam, s.scale.W_pos]
  · change _ * s.dial.Ldiam ≤ _
    doors [hw.mark_Ldiam, s.scale.W_pos]
  · change _ * s.dial.Odiam ≤ _
    doors [hw.Odiam_W, s.scale.W_pos]
  · change 2 = _ at r
    omega

omit h

private theorem whole (r : i.rank.val < 3) (c e' : K) :
    Whole (Breeze.wing (.az c e') w) (above ann (1e-19 * s.dial.Ldiam)) := by
  obtain ⟨_, e⟩ := p.short r
  have near : Whole w (above ann (1e-19 * s.dial.Ldiam)) :=
    e.whole_above (by doors [s.scale.Ldiam_pos]) fun _ => by
      rw [shoal, ite_eq_right (by simp)]
      linarith only [s.scale.Ldiam_pos]
  intro q hq
  change Fuzzy _ (ann.level ((Iso.az c e').symm.pos (w.chart.pos q))) at hq
  rw [Iso.symm_az, Iso.pos_az_eq, Ann.level, hw.ann.pitch_time, hw.ann.pitch_rot] at hq
  exact @near q hq

end Barrier

variable [Request] [Design] [Forecast] [Block]
  [Relay.Press] [Relay.Loom] [T.Disk.Engine] [Widget]
  [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [RSky.Lamp] [Cast] [NomNext] [Ahead]
  [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

theorem grounds : Grounds where
  weather := Ahead.view.weather
  barrier h v i hi := by
    have hw := Ahead.view.weather
    have p := Ahead.view.profile i hi v
    exact {
      short := fun r e => Barrier.fence_short hw h (p e) r
      high := fun r e => Barrier.fence_all hw h (p e) r
      far := fun dk r ne e => Barrier.dark_far h (p e) dk r ne
      lip := fun l e => Barrier.dark_lip hw h (p e) l
      low := fun tall r e => Barrier.dark_low hw h (p e) tall r
    }
  main b i h e := by
    obtain ⟨hi, r, _⟩ := mem_main.mp h
    exact Barrier.whole Ahead.view.weather (Ahead.view.profile i hi (b 2) e) r (b 0) (b 1)
  ward v U w hs i h r e := by
    have t := (Ahead.view.profile i (mem_side.mp h).1 v e).long (Fin.ext r)
    have box : U ⊆ shady (a).ann (z).dial
        (1e-19 * (z).dial.Ldiam) (1.94e-6 * (z).dial.W) 390 :=
      fun x hx => ⟨⟨w.low hx, w.high hx⟩, hs x hx⟩
    exact (t.whole_shady (by doors! [(z).W_Hdiam, (z).scale.W_pos]) (by norm_num)).sub box

end

/-! ## Funding -/

section
open Invoice E.Engine

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [T.Glide.Early]
  [AlmanacTables] [Script] [Cast] [RSky.Lamp] [NomNext]
  [Geo.Widget] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief]
  [RawTheory]
  [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

local notation "o" => Radios.main

section

variable [Radios] [Permit]

omit [RawTheory] in
set_option backward.isDefEq.respectTransparency.types false in
private theorem yaw (v) : (o).venue (eras v) = Call.tint (NomNext.g v) := by
  rw [Permit.decoded.venue]
  have hiz : Sky.turn (eras v) = .ident := Rotate.Iso.az_zero
  simp only [hiz, Rotate.Iso.pull_ident]
  rfl

omit [RawTheory] in
private theorem width_base : (o).w ≤ base := by
  rw [Permit.legacy.width]
  change width y ≤ (z).x * c 90
  rw [EraRates.x_step]
  eprice [(y).pos]

private theorem fit {v g} (h : (o).Ready .full (eras v) g)
    (real : ∀ x i j, star (g x i j) = g x i j) :
    CrossingFit v g := by
  refine ⟨fun x => (g x).map KC.re, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun x => (h.symm x).map _
  · have u := h.width.mono width_base
    exact (uniform_matrix.mpr (fun i j => (uniform_matrix.mp u i j).linear KC.reₗ)).mono
      (by eprice [(z).pos])
  · intro x
    have big : (z).year.tol ≤ (o).base := by
      rw [Permit.legacy.base]
      eprice [(z).pos]
    have near := (h.price x).mono big
    rw [yaw] at near
    refine price_matrix_iff.mpr ?_
    intro i j
    have h' := (price_matrix_iff.mp near i j).re
    change Price _ ((g x i j - (NomNext.g v x i j : KC)).re) at h'
    rw [KC.sub_re, KC.ofK_re] at h'
    exact h'
  · funext x i j
    have p := congrArg KC.im (real x i j)
    rw [show star (g x i j) = starRingEnd KC (g x i j) from rfl, KC.conj_im] at p
    exact KC.ext (KC.ofK_re _).symm ((neg_eq_self.mp p).trans (KC.ofK_im _).symm)

theorem depot : Depot where
  enlarged := by
    rw [Permit.legacy.aperture]
    change _ ⊆ aperture y
    intro x hx
    change ExactPrice 0 x.2 at hx
    have h := (y).nextLadder.pi_pos.le
    exact ⟨hx.price.mono (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h),
      hx.low.mono (mul_nonneg (by norm_num) h)⟩
  wide := cost_wide Permit.legacy.valid.wide width_base
  venue b := {
    symm := Permit.legacy.venue_symm b
    width := (Permit.legacy.venue_width.freeze b).mono (by
      rw [Permit.legacy.width]
      change (y).x * _ ≤ width y
      eprice [(y).pos])
    price := by rw [sub_self]; exact .zero }
  fit := fit
  main := Permit.decoded.answer
  side {v g} h := by
    unfold roll
    rw [← rotary_eras]
    exact Permit.side.answer h

end

theorem offers
    [TrayBed] [Warden.Next] [E.Size] [G.Maker] [NomNow] [MixBed] [Warden.Mix]
    [Warden.LowTheory] [G.Office] [Foyer.Seal] [TwoTable] [NextTable] [Foyer.ReceiptTheory] :
    Offers where
  primer := primer_nom
  fit := Cheap.primer
  paid {g} h v := by
    have u := (award_half h).invoice v
    unfold Bundle.invoice Call.invoice at u
    rw [show (half g).slow = ∅ from rfl, Ledger.year_empty, List.append_nil] at u
    exact u
  atPrimer {q v g S} what h sub := by
    have u := (h.sample_quote sub what).invoice v
    unfold Bundle.invoice Call.invoice at u
    rw [show (sample v g q S).fast = ∅ from rfl, Ledger.year_empty] at u
    exact u

end

/-! ## Crossing into the paid cohort

In the list of cells of the paid solve, low packets are missing. That's
already accounted for by the dark/lip tests at our erasure stations.
But the remaining cells can also be *geometrically different*. We
compare across a single barrier at depth about $10^{-6}W$, beyond
which their geometry matches closely enough in the strong sense of
exact rotation theory. This is important for all the solving (not
just the emitting) of a packet there.

Compare full-survey and lightweight-survey auxiliary solves on the
same cells in this way. They now have *equal* effective outputs over
the passage, so in the horizontal argument we can use an intermediary
on each side (the auxiliary solve of that survey) and join the estimates
without a loss. This gives us `Crossing` as used in `Exchange`.
-/

section
open Rotate Silo.Passport Invoice Scope

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
    [AlmanacTables] [Script]
    [Relay.Press] [T.Disk.Engine]
    [Zoom] [Desk] [Desk.Compact] [Scenario]

namespace Passage

omit [Bell] [AlmanacTables] in
private theorem cells (relay : Relay.Press.cells .full = Relay.Press.cells .lite) :
    Participation := by
  intro i
  change i ∈ Silo.cells _ .lite ↔ i ∈ Silo.cells _ .full ∧ _
  by_cases small : i.rank.val < 3
  · have inner : sector (a).lane i = .inner := sector_inner.mpr small
    rw [mem_cells_inner inner, mem_cells_inner inner]
    have eq : i.rank = 2 ↔ 2 ≤ i.rank.val := by
      rw [Fin.ext_iff]
      change _ = 2 ↔ _
      omega
    simp [Survey.full, Survey.lite, eq]
  · rw [and_iff_left (show 2 ≤ i.rank.val by omega)]
    cases h : sector (a).lane i with
    | inner => exact False.elim (small (sector_inner.mp h))
    | relay =>
      rw [mem_cells_relay h, mem_cells_relay h]
      simp only [Survey.full, Survey.lite, relay]
    | disk => rw [mem_cells_disk h, mem_cells_disk h]

local notation "band" => Plate.fullBand
local notation "bay" => (band ∩ Prod.fst ⁻¹' passage)

omit [Relay.Press] [T.Disk.Engine] in
private theorem domains (wide : Avg.Wide Erase.base passage) :
    Domains .ident passage bay 1 band band where
  near _ hx := ⟨_, wide _ hx⟩
  phase := {
    ne_zero := one_ne_zero
    near _ hx := ⟨_, fun _ hp => ⟨fullBand_wide _ hx.1 hp, wide _ hx.2 hp.fst⟩⟩
    sub _ h := h.1
    mapsTo _ h := by simpa using h.1 }
  proj _ h := h.2

omit [Relay.Press] [T.Disk.Engine] in
private theorem chart_legal [Pen.Press] [Pen.Chief]
    {L i} (h : (slip L i).Valid (desk band)) (e) :
    ((L.lobby.stave i).wing e).chart.Legal := by
  obtain ⟨_, _, _, _, _, _, v, hv, eq⟩ := h.ready
  change ((slip L i).snap.stave.wing e).chart.Legal
  rw [eq]
  exact (hv.good.stave.wing e).chart.legal v

variable [Cast] [Hand] [RSky.Lamp] [NomNext] [Geo.Widget]

def overlap (v : K) (i : Year.Cell) : Prop :=
  ∃ U, passage ⊆ U ∧ Facing (pitch ahead i) ((z).leaflet.ratio i) U .ident false false
    (ahead.stave .full i v) (ahead.stave .lite i v)
    (ahead.band .full i v) (ahead.band .lite i v)

section

variable [T.Glide.Early] [NomNow] [MixBed] [E.Size] [G.Maker] [G.Office]
variable [Pen.Press] [Pen.Chief] [Stave.Theory] [GlassTheory]

private theorem match_cell (yard : Grounds) (tickets : Offers) (players : Participation)
    {v i} (hi : i ∈ cohort .paid) (faces : overlap v i) :
    CellMatch .ident passage bay 1 (z).year (z).leaflet i false false
      (ahead.lobby .full v) (ahead.lobby .lite v) := by
  have left := slip_valid (tickets.valid_full v (players.subset _)) hi
  have right := slip_valid (tickets.valid_lite v) hi
  have wide := (passage_here.spacious yard.weather).base yard.weather
  have stop := slipStop left wide (yard.passage v (players.subset _ hi))
  obtain ⟨U, sub, h⟩ := faces
  have e : Facing _ _ passage _ _ _ _ _ _ _ :=
    ⟨staves h.stave sub stop, fun j => (h.light j).mono sub, fun hx => h.band (sub hx)⟩
  have nom := NomMatch.refl passage (ahead.lobby .full v).base
  refine ⟨nom, e.stave, ?_⟩
  exact BandMatch.glass
    (e.bandMatch nom (chart_legal left) (chart_legal right))
    (fun _ hx => hx.2)

variable [CrownTheory] [Foyer.Seal] [Foyer.LinenTheory]
variable [TrayBed] [Warden.Next] [RawTheory] [Warden.LowTheory] [NextTable]

theorem passage_crossing (yard : Grounds) (tickets : Offers) (players : Participation)
    (faces : ∀ v, ∀ i ∈ cohort .paid, overlap v i) : Crossing where
  cells := players
  paired v i hi := ⟨_, _, (match_cell yard tickets players hi (faces v i hi)).stave⟩
  agrees {v g} ok := by
    have wide := (passage_here.spacious yard.weather).base yard.weather
    have l := ok.sample_quote (players.subset .paid) (.inl rfl)
    have r := ok.sample_quote (S := cohort .paid) (fun _ => id) (.inr rfl)
    exact l.vary (q := .lite) r v rfl rfl rfl (domains wide)
      fun i hi => match_cell yard tickets players hi (faces v i hi)

end

variable [Forecast.Ready] [T.Glide.Early] [FrontTheory] [T.Glide.Safe]
variable [Geo.Ward] [Geo.Warrant]
variable [NomNow] [NextDraw] [Relay.Rider] [Relay.Head] [Relay.Cordial] [Relay.Treaty]

theorem faces
    (v) (i) (hi : i ∈ cohort .paid) : overlap v i := by
  unfold overlap
  cases hs : sector ahead.hall.lane i <;>
    simp only [Brochure.stave, Brochure.band, Ticket.stave, Ticket.band, hs]
  case relay =>
    have lane : Scenario.lane = .main := (sector_relay.mp hs).2
    have h := (mem_cells_relay (q := .lite) hs).mp hi
    let := Scenario.calendar
    obtain ⟨U, sub, f⟩ := Relay.Treaty.lite (Relay.Cordial.ok lane)
      (NextDraw.later.relay lane) v i h
    refine ⟨_, fun x hx => sub x ?_, f⟩
    change 1e-7 * (z).dial.W ≤ (a).ann.level x
    doors [passage_here.wall hx, (z).scale.W_pos]
  case disk => exact ⟨_, Set.subset_univ _, Facing.refl ..⟩
  obtain ⟨h, hk⟩ := (mem_cells_inner (q := .lite) hs).mp hi
  obtain ⟨w⟩ := fresh_next.wiring
  have high : Geo.row i = .high := by simp [Geo.row, hk rfl]
  refine ⟨_, ?_, (Geo.Warrant.stamp w false h).crop high true⟩
  intro x hx
  apply Geo.Lap.of_le
  change 1e-6 * (z).dial.W ≤ (a).ann.level x
  doors [passage_here.wall hx, (z).scale.W_pos]

end Passage

end

/-!
## Earnings on entry

ADS dann. Verification of `Part`. Most of the work here is
checking that the reservation region is safe for the previous
sweep, and tracking exact data there. We use the result of that
sweep and its prepared zones and plate as inputs.
-/

section

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

namespace EraRates

/-! ## Scan margins -/

theorem collar : Hall.collar (y).X = (z).dial.W := by
  have mpow (p : ℝ) (n : ℕ) : (mon p) ^ n = mon (p * n) := by
    induction n with
    | zero => simp [mon_zero]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, mon_add]
  rw [dial_step]
  change (((mon (-(y).x)) ^ c 63)⁻¹)^2 = mon (2 * ((y).x * c 63))
  rw [mpow, ← mon_neg, neg_mul, neg_neg, mpow, Nat.cast_ofNat, mul_comm (2 : ℝ)]

theorem cone : (a).eta + 1 / (y).X ≤ (a).coneWidth (y).X 0.95 :=
  add_le_add le_rfl
    (div_le_div_of_nonneg_right (by norm_num) (mon_pos (-(y).x)).le)

private theorem front {u} (h : Fuzzy (1.68e-6 * (z).dial.W) u) :
    Hall.front (y).X 0.95 ≤ u := by
  have hp := (z).scale.W_pos
  have t := h.coeff (h.nonneg (by positivity)) (show 1 < (11 / 10:ℝ) by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at t
  rw [Hall.front, collar]
  karith [hp, t]

theorem scanThreshold {x} (hx : x ∈ threshold)
    (hf : (a).lane = .main → (a).floor x ≤ 1 / 20) :
    (a).Scan (y).X 0.95 x :=
  ⟨front hx.1, fun hl => (hf hl).trans (le_add_of_nonneg_right
    (div_nonneg (by norm_num) (mon_pos (-(y).x)).le))⟩

theorem scanInner {x} (h : (a).Scan (y).X 0.95 x) :
    (a).Scan (y).X 0.02 x := by
  refine ⟨le_trans ?_ h.1, fun hl => (h.2 hl).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (by norm_num) (mon_pos (-(y).x)).le))⟩
  unfold Hall.front
  rw [collar]
  karith [(z).scale.W_pos]

theorem coneReserve :
    (a).coneWidth (y).X 0.03 ≤ (a).coneWidth (y).X 0.02 :=
  add_le_add le_rfl
    (div_le_div_of_nonneg_right (by norm_num) (mon_pos (-(y).x)).le)

private theorem rim : (2 - -0.03) / (z).X ≤ (2 - 0.95) / (y).X := by
  have px : 0 < (y).X := mon_pos _
  have sx : ExactPrice (-(y).x) (y).X := ExactPrice.mon _
  have sz : ExactPrice (-(y).f) (z).X := by rw [← x_step]; exact ExactPrice.mon _
  norm_num
  ezprice +sign [sx, sz, px, (y).pos]

theorem scanAway {x} (hx : Fuzzy (50 * (z).dial.W) ((a).level x))
    (h : (a).Scan (z).X (-0.03) x) :
    (a).Scan (y).X 0.95 x :=
  ⟨front (hx.trans_left (by karith [(z).scale.W_pos])),
   fun hl => (h.2 hl).trans (add_le_add le_rfl rim)⟩

theorem coneAway :
    (a).coneWidth (z).X (-0.03) ≤ (a).coneWidth (y).X 0.95 :=
  add_le_add le_rfl rim

/-! ## Reservation dimensions -/

def Near (x : K4) : Prop :=
  Fuzzy |(a).level x| (2.5 * (z).dial.Hdiam)

/-- The interval we ask to be quiet (outside the aperture). -/
structure Vestibule (x : K4) : Prop where
  low : Fuzzy (1.68e-6 * (z).dial.W) ((a).level x)
  high : Fuzzy ((a).level x) (2.5 * (z).dial.Hdiam)

variable {x : K4}

section
omit [T.Glide.Early]

theorem Vestibule.threshold (hx : x ∈ threshold) : Vestibule x :=
  ⟨hx.1, hx.2.trans_right (by karith [(z).scale.Hdiam_pos])⟩

theorem Vestibule.reservation (hx : x ∈ reservation) : Vestibule x :=
  ⟨hx.1, hx.2.1⟩

theorem Vestibule.near (hx : Vestibule x) : Near x := by
  have := (z).scale.W_pos
  rw [Near, abs_of_nonneg (hx.low.nonneg (by positivity))]
  exact hx.high

theorem Near.top (hx : Near x) : |(a).level x| ≤ 2.75 * (z).dial.Hdiam := by
  have := (z).scale.Hdiam_pos
  have t := Fuzzy.coeff hx (by positivity) (show 1 < (11 / 10:ℝ) by norm_num)
  rw [map_div₀, map_ofNat, map_ofNat] at t
  convert t using 1; ring

end

/-- Guards for the earlier reservation methods. -/
theorem Vestibule.belt (hx : Vestibule x) :
    1e-6 * (z).dial.W ≤ (a).level x ∧ (a).level x ≤ 3 * (z).dial.Hdiam := by
  have lo := front hx.low
  rw [Hall.front, collar] at lo
  exact ⟨by karith [(z).scale.W_pos, lo], by
    karith [(z).scale.Hdiam_pos, (abs_le.mp hx.near.top).2]⟩

theorem Near.hem (hx : Near x) : |(a).level x| ≤ Plate.hem (y).X := by
  apply hx.top.trans
  have px : 0 < (y).X := mon_pos _
  have sx : ExactPrice (-(y).x) (y).X := ExactPrice.mon _
  rw [dial_step, Plate.hem]
  ezprice +sign [(y).nextScale.Hdiam, (y).nextW_price, px, sx, (y).pos]

omit [T.Glide.Early] in
theorem reservation_of (hx : x ∈ threshold)
    (dark : ¬(z).dial.Admit (a).ann 390 x) :
    x ∈ reservation :=
  ⟨hx.1, (Vestibule.threshold hx).high,
    fun h => dark (h.mono (z).scale.Δ_pos.le (by norm_num))⟩

/-- We have exact information over the whole reservation, so
can also screen nearby points when invoking the earlier sweep. -/
theorem disc_subset (w : Scope.Weather (a).ann z) (hx : x ∈ reservation) :
    disc ((z).x * c 191) x ⊆ reservation := by
  have sp := Spacious.shady (j := 980) (b := 1.68e-6 * (z).dial.W)
    (t := 2.5 * (z).dial.Hdiam) w
    (.of_le (by karith [w.mark_Ldiam, (z).scale.W_pos]))
    (.of_le (by karith [w.mark_Ldiam, (z).W_Hdiam, (z).scale.Hdiam_pos]))
    (by karith [(z).scale.Hdiam_pos])
  have hw := cost_wide (q := (z).x * c 191) (sp.base w)
    (base_deskw Plate.fullBand)
  intro u hu
  obtain ⟨⟨lo, hi⟩, dark⟩ := hw x ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩ hu
  exact ⟨lo, hi, dark⟩

omit [T.Glide.Early] in
theorem reserve_price :
    10 * (z).year.P 31 ≤ 12 * (z).year.P 31 ∧
      10 * (z).year.P 31 ≤ (z).year.cap / 2 := by
  generalize (31 : Year.Rank) = j
  constructor <;> eprice [(z).pos, j.isLt]

theorem last_slack : (y).year.cheap 0 / 3 ≤ (y).year.cheap 0 / 2 := by
  generalize (0 : Year.Rank) = j
  eprice [(y).pos]

omit [T.Glide.Early] in
theorem Near.quiet (hx : Near x) (w : Scope.Weather (a).ann z) :
    |(a).level x| ≤ (a).ann.a * (a).ann.quiet / 2 := by
  apply le_trans _ w.band_depth
  karith [hx.top, (z).scale.Hdiam_pos]

end EraRates

open EraRates

/-! ## Geometry at the threshold -/

section
variable [T.Ridge] [T.Glide.Loop] [Room.Station.Backdrop] [T.Bridge.Curtain]

theorem scan (w : Scope.Weather (a).ann z) {x} (hx : x ∈ threshold) :
    (a).Scan (y).X 0.95 x := by
  refine scanThreshold hx fun hl => ?_
  have quiet := (Vestibule.threshold hx).near.quiet w
  have g : (a).ann.Near ((a).ann.pitch x) :=
    w.ann.quiet_near (Door.quiet w.ann quiet)
  have f : |Hall.radius x - 3| ≤ 0.01 ∧ (a).off x ≤ -1.5 :=
    (T.Bridge.Curtain.sector hl).near g
  exact max_le (by karith [f.1]) (by karith [f.2])

end

section
variable [Forecast.Ready] [FrontTheory] [T.Glide.Safe]

theorem reservation_main (w : Scope.Weather (a).ann z) {x} (hx : x ∈ reservation) :
    (a).lane = .main := by
  by_contra nope
  obtain ⟨q, hq, rfl⟩ := Door.exists_pocket w.ann
    (Door.tube w.ann ((Vestibule.reservation hx).near.quiet w))
  refine hx.2.2 ((Dial.admit_pocket w.ann hq).mpr (.inl ?_))
  exact Passport.fresh_next.orient.trans (ite_eq_right nope)

variable [Geo.Widget] [Relay.Loom] [RSky.Lamp] [Cast] [Hand] [NomNext]

open Geo in
/-- At the threshold the earlier tier footprints of next year
can't be reached: they'd require a depth of order at most
the outer-chord size. -/
theorem miss [Geo.Ward] [Geo.Scallops] (w : Scope.Weather (a).ann z) (v)
    {x} (hx : x ∈ threshold) :
    ahead.through 1 v x ≤ 0.982 := by
  by_contra! hit
  have reach : Reached nextTicket.vintage.sound false 1 0 x := by
    intro t ht
    have neg := K.real_strictMono ht
    rw [map_zero] at neg
    exact (neg.trans (by norm_num)).le.trans hit.le
  obtain ⟨k, b⟩ := Passport.fresh_next.swash.foam.split (by constructor <;> norm_num) reach
  have lo := (Vestibule.threshold hx).belt.1
  have hi : (a).level x ≤ 1.001 * k.diam (z).dial := b.upper
  have small : 1e40 * k.diam (z).dial ≤ (z).dial.W := by
    cases k
    · change _ * (z).dial.lipDiam ≤ _
      karith [w.lipDiam_Ldiam, w.mark_Ldiam, (z).scale.W_pos]
    · exact w.mark_Ldiam
    · exact w.Odiam_W
    · exact False.elim ((by decide : ¬Row.high.tier ≤ 1) b.tier)
  karith [lo, hi, small, (z).scale.W_pos]

variable [Relay.Press] [T.Disk.Engine] [Relay.Head] [Pen.Press]
variable [NomNow] [Passport.Still] [Passport.Cover]

theorem reserve_calm (w : Scope.Weather (a).ann z) (v) {x} (hx : x ∈ reservation) :
    x ∈ Passport.Still.calm v := by
  apply Passport.Cover.get.renewal (reservation_main w hx) v
  have belt := (Vestibule.reservation hx).belt
  have lo : 0.2e-6 * (z).dial.W ≤ (a).level x := by karith [belt.1, (z).scale.W_pos]
  exact ⟨lo, belt.2, hx.2.2⟩

omit [Forecast.Ready] [FrontTheory] [T.Glide.Safe] in
theorem calm_through (v) {x} (hx : x ∈ Passport.Still.calm v) :
    current.through 31 v x ≤ 0.96 := by
  obtain ⟨p, _, quiet⟩ := Passport.Cover.get.plan
  by_contra! hit
  apply (quiet v x hx).core
  intro t ht
  have h : t < 1/2 := ht.trans (by norm_num)
  have lo := K.real_strictMono h
  rw [map_div₀, map_one, map_ofNat] at lo
  exact (lo.trans (by norm_num)).le.trans hit.le

end

/-! ## Pass data -/

variable [Geo.Widget] [Relay.Loom] [RSky.Lamp] [Cast] [Hand] [NomNow] [PassPlate]

section
variable [Plate.Gallery] [Tail.PBFeeds] [TrayPlate] [Tail.CapeHands] [Room.Far]
variable [MixPlate] [RSky.Mark]
variable [Plate.Portal] [Plate.Loom] [RSky.Polish]

theorem pass_zero (v u) (hu : u ∈ Plate.slit) (hx : Near u.1) :
    (PassPlate.p v).S u = 0 := by
  rw [RSky.Polish.passage.polished.mix v, Plate.Loom.mix]
  apply Plate.Portal.ready.near v u hu
  change _ ≤ 200 * Plate.hem (y).X
  karith [hx.hem, abs_nonneg ((a).level u.1)]

end

open Silo.Bowl

variable [NomNext] [Relay.Press] [T.Disk.Engine] [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]
variable [MixBed] [TrayCoat] [Passport.Still] [LastBed] [LastPlate] [Serve]

theorem cheap_last : Cheap LastBed.g where
  symm := Serve.gross.symm
  width := Serve.gross.width
  price v x := (Serve.price v x).mono last_slack

variable [Plate.Gallery] [Tail.PBFeeds] [TrayPlate] [Tail.CapeHands] [Room.Far]
variable [MixPlate] [RSky.Mark]
variable [Plate.Portal] [Plate.Loom] [RSky.Polish]
variable [Relay.Head] [Passport.Cover]
variable [Forecast.Ready] [FrontTheory] [T.Glide.Safe] [Geo.Ward] [Geo.Scallops]
variable [T.Ridge] [T.Glide.Loop] [Room.Station.Backdrop] [T.Bridge.Curtain]

theorem earnings (w : Scope.Weather (a).ann z)
    (field : ∀ v x, (a).Scan (y).X 0.02 x → Vestibule x →
      ¬(z).dial.Admit (a).ann 390 x →
      (mixPrize v).Fits a ((a).coneWidth (y).X 0.02) (12 * (z).year.P 31) (MixPlate.p v) x) :
    Earnings := by
  have small (v) (x) (hx : x ∈ reservation) (t) (ht : t ∈ disc ((z).x * c 191) x) (ξ)
      (hξ : ξ ≠ 0) : (PassPlate.p v).S (t, ξ) = 0 :=
    pass_zero v _ hξ (Vestibule.reservation (disc_subset w hx ht)).near
  constructor
  · refine ⟨Serve.peeled.works, Serve.peeled.mix_periods, ?_, Serve.peeled.compact⟩
    simp only [Serve.peeled.graph]
    exact RSky.Polish.passage.polished.graph_periods
  · intro v
    rw [Serve.peeled.graph]
    exact RSky.Polish.passage.polished.axial v
  · intro v u hu hn
    have h := Serve.paid v u hu
    rwa [Pi.sub_apply, pass_zero v u (Plate.band_subset_slit hu) hn, sub_zero] at h
  · exact fun v x hx => Serve.stays v x (reserve_calm w v hx)
  · rintro v ⟨x, ξ⟩ hξ hx
    refine Serve.quiet v x (reserve_calm w v hx) ?_ ξ hξ
    exact Filter.mem_of_superset (disc_mem_nhdsZ _) fun t ht => small v x hx t ht
  · intro v x hx
    exact (Serve.earn v 2 x (scan w hx) (miss w v hx)).mono cone le_rfl
  · intro v x hx dark
    have sc := scan w hx
    have inner := scanInner sc
    have hr := reservation_of hx dark
    have calm := reserve_calm w v hr
    refine (Serve.reserve v x calm (small v x hr) sc _ reserve_price.2 ?_).mono cone le_rfl
    have base := field v x inner (Vestibule.threshold hx) dark
    refine (base.change_plate ?_).mono coneReserve reserve_price.1
    intro ξ hξ _
    rw [RSky.Polish.passage.target v x inner (calm_through v calm) ξ hξ, sub_self]
    exact .zero
  · intro v j x high scan' through
    exact (Serve.earn v j x (scanAway high scan') (through.trans (by norm_num))).mono coneAway le_rfl

end

/-! ## Guest fee

When comparing to its own receipt, the guest in a half session
pays the pilot's fee provided all its allowed movements in the
firmness test stay inside the station.
-/

section
open Score G

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
    [T.Glide.Early] [AlmanacTables] [Script]
    [Zoom] [Desk] [Desk.Compact] [Scenario]

local notation "i" => nowTicket.filmIssue
local notation "band" => Plate.fullBand
local notation "localDesk" => World.loc (desk band)

private theorem width_band : Avg.Wide (i).priceTag band := by
  intro x hx u hu
  have hd : High (i).priceTag (u.2 - x.2) := High.snd hu
  have ht : 0 ≤ (i).priceTag := by
    change 0 ≤ (y).f * (db (y).page * 10 ^ 6)
    eprice [(y).pos]
  change ExactPrice 0 u.2
  simpa using ExactPrice.add hx (hd.mono ht)

variable [Cast] [Hand] [Head.Flute] [Corridor] [E.Size] [Maker] [Office] [Company]

private theorem entry {s U} (p : (i).PriceList)
    (h : Here (a).ann (z).dial s U) (wide : Avg.Wide berth U)
    {q} :
    (localDesk U q).Wide U ∧
    counter.pilot.Firm (localDesk U q) U ∧
    counter.pilot.Lit (localDesk U q) := by
  have tag : Avg.Wide (i).priceTag U := cost_wide wide (by
    change berth ≤ (y).f * (db (y).page * 10 ^ 6)
    eprice [(y).pos])
  have fee : (i).fee ≤ (localDesk U q).w := by
    apply (i).fee_le.trans
    change (y).f ≤ (z).x * c 191
    rw [EraRates.x_step]
    eprice [(y).pos]
  refine ⟨deskWide (cost_wide wide berth_base) band, ?_, ?_⟩
  · exact p.firm fee EraRates.lambda.ofK tag (fun _ _ m hx => h.move hx m)
  · exact p.lit fee (World.loc_wide width_band tag q)

theorem scout [RawTheory] [Avg.PassageTheory] (p : (i).PriceList) : PermitScout where
  same h _ wide fee ok := by
    obtain ⟨w, f, l⟩ := entry p h wide (q := fee.amount (z).year)
    exact .refl ok w (World.loc_views ..) f l
  skip h _ skip wide fee ok := by
    obtain ⟨w, f, _⟩ := entry p h wide (q := fee.amount (z).year)
    exact Receipt.skippable ok w f (p.above 0 0 (h.away skip) _)

end

/-! ## Assembling the contracts -/

theorem fromPure [Request] [Design] [Forecast] [Zoom] [Pen.Press] [Pen.Chief]
    [RawTheory] [SkipTheory] [Invoice.Guarantee] [Peel.DirtyTheory] : FromPure := by
  intro _ W _ _ _ _ _ _ ans _ margin pure
  apply ans.div pure
  linarith only [margin, ans.ok.pos]

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
  [AlmanacTables] [Script] [T.Glide.Early] [Forecast.Ready]
  [FrontTheory] [T.Glide.Safe] [Cast] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
  [Geo.Widget] [RSky.Lamp] [NomNext] [Scope.Ahead]

public theorem corridor [G.Head.Flute] [Geo.Camera] [G.Calendar] [G.Fares] :
    Corridor where
  ramp := Gate.ramp Scope.Ahead.view.weather Passport.credible_now

variable [Geo.Ward] [Relay.Head] [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]
    [NomNow] [MixBed] [TrayBed] [Foyer.Seal]
    [RawTheory] [Warden.Next] [Warden.Mix] [Warden.LowTheory] [TwoTable] [NextTable]

public theorem entrance [PassPlate] [TrayCoat] [Passport.Still] [LastBed] [LastPlate]
    [Bowl.Serve] [Plate.Gallery] [Tail.PBFeeds] [TrayPlate] [Tail.CapeHands] [Room.Far]
    [MixPlate] [RSky.Mark] [Plate.Portal] [Plate.Loom] [RSky.Polish] [Passport.Cover]
    [Geo.Scallops] [T.Ridge] [T.Glide.Loop] [Room.Station.Backdrop] [T.Bridge.Curtain]
    [J.Anchor.Oracle] [J.Trainer.Lease] [Tail.Aura] : Part where
  mix := cheap_mix
  last := cheap_last
  close := cheap_close
  half_award := award_half
  blank_award := award_blank
  earn := earnings Scope.Ahead.view.weather (fun v x sc h dark =>
    Tail.Aura.reserve v x sc (le_trans (by
      change 0.16e-6 * nextTicket.slip.dial.W ≤ _
      karith [nextTicket.slip.scale.W_pos]) h.belt.1) h.belt.2 dark)

variable [Radios] [Permit] [G.Office] [G.Head.Flute] [G.Company] [G.Broker] [Corridor]
    [Stave.Theory] [Geo.Warrant] [Passport.NextDraw]
    [Relay.Rider] [Relay.Cordial] [Relay.Treaty] [Rotate.CrownTheory] [Rotate.GlassTheory]
    [Foyer.LinenTheory] [Foyer.ReceiptTheory] [Avg.PassageTheory]

theorem bank [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Bank where
  grounds := grounds
  depot := depot
  offers := offers
  crossing := Passage.passage_crossing grounds offers
    (Passage.cells (Relay.Treaty.cells .lite).symm) Passage.faces
  scout := scout Passport.credible_now.priceList

public theorem lease [Invoice.Guarantee] [Peel.DirtyTheory] [SkipTheory] [RawTune] : Lease where
  compare := bank.compare
  high := bank.high
  side_bare := depot.side_bare
  side_rec v f := depot.side_rec fromPure grounds v f
  idle_rec r v := depot.idle_rec fromPure grounds r v
  main_rec b _ wide low := depot.main_rec fromPure grounds b wide (fun x hx => low x hx)
  main_lip b _ wide fence := by
    have h := depot.main_lip b wide fence
    exact ⟨h.lip, h.light⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Campaign.Erase.corridor
  SmoothBranching.ADS.Ext.D.Campaign.Erase.entrance
  SmoothBranching.ADS.Ext.D.Campaign.Erase.lease

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Erase
