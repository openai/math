module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierErosion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Brokerage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Chill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Annular coverage from the geometric sectors

Constructing the two Views. The current year's view only needs
its own brochure, not yet any compatibility with the future one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false

public section

section
open scoped Relay.Fly.Chill

open ZoomCalc Stage Silo T.Glide

variable [Request] [Design] [Forecast]

section Numeric

variable [Zoom] {b : Brochure}

private theorem chi (f : b.vintage.Fresh) : b.slip.annulusFee ≤ b.slip.dialPrices.χ :=
  (le_mul_of_one_le_left b.slip.annulusFee_pos.le Slip.dialMargin_one).trans f.seq.cost_chi.le

private theorem weather (f : b.vintage.Fresh) : Weather b.hall.ann b.slip :=
  ⟨b.slip.refined (.inr f.seq.rate), f.regular.mono (chi f)⟩

private theorem quiet (f : b.vintage.Fresh) :
    b.slip.dial.Hdiam ≤ 0.0001 * b.hall.ann.quiet := by
  have w := weather f
  ezprice +sign [b.slip.H_price, w.ann.quiet.pos, w.ann.quiet.inv,
    w.ladder.χ_pos, w.ladder.χ_Δ, w.Δ_le_W]

private theorem private_ap (f : b.vintage.Fresh) (other : b.hall.lane ≠ .main)
    {x} (lo : 0 ≤ b.hall.level x)
    (hi : Fuzzy (b.hall.level x) (2 * b.slip.dial.Hdiam)) :
    b.slip.dial.Admit b.hall.ann 594 x := by
  have pos := b.slip.H_pos
  have inside : x ∈ b.hall.ann.tube :=
    (weather f).strip_tube (by linarith only [pos]) (by linarith only [pos])
      ⟨Fuzzy.of_le lo, hi⟩
  obtain ⟨q, hq, e⟩ := (weather f).ann.onto inside
  exact ⟨q, hq, e, .inl (f.orient.trans (ite_eq_right other))⟩

end Numeric

variable [Block] [Geo.Widget] [Relay.Press] [T.Disk.Engine]

section Local

variable [Zoom] {b : Brochure}

private theorem inner [Geo.Ward] [Geo.Scallops] (f : b.vintage.Fresh) {i : Year.Cell}
    (k : sector b.hall.lane i = .inner)
    (hi : i ∈ cells b.hall.lane .full) (v e) :
    Profile b.hall.ann b.slip.dial i ((b.stave .full i v).wing e) := by
  have rank := sector_inner.mp k
  refine ⟨fun _ => ⟨b.vintage.sound, ?_⟩, fun h => ?_, fun h => ?_⟩
  · simp only [Brochure.stave, Ticket.stave, k]
    exact f.swash.tide ((mem_cells_inner k).mp hi).1 (b.vintage.eligible false i e)
  · rw [h] at rank; contradiction
  · omega

private theorem make [Relay.Loom] [Geo.Ward] [Geo.Scallops] (f : b.vintage.Fresh)
    (profile : ∀ i, i ∈ cells b.hall.lane .full → ∀ v e,
      Profile b.hall.ann b.slip.dial i ((b.stave .full i v).wing e))
    (radius : b.hall.lane ≠ .main →
      ∀ x, -0.01 * b.hall.ann.quiet ≤ b.hall.level x → Hall.radius x ≤ 4) :
    View b where
  weather := weather f
  profile := profile
  through k present j hj X lo hi ap v := by
    have raw : 9 ≤ b.vintage.flags.through j X := by
      have step := f.swash.foam.acquire present hj (t := 10) (by norm_num) lo hi ap false
      have hit := Geo.AtLeast.strict step (show (9 : ℝ) < 10 by norm_num)
      rw [map_ofNat] at hit
      exact hit.le
    unfold Brochure.through Ticket.through mergeScore
    split_ifs with _ main
    · exact raw
    · exact raw.trans (le_max_left ..)
    · have low : b.slip.dial.Ldiam ≤ b.slip.dial.Hdiam := (weather f).diam_le .low
      have r := radius main X (by linarith only [lo, low, quiet f, b.slip.H_pos])
      rw [Passport.Tracks.disk_deep r]
      norm_num

end Local

variable [Forecast.Ready] [Aperture] [Vista] [Bell] [Relay.Rider] [AlmanacTables]
variable [Relay.Gulf.Pierhead] [Relay.Fly.Erosion]

private theorem relay [Zoom] [Desk] [Calendar] {p : Relay.Province} {b : Relay.Stagebill}
    (hp : p.OK) (he : b.OK p)
    {i : Year.Cell} (k : sector b.b.hall.lane i = .relay)
    (hi : i ∈ cells b.b.hall.lane .full) (v e) :
    Profile b.b.hall.ann b.b.slip.dial i ((b.b.stave .full i v).wing e) := by
  have rank := (sector_relay.mp k).1
  have active := (mem_cells_relay k).mp hi
  simp only [Brochure.stave, Ticket.stave, k]
  refine ⟨by omega, fun four => (Relay.Fly.Erosion.high (s := b) hp he v active four).tide e, ?_⟩
  intro _ non x lamp
  have layout := Relay.Gulf.Pierhead.layout (s := b) hp he b.i he.index
  rw [← he.edition.slip] at layout
  have h := layout ⟨active, rank⟩ (.inr ⟨e, lamp⟩)
  have nr : (i.rank.val : ℤ) ≠ 4 := by
    intro eq; apply non; exact Fin.ext (by exact_mod_cast eq)
  have pos := b.b.slip.H_pos
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num) pos.le).trans (h.deep nr), fun near => ?_⟩
  by_cases cap : (i.rank.val : ℤ) = 3
  · exact (h.pocket cap).mono b.b.slip.dial_Δ_pos.le (by norm_num)
  have far : 4 * b.b.hall.d ^ s 630 ≤ b.b.hall.ann.level x := h.high (by omega)
  exfalso
  chill (Relay.Fly.Chill.event hp he) [far, near.two_mul (by positivity)]

variable [Script] [T.Glide.Early] [Relay.Cordial] [Relay.Loom] [Relay.Head]
variable [T.Disk.Atlas] [Geo.Ward] [Geo.Scallops]

attribute [local instance] Scenario.calendar

private theorem gateway [Zoom] [Desk] [Desk.Compact] [Scenario]
    {b q t} (bid : Passport.Bid b q t) :
    View b.b := by
  have lane := bid.lane
  refine make bid.fresh ?_ ?_
  · intro i hi v e
    cases k : sector b.b.hall.lane i with
    | inner => exact inner bid.fresh k hi v e
    | relay =>
      have main := lane.symm.trans (sector_relay.mp k).2
      exact relay (Relay.Cordial.ok main) (bid.relay main) k hi v e
    | disk =>
      obtain ⟨far, other⟩ := sector_disk.mp k
      have guide := (bid.quay fun e => other (lane.trans e)).guide
      have coast := guide.coast (q := .full) (Passport.mem_outer.mpr ⟨hi, far⟩) v e
      have rank := T.Disk.Atlas.rank ((mem_cells_disk k).mp hi)
      refine ⟨by omega, ?_, ?_⟩
      · rw [rank]; intro e; contradiction
      · intro _ _ x lamp
        have lo := coast.level lamp
        have pos := b.b.slip.H_pos
        exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) pos.le).trans lo,
          private_ap bid.fresh other ((by positivity : 0 ≤ 0.2 * b.b.slip.dial.Hdiam).trans lo)⟩
  · rw [bid.hall]
    exact fun other _ => T.Disk.Atlas.radius other

variable [RSky.Lamp] [Cast] [NomNow]

theorem provideNow [Warden.Archive] [Warden.Now] [Passport.Draw] : Now where
  view := gateway (Passport.today_bid .full)

theorem provideAhead [NomNext] [TrayBed] [Warden.Next] [Passport.NextDraw] : Ahead where
  view := gateway (Passport.later_bid .full)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.Scope.provideNow
  SmoothBranching.ADS.Ext.D.Scope.provideAhead

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope
