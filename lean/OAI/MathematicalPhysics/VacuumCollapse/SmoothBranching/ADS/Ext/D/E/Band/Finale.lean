module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriLocker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Sounding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignEraseLease
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Coming to tempo

ADS dann. Combining axial inertia and the acquisition process
for final joint clearance: combine the prior recovery law (which can be
used for our entire process), calibration and steering.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band

set_option autoImplicit false

noncomputable section

open ZoomCalc Engine Place Campaign Silo Stage

variable [Request] [Design] [Forecast]

/-! ## From an arm to harbor -/

section
variable [Size] [Socket] [Charter] [Zoom]
variable {i : G.Issue} {z : Slip} {o : Office (volume i)}
variable [LabTheory] [Kiln.Archery] [IntegrationTheory] [BoilerTheory]

/-- The docket of claims after the positive steps.
Supports the final matching and axial comparisons in `Sending.harbor`. -/
private theorem sending {s bat k} (m : Mooring i z o s bat k) {y}
    (v : Step.Exit z o (plate o k) y) :
    Sending bat z o (reserve o s) k y := by
  have r := opening_cut (b := volume i)
  have r' : Running (volume i) (Ark.sunset (volume i)) :=
    ⟨Age.dawn_valid (Nat.succ_pos _) le_rfl, by simp [Age.dawn, Age.late]⟩
  have mt := m.boarded.mount
  have hi := mt.legal r rfl
  have ho := v.valid.toLegal
  exact {
    toBoarded := m.boarded
    gantry := m.gantry
    valid := v.valid
    moving := v.moving
    real := v.real
    porch := v.porch
    deep := fun p a lo top => v.early 0 p ⟨a, lo, top⟩
    shallow := fun p a lo top => v.late 0 p ⟨a, lo, top⟩
    far := fun hp h => m.yard.quiet_axis r' m.honest.quiver r ho hi v.valid.touch hp h 0
    incoming := (m.sonar r).slip hi mt.moves
    outgoing := (m.sonar r').slip ho v.moving }

variable [Pre.Theory] [Step.Theory] [Microwave.Power]

private theorem acquire (h : Badge i z o) :
    ∃ s, o.Identity s ∧
      ∀ (bat : Bat i) down, bat.Charged z o.oracle.venue down →
        ∀ k, Arm bat z o s k → ∃ y, Ark.Harbor bat z o y := by
  obtain ⟨s, st⟩ := Microwave.Power.flame i z o h.honest
  have identity := LabTheory.identity h st
  refine ⟨reserve o s, identity, fun bat down ch k ha => ?_⟩
  have m : Mooring i z o s bat k := ⟨h, st, identity, ⟨down, ch⟩, ha⟩
  obtain ⟨Y, F, ent⟩ := Pre.Theory.enter m
  obtain ⟨y, v⟩ := Step.Theory.tally i z o s bat k Y F m ent
  exact ⟨y, (sending m v).harbor⟩

end

/-! ## At the joint venue -/

private theorem gain [Zoom] (s : Slip) :
    high s ≤ 100 * s.year.P 2 ∧ s.x ≤ s.year.spin := by
  unfold high Year.P Year.p
  rw [show (2 : Year.Rank).val = 2 from rfl]
  constructor <;> eprice [s.pos]

variable [Block] [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

private theorem next_dial : sequel.dial = annual.dial ∧ sequel.x = annual.f :=
  letI := Scenario.calendar
  have g : nowTicket.slip.SendsTo sequel := Calendar.sendsTo Calendar.today
  ⟨congrArg Dial.atPrices (nowTicket.slip.dialPrices_step _ g.age_ne_zero g.page g.old g.x), g.x⟩

end

variable [Size] [Cast] [Radios] [Network] [Charter] [Socket]
variable [RSky.Lamp] [NomNow] [NomNext] [MixBed] [Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [G.Maker] [G.Office]
variable [Docket] [Lease] [LabTheory]

/-- Check we can indeed invoke prior recovery: including stability width,
depth level and prices at the joint venue. -/
private theorem joint_badge [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Badge manifest sequel embassy := by
  have s := LabTheory.shelter Docket.honest
  have g := gain sequel
  have d := next_dial
  have w : Avg.Wide (sequel.x * c 90) (fund embassy.a) := fun _ hx =>
    Set.Subset.trans (disc_anti (s.radius_bound.trans (by
      rw [d.2]; eprice [annual.yr.pos]))) (s.fund_width hx)
  have low : ∀ x ∈ fund embassy.a, Fuzzy (1e-19 * sequel.dial.Ldiam) (annual.ann.level x) := by
    intro x hx
    rw [d.1]
    exact hx.1.trans_left (by
      have p := (floor_mark annual).pos
      unfold floor at p ⊢
      linarith only [p])
  refine ⟨Docket.honest, fun a _ h p hp => ?_⟩
  exact (Lease.main_rec a w low ⟨h, rfl, rfl⟩ hp).mono (min_le_min g.1 (by gcongr; exact g.2))

variable [Kiln.Archery] [IntegrationTheory] [BoilerTheory]
variable [Pre.Theory] [Step.Theory] [Microwave.Power]

public theorem tempo : Tempo where
  renew := acquire joint_badge

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.tempo

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band
