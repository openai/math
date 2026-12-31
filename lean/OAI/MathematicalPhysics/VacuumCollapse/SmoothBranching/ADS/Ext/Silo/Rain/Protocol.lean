module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Record
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Remit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Portal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderWalls
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceInterval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain.Cooper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Issuing the rain tests

Integrate the rain tests at each year of the compact iteration, via
the note mechanism (applying Remit). ADS: in particular,

* For actual convergence we have a real metric at every relevant
  positive year. We have the needed bare density price by the
  receipt of each year.
* For optical integrals at low inclination here we have plate
  geometry and comparison, again using the year's receipt. And on
  satellite overlaps perfect vanishing of the correction (farewell).
* Through the lower exposure we are within price of the stationary
  field (current year), through the upper one within price of the
  outer metric. This secures matching in the limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Set Ultra ZoomCalc Desk Stage Stage.Scenario
open Harbor
open scoped FastInstances FastInstances.Elementwise

attribute [local instance] Scenario.calendar

private theorem shell_exact [Zoom] {x} (hx : x ∈ shellK) :
    ExactPrice 0 (Hall.radius x) :=
  ⟨(Price.ofNat 4).of_le (le_trans (by norm_num) hx.1) (hx.2.trans (by norm_num)),
    ExactPrice.one.low.of_abs_le
      (le_trans (by norm_num) (hx.1.trans (le_abs_self _)))⟩

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
  [Bell] [AlmanacTables] [Script]

section
variable [Zoom] [Desk] [Compact] [Scenario]

variable [T.Glide.Early] [FrontTheory]

private theorem travels : Moves where
  radius _ h := by rw [disc_prod] at h; exact Hall.radius_lip (High.price h.1)
  length _ h := by rw [disc_prod] at h; exact Hall.length_lip (High.price h.2)
  signal b h := by
    rw [disc_prod] at h
    exact sound.signal_lip fog_pos (shell_exact b.shell) b.band (High.price h.1) (High.price h.2)
  floor _ h := by
    rw [disc_prod] at h
    exact sound.floor_lip (by eprice []) (High.price h.1)

private theorem port_pow {q : ℝ} (hq : 1 ≤ q) :
    0 ≤ scenario.pow q ∧ scenario.pow q ≤ hall.d := by
  have both : ∀ [UIdx], 0 ≤ d ^ q ∧ d ^ q ≤ d := fun [_] => ⟨Real.rpow_nonneg d_pos.le _,
    (Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le hq).trans_eq (Real.rpow_one _)⟩
  have pos : Ev (0 ≤ scenario.atWorld (d ^ q)) :=
    Eventually.of_forall fun _ => (@both world).1
  have le : Ev (scenario.atWorld (d ^ q) ≤ point.hall.d) :=
    Eventually.of_forall fun _ => (@both world).2
  have rd : Reads (scenario.pow q) (scenario.atWorld (d ^ q)) :=
    (FrontTheory.link.d.moderate.of_bound (Budget.Bound.of_le pos le)).reads
  exact ⟨Reads.zero.le rd pos, rd.le FrontTheory.link.d le⟩

private theorem port_small : scenario.s ≤ hall.d := by
  exact FrontTheory.link.s.le FrontTheory.link.d
    (Eventually.of_forall fun _ => by let := world; exact narrow)

variable [Morn] [Shed] [Legacy] [Harbor.Stable]

/-- Model on the part of the shell where we are testing upper
matching; enough room at both ends. -/
private theorem roof_link (main : lane = .main) :
    ModelsOn scenario.shed (roof point) upperK := by
  have safe := Harbor.Stable.safe main
  intro x hx
  apply safe.model
  have hr : 0 < AxK.srad x := (show (0:K) < 3.1998 by norm_num).trans_le hx.2
  have un : AxK.sdir x ⬝ᵥ AxK.sdir x = 1 := by
    rw [AxK.sdir, smul_dotProduct, dotProduct_smul, ← square, smul_eq_mul, smul_eq_mul]
    change (AxK.srad x)⁻¹ * (_ * AxK.srad x ^ 2) = 1
    field_simp
  have hz := (safe.height_size _ un).2
  have nonneg := (port_pow (q := s 270)
    (by exact_mod_cast s_pos (q := 270) (by decide))).1
  have hh : scenario.height (AxK.sdir x) ≤ hall.d :=
    hz.trans ((mul_le_of_le_one_left (show 0 ≤ scenario.s from sound.s_pos.le)
      (by linarith only [nonneg])).trans port_small)
  have gap : scenario.gap ≤ hall.d := by
    apply (port_pow _).2
    have hp : (1:ℝ) ≤ s 271 := by exact_mod_cast s_pos (q := 271) (by decide)
    exact hp.trans (le_add_of_nonneg_left T.sVal_pos.le)
  refine ⟨hr, le_trans ?_ hx.2, hx.1.2.trans (by norm_num)⟩
  linarith only [hh, gap, FrontTheory.conditions.d_le_eta.trans sound.eta_tiny]

end

open Ell Room.Station Warden

variable [Forecast.Ready] [T.Glide.Early] [FrontTheory]
  [Respond] [KRespond] [Morn] [Shed] [Legacy] [Harbor.Stable]
  [DawnProgram] [Backdrop] [DawnStock]
  [Cast] [Written] [BoxOffice]
  [NomNow] [NomNext] [TrayBed] [OutBed] [TrayPlate]
  [Home] [Archive] [Entry] [T.Fill.Entry] [Tray] [Keep] [LowTheory]
  [TransferTheory] [ArcTheory] [FilterTheory] [AxK.Theory]
  [D.Tail.PBFeeds] [Plate.Gallery] [Plate.Portal] [Plate.Theory]

variable [D.Geo.Widget] [Relay.Loom] [Relay.Press] [T.Disk.Engine]
  [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker] [RSky.Lamp]
  [TrayCoat] [Bowl.Receipt] [Room.Farewell]

theorem issueRain : credit.Write where
  done := by
    intro _ _ _ _ _
    have optical : (Calendar.slip 0).age ≠ 0 → ∃ p Y, Heat p Y := by
      intro age
      obtain ⟨Y,c⟩ := Plate.Portal.compass age
      have ready := Plate.Portal.ready
      refine ⟨_, Y, c, ready.works.target.regular 0, ready.near 0, ?_, ?_⟩
      · intro main z hz off
        exact Room.Farewell.vacant main age _ hz (le_trans (by norm_num) off.1)
      · exact fun z h c u => Bowl.Receipt.bare_graph 0 _ h _ u c
    have match_main : Ev (point.lane = .main →
        Match point.mark point.hall (page point Hand.old) (point.baseMist Hand.old)
          (roof point)) := by
      refine ev_imp.mpr fun hm => ?_
      have main : lane = .main := hm.exists.choose_spec
      refine match_test ((BoxOffice.ticket main).baseReel.models.mono (subset_univ _))
        (roof_link main) ?_ ?_
      · intro age x hx
        apply Room.Farewell.lower main age
        rcases hx.2 with l|h
        · exact Or.inl ⟨le_trans (by norm_num) hx.1.1,l.trans (by norm_num)⟩
        · exact Or.inr (le_trans (by norm_num) h.1)
      · exact fun age x hx => Room.Farewell.upper main age x
          (le_trans (by norm_num) hx.2) (hx.1.2.trans (by norm_num))
    have vac : VacuumPrice := Bowl.Receipt.bare_density 0
    filter_upwards [venue_period, counted (fun _ => vac), warmed travels optical, match_main]
      with _ v n e m
    exact ⟨v,n,e,m⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Silo.Rain.issueRain

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Rain
