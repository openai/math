module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.RedReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.StationShore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationParams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationAdvice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CorePlan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Calibrated I station

Here we go from site and ticket geometry to the full preparedness tests
at long stride, providing `Cal.RedReady`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet

set_option autoImplicit false
noncomputable section

section
open scoped Ultra.UPar

open Set Filter Slope Cal Bichar Geometry
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

open World (rim disk isCompact_disk)

namespace Shore

/-- Slight room for Ticket station portraits. -/
def room : Set (V 3) := {x | rad x < 0.13}

lemma subset : disk ⊆ room :=
  fun x hx => lt_of_le_of_lt (show rad x ≤ rim from hx) (show rim < 0.13 by norm_num [rim])

lemma radius {x : V 3} (hx : x ∈ room) : rad x ≤ Sector.R :=
  le_trans (le_of_lt hx) (by norm_num [Sector.R])

section

variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell} (h : Header φ r s)
include h

lemma small (hn : (300 : ℝ) ≤ φ.θ.S) : (s.rates φ.θ.a).κ < 1 / 100 := by
  rw [h.rates_κ]
  have h0 := (abs_lt.mp h.front.planned).1
  rw [Turf.Splan] at h0
  have he := one_div_le_one_div_of_le (by norm_num) hn
  rw [one_div (φ.θ.S : ℝ)] at he
  rw [one_div]
  exact (lt_inv_comm₀ h.κ_pos (by norm_num)).mpr (by linarith only [he, h0, hn])

lemma interior_red (t : ℝ) : (s.red t).1 ∈ interior disk := by
  refine interior_maximal (s := disk) (t := {x | rad x < rim})
    (fun x hx => le_of_lt (show rad x < rim from hx)) (isOpen_lt continuous_rad continuous_const) ?_
  change rad (s.sheet.phase t (s.src t)).1 < rim
  rw [h.setting.valid.rad_phase]
  exact (h.front.band ..).2.trans (by norm_num [rim])

lemma through (t : ℝ) : Through s.i (Hull (interior disk)) 0 (s.red 0) t := by
  refine ⟨h.lives_red .., fun u _ => ?_⟩
  change sp (tx u (pRay s.i 0 (s.red 0) u).1) ∈ interior disk
  rw [sp_tx, h.pRay_red]
  exact interior_red h u

lemma day {g : Met} (hp : Function.Periodic g (tx s.P 0))
    (eq : ∀ x : V 4, rad (sp x) ≤ 0.133 → g x = s.i x) :
    Day room s.P s.i (contracting 0 g) where
  turn := .of_periodic hp
  reg x hx := h.setting.setup.regular x ⟨rad_nonneg _, radius hx⟩
  germ x hx := by
    have hb : rad (sp x) < 0.133 := (show rad (sp x) < 0.13 from hx).trans (by norm_num)
    have he := ((continuous_rad.comp continuous_sp).continuousAt (x:=x)).eventually (ge_mem_nhds hb)
    filter_upwards [he] with y hy
    rw [contracting, contracting, eq y hy]

lemma today : Day disk s.P s.i s.contractingI :=
  (day h h.frame_red.periodic (fun _ _ => rfl)).subset subset

variable [Concord]

lemma red_event : redPoint s.contractingI (toSlope s.contractingI 0 (s.red 0)) = s.redPoint := by
  funext t
  rw [redPoint, ((today h |>.subset interior_subset).project (through h t)).2, h.pRay_red]
  rfl

lemma tangential :
    Tangential s.contractingI (toSlope s.contractingI 0 (s.red 0)) s.P
      s.κ ((s.rates φ.θ.a).α 0) := by
  have hv := h.frame_red.valid
  refine ⟨_, _, _, _, _, _, _, ?_, h.pole, h.periodic_src,
    (fun t x => (h.front.band t x).2.trans (by norm_num)), ?_, ?_, hv.b_pos 0, ?_⟩
  · intro x
    simp [Shell.contractingI, contracting, stamp]
  · intro t
    rw [((today h |>.subset interior_subset).project (through h t)).2, h.pRay_red]
    rfl
  · rw [← h.rates_κ, hv.κ_mul_α]
  · rw [← hv.κ_mul_α, ← hv.κ_mul_α]
    exact mul_lt_mul_of_pos_left hv.α_lt hv.κ_pos

lemma portrait [Frame.ReadingAPI] [Slope.API] {g : Met}
    (d : Day disk s.P s.i g) (hn : (300 : ℝ) ≤ φ.θ.S) :
    Portrait disk s.P g (toSlope g 0 (s.red 0))
      (s.rates φ.θ.a).κ ((s.rates φ.θ.a).α 0) ((s.rates φ.θ.a).α 1) :=
  d.portrait h.frame_red (small h hn) (through h s.P)

lemma half [HeaderWorld] :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ pass disk s.contractingI (n*s.P),
      theta s.contractingI 0 w (n*s.P) < 1/2 := by
  have hf : Damping.Freq 2 s.i disk := by
    have hh := (h.damped.of_le (Nat.zero_le _)).ma.i
    norm_num at hh
    exact hh.subset (fun _ hx => radius (subset hx))
  obtain ⟨_, ⟨_, hb⟩, C, hC⟩ := hf
  refine (today h).eventual_half isCompact_disk h.P_pos (C:=C) hb (fun t ht _ hx => ?_)
  simpa only [sub_zero, abs_of_nonneg ht] using (abs_le.mp (hC hx.through)).2

end

public structure Space (env : Env) : Prop where
  size : (300 : ℝ) ≤ env.θ.S
  design : ∃ r : ℝ, 3 ≤ r ∧ env.design.Good env.circuit r

variable [SiteCore] [SiteData] {env : Env}

lemma bridge [SiteAssets] {s : Site} (h : SiteGood env true s) (hs : Space env)
    (x) (hx : x ∈ env.circuit.nodes) :
    ∃ b r σ, Hb.AtBridge s.P s.i (s.program.bridge x) b ∧
      Hb.Pinched r σ s.P b ∧ 1 < r - σ := by
  obtain ⟨_, hp, hb⟩ := h.marked.bridge x hx
  obtain ⟨_, ha, hd⟩ := hs.design
  refine ⟨_, env.design.rate x, env.design.gap, hb, hp rfl, ?_⟩
  linarith only [ha, (hd.rate x hx).1, hd.gap.2]

variable [HeaderFace] [Frame.ReadingAPI] [Concord] [Slope.API]

section
variable [HeaderWorld] [SiteAssets] [ContactAPI]
  [Hb.SeamAPI] [Hb.EndAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.QuotientAPI]

public lemma porch {s : Site} (h : SiteGood env true s) (hs : Space env) :
    ∃ z, Porch disk s.P s.shell.contractingI z
      (s.shell.rates env.θ.a).κ ((s.shell.rates env.θ.a).α 0) ((s.shell.rates env.θ.a).α 1) := by
  have h0 := h.header
  have d := today h0
  have hp := portrait h0 d hs.size
  rw [h0.rates_κ] at hp ⊢
  have hx : s.shell.κ ≤ 0.01 := hp.weights.κ_lt.le.trans (by norm_num)

  obtain ⟨hf, hd, hg⟩ := d.classify isCompact_disk.isClosed (fun _ hx => radius (subset hx))
    h.dag h.geo.poles h0.pole h0.gentle hx (bridge h hs)
  refine ⟨_, hp, isCompact_disk, d.regular, ?_, hf, hd, hg, half h0, tangential h0⟩
  rw [red_event h0]
  exact h.winds

end

open Stab

variable [Stab.Bench] [Scope] [Venue]

/-- Decoded ticket I metric. -/
def melt (s : Stab.Station) : Met := fun x =>
  EAlg.Reduced.decode ((Scope.u s).uncurry x)

lemma ticket {s : Stab.Station} (h : Surface env s) (hs : Space env) :
    let g := contracting 0 (melt s)
    let r := Scope.rates s
    (∀ y, rad (sp y) < 0.13 → Sliced (g y)) ∧
      ∃ z, Portrait disk (Scope.P s) g z r.κ (r.α 0) (r.α 1) := by
  have per : Function.Periodic (melt s) (tx (Venue.site s).P 0) := by
    rw [h.period]
    intro x
    rw [melt, melt]
    simp [Ground.uncurry, sp_add, h.per_u _]
  have d := day h.header per (fun x hx => (h.i x hx).symm)
  dsimp only
  rw [← h.period, ← h.rates]
  exact ⟨fun y hy => (d.regular y hy).sliced, _, portrait h.header (d.subset subset) hs.size⟩

structure PinRates (env : Env) (s : Stab.Station) (fw : Firmware) (a b : ℝ) : Prop where
  surface : Surface env s
  period : Scope.P s = fw.P * Real.log 2
  k : (Scope.rates s).κ = fw.κ
  lo : (Scope.rates s).α 0 = a
  hi : (Scope.rates s).α 1 = b

open Stab.Venue EngineConfig

lemma span (hs : Space env) {s : Stab.Station} {F : Firmware} {a b : ℝ}
    (h : PinRates env s F a b) :
    let g := contracting 0 (melt s)
    (∀ y, rad (sp y) < 0.13 → Sliced (g y)) ∧
      ∃ z, Portrait disk (F.P * Real.log 2) g z F.κ a b := by
  rw [← h.period, ← h.k, ← h.lo, ← h.hi]
  exact ticket h.surface hs

lemma prints [EngineConfig] [Era] [Issue] (hs : Space env) (book : ℕ → Stab.Station) {b}
    (hm : ∀ n, Issue.i n = melt (book n))
    (ht : ∀ᶠ n in atTop, PinRates env (book n) fw (Era.cal.alpha script n) b) :
    Prints (fw.P * Real.log 2) Issue.gi fw.κ (fun n => Era.cal.alpha script n) b where
  sliced := by
    filter_upwards [ht] with n h y hy
    rw [Issue.gi, hm n]
    exact (span hs h).1 y hy
  fire := by
    filter_upwards [ht] with n h
    rw [Issue.gi, hm n]
    exact (span hs h).2

lemma source
    [HeaderWorld] [SiteAssets] [ContactAPI] [AffAPI]
    [Hb.SeamAPI] [Hb.EndAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.QuotientAPI]
    [bs : BaseStation] [cfg : EngineConfig] [e : Era] [i : Issue]
    (hs : Space env) (hl : 0 < fw.lo) {b} (s : Stab.Station)
    (h : PinRates env s fw script.lim b) (hg : SiteGood env true (site s))
    (hb : bs = Cyl.station (site s).p (site s).g)
    (book : ℕ → Stab.Station)
    (hm : ∀ n, Issue.i n = melt (book n))
    (ht : ∀ᶠ n in atTop, PinRates env (book n) fw (Era.cal.alpha script n) b) :
    ∃ x : EmitterStart, @Ready x bs cfg e i := by
  obtain ⟨z, hz⟩ := porch hg hs
  rw [h.surface.rates, h.lo, h.hi, h.k] at hz
  have ht' := prints hs book hm ht
  rw [← h.period, ← h.surface.period] at ht'
  exact ready (z:=z) (by rw [hb]; exact hz) (by rw [hb]; exact ht') hl

end Shore

/-! ### Applying source at calibration -/

open Shore Stab Stab.Venue Ultra Param

variable [Device] [Program]

section
variable [CPU.Built] [CPU.Annual] [DeviceOK] [CPU.AnnualOK]

lemma year_alpha [Running] :
    Ev (∀ᶠ n : ℕ in atTop, (CPU.actual (cal.label n)).req.alpha1 = cal.alpha Program.script n) := by
  have h : Ev (∀ n : ℕ, Y ≤ cal.yearOfCycle n →
      (CPU.actual (cal.label n)).req.alpha1 = cal.alpha Program.script n) := by
    rw [ev_forall]
    intro n
    rw [ev_imp]
    intro hn
    let : CPU.Scale := ⟨cal.h (cal.yearOfCycle n)⟩
    have hac : CPU.AliveCycle n := (late_Y.mono hn).alive
    exact hac.plate.alpha1
  filter_upwards [h] with _ hi
  exact (cal.tendsto_yearOfCycle.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop Y)
    |>.mono fun _ => hi _

end

variable [SiteCore] [SiteData] [Stab.Bench] [Stock] [Scope] [Venue] [Channel]
    [CoreSeed] [Fork] [CoreSeedOK] [ChannelOK] [StockParams] [SurfaceChannel]

lemma rates_event {q : Hy Req} (h : IsTiny q) :
    Ev (PinRates labEnv (factory q) Device.fw q.alpha1 ((Scope.rates generic).α 1)) := by
  have p := StockParams.ticket q h
  filter_upwards [SurfaceChannel.ticket h, p.period, p.κ, p.alpha1, p.alpha2]
    with _ s hp hk hx hy using ⟨s, hp, hk, hx, hy⟩

variable [CPU.Built] [CPU.Annual] [DeviceOK] [CPU.AnnualOK]

lemma book_event [Running] :
    Ev (∀ᶠ n : ℕ in atTop, PinRates labEnv (CPU.ticket (cal.label n)) Device.fw
      (cal.alpha Program.script n) ((Scope.rates generic).α 1)) := by
  have h : Ev (∀ n : ℕ, PinRates labEnv (CPU.ticket (cal.label n)) Device.fw
      ((CPU.actual (cal.label n)).req.alpha1) ((Scope.rates generic).α 1)) :=
    ev_forall.mpr fun _ => rates_event (CPU.AnnualOK.late _).tiny
  filter_upwards [year_alpha, h] with _ hy h
  filter_upwards [hy] with n hn
  rw [← hn]
  exact h n

public lemma redReady [Running] [ELog] [ESeal] [HeaderFace] [SiteAssets] [HeaderWorld] [Frame.ReadingAPI]
    [Hb.SeamAPI] [Hb.EndAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.QuotientAPI]
    [Concord] [Slope.API] [ContactAPI] [AffAPI]
    [Costumer] [Ha.Recorder] [DeskService] [Cusp.Engine] [DeskAPI] [CostumerAPI]
    [Projection.DeviceStory] [BootPlan] [BootPlanOK] [CorePlan] : RedReady where
  ready := by
    have lo : Ev (0 < Device.fw.lo) := by
      refine Projection.DeviceStory.story.mono ?_
      intro u h
      obtain ⟨s, hs, hf⟩ := h.choose Device.fw.lo ⟨le_rfl, Rat.cast_le.mpr h.valid.width.le⟩
      obtain ⟨d, hd, rfl⟩ := CostumerAPI.desk hs
      have hon := (DeskAPI.air (CostumerAPI.gift hd).works).on
      exact Rat.cast_pos (K := ℝ) |>.mp (hf.alpha1 ▸ hon.red.valid.α_pos 0)
    have room : Ev (Space labEnv) := by
      filter_upwards [BootPlanOK.good, CorePlan.plan,
        show Ev (3 ≤ Param.Λ) by upar, show Ev ((300:ℝ) ≤ Param.S) by upar] with _ hd he h hs
      rw [← he] at hd
      exact ⟨hs, Param.Λ, h, hd⟩
    filter_upwards [room, lo, rates_event tiny_baseReq, SurfaceChannel.later, ESeal.ev, book_event]
      with _ hs hl hr hg he ht
    let : BaseStation := ELog.base
    let : Issue := ELog.issue
    let : BiGauge := ELog.gauge
    let : ECore := ELog.core
    let : Merger.PinChoice := ELog.pin
    exact source (bs := ELog.base) (cfg := config) (i := ELog.issue) (e := era)
      hs hl working hr hg.good he.base _ (fun n => funext (he.issueI n)) ht

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Emitter.Facet.redReady

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet
