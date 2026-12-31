module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Remark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Draw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTreaty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierErosion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Atlas
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Identity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.OrthPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Licensing the geometry

Verifying the annual geometry and crossings used for WKB in
the actual years. The key is to use the same checks of short chords
independently of the kind of outer pens called for — relay or disk.
Knowing the budgets, including for a cheap application ahead of time,
we can use those constructions to supply the rest of the checks.

For erosion, we need very little of the protection properties here:
we use some spatial layout, that the lamps of outer pens can't reach
into an area where a previous transition might be computed. This
lets us work bilaterally between years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped KArith
open ZoomCalc Stage Desk Relay D.Geo Rotate Calendar Warden

attribute [local instance] Scenario.calendar

local notation "t₀" => Toll.base current.slip.year

variable [Request] [Design] [Forecast]

theorem off_depth [Zoom] (b : Slip) :
    5 * b.dial.W < 0.2 * b.dial.Hdiam := by
  change _ < 0.2 * (((c 42 : K) / 2) * _)
  rw [← mul_assoc]
  have h : 100 ≤ (c 42 : K) := Nat.ofNat_le_cast.mpr (by eprice [])
  exact mul_lt_mul_of_pos_right (by karith [h]) b.dial_W_pos

theorem wage69 [Zoom] (b : Brochure) : b.slip.x * c 69 ≤ (Toll.base b.slip.year).charge := by
  change _ ≤ b.slip.x * c 99
  eprice [b.slip.pos]

variable [Block] [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]

/-! ## Preparing sky comparisons -/

section
variable [Zoom] [Desk] [Compact] [Scenario]
variable [RSky.Lamp] [Cast] [Hand] [NomNow]

theorem width_now [ElemTheory] [Draw] :
    UniformZ ((slip 0).x * c 92) (Function.uncurry (base current.nom)) := by
  refine (Draw.today.coat.lining Draw.today.fresh).uniform.mono' ?_
  change wage ≤ _
  unfold wage stipend
  split <;> eprice [(slip 0).pos]

variable [NomNext] [TrayBed] [Home] [Tray] [Next]

theorem quiet_pair (v x) : High 0 (current.nom v x - ahead.nom v x) :=
  (next_nom_vs_now v x).high (by eprice [(slip 0).pos])

open scoped Matrix in
theorem quiet_pair_sky (v x) : High 0 (base current.nom v x - base ahead.nom v x) := by
  have h : Price 0 (wind v).mᵀ := (wind v).symm.price_m
  rw [base, base, Breeze.base, Breeze.base, ← sub_mul, ← mul_sub]
  simpa only [zero_add] using!
    (h.mul_high (quiet_pair (v 2) ((wind v).pos x))).mul_price (wind v).price_m

end

variable [Widget] [Press] [T.Disk.Engine]

/-! ## Geometry on the main lane -/

namespace Bid
variable [Zoom] [Desk] [Compact] [Scenario]
variable [Rider] [Cordial]
variable {s : Stagebill} {q t} (h : Bid s q t) (hl : Scenario.lane = .main)
include h hl

/-- Offstage via relay layout. -/
theorem relay_off [Gulf.Pierhead] [Fly.Erosion] : OffStage s.b q := by
  intro a ha e v x hx hp
  rw [Brochure.stave, Ticket.stave, h.relaySector hl ha] at hx
  have hc := h.relay_cell hl ha
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  by_cases hi : a.rank = 4
  · obtain ⟨b, hb, rfl⟩ := hx
    exact (Fly.Erosion.high (Cordial.ok hl) (h.relay hl) v hc hi).avoids e hb hp
  · have hy := Gulf.Pierhead.layout (Cordial.ok hl) (h.relay hl) 0 (.inl rfl)
      ⟨hc, (mem_outer.mp ha).2⟩ (.inr ⟨e, hx⟩)
    refine (off_depth _).trans_le (le_trans ?_ (hy.deep ?_))
    · exact mul_le_mul_of_nonneg_right (by norm_num) s.b.slip.H_pos.le
    · intro e; exact hi (Fin.ext (by change _ = 4; omega))

variable [Forecast.Ready]

theorem relay_face [Sing] (a) (ha : a ∈ outer (all s.b q)) :
    FacingAz (pitch s.b a) (s.b.slip.leaflet.ratio a)
      (slip 0).time.slow s.b.hall.mz (slip 0).time.inherited (s.b.stave q a) (s.b.band q a) := by
  intro v w t z ht hz
  have ha0 := h.az ht (h.hall ▸ hz)
  rw [h.axial hl hz] at ha0 ⊢
  simp only [Brochure.stave, Brochure.band, Ticket.stave, Ticket.band, h.relaySector hl ha]
  refine Sing.faces (Cordial.ok hl) (h.relay hl) (h.relay_cell hl ha) ?_ (time_int ht)
  refine ⟨ha0, ?_, fun h => (h rfl).elim⟩
  exact ⟨fun a b c => (h.graze ht a b c).1, fun a b c => (h.graze ht a b c).2.1,
    fun a c => (h.graze ht a 0 c).2.2⟩

variable [Head] [ArcTheory] [ElemTheory] [Ward] [D.Geo.Pair] [Warrant]

theorem relay_self [Treaty] (ht : t = Toll.base s.b.slip.year) :
    License s.b q (broad t) t t.η := by
  have hi := Treaty.give (Cordial.ok hl) (h.single hl ht) (Order.aware_broad _)
  refine h.license ⟨h.yaw, le_rfl⟩ (.broad h.fresh ..) ?_
  rw [h.hall]
  exact hi.outer false

end Bid

/-! ## Bilateral license -/

variable [Head]

section
variable [Zoom] [Desk] [Compact] [Scenario]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext]
variable [Hand]

structure Joint (P : Tabs.Weather (Fin 3)) (σ : ℝ) : Prop where
  now : License current .full P t₀ σ
  lite : License ahead .lite P t₀ σ
  after : (folio current .full).After P t₀ (all current .full) (folio ahead .lite) (all ahead .lite)

theorem accepted [Draw] [NextDraw] [Ward] : Accepted (broad t₀) where
  now := .broad Draw.today.fresh ..
  ahead := .broad NextDraw.later.fresh ..
  guest := broad_clearG _ _ _
  relay := Order.aware_broad _

variable [Archive] [Now] [Draw] [TrayBed] [Next] [NextDraw]
variable [Forecast.Ready] [ArcTheory] [ElemTheory] [D.Geo.Pair] [Warrant]
variable [Rider] [Cordial] [Treaty]

theorem joint_main (hl : Scenario.lane = .main) {P} (hc : Accepted P) :
    Joint P (t₀).η := by
  have hi := Treaty.give (Cordial.ok hl) (basket_ok hl) hc.relay
  have y := today_bid .full
  have hs : (t₀).η ∈ Set.Icc 0 (t₀).η := ⟨y.yaw, le_rfl⟩
  have hz : zone ahead.vintage ⊆ zone current.vintage :=
    zone_shrink rfl (sendsTo today) y.fresh
  have hm := y.license hs hc.now (hi.outer false)
  have hn := lite_bid.license hs hc.ahead ((hi.outer true).mono le_rfl le_rfl hz)
  exact ⟨hm, hn, hm.after hn rfl rfl (sendsTo today) (hi.allow true) (hi.after rfl)⟩

end

/-! ## Guest -/

section

open D.G D.G.Head
variable [Pen.Press] [Camera] [Flute] [Heads] [D.E.Size] [Maker] [Office] [Company]
variable [D.Geo.Pair] [CameraLaw]

section
variable [Zoom]

omit [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script] in
theorem License.exhibit [Jump] {b : Brochure} {σ : ℝ}
    (h : License b .full (broad (Toll.base b.slip.year)) (Toll.base b.slip.year) σ)
    (hi : b.filmIssue.Credible) :
    Exhibit b where
  credible := hi
  step hm := step_move hi hm
  welcome := h.welcome hi (Toll.base_thin _) (wage69 _) (broad_clearG _ _ _)

end

variable [Forecast.Ready] [FrontTheory] [T.Glide.Safe]
variable [RSky.Lamp] [Cast] [NomNow] [NomNext]

variable [DSL.ChartTheory] [Wind]

theorem Joint.tour [Zoom] [Desk] [Compact] [Scenario] [Hand]
    {P σ} (h : Joint P σ)
    (hg : ClearG current.filmIssue P t₀ σ) (hoff : OffStage ahead .lite) :
    Tour current ahead P t₀ where
  now := h.now.valid
  ahead := h.lite.valid
  after := h.after
  welcome := h.now.welcome credible_now (Toll.base_thin _) (wage69 _) hg
  earlier := License.earlier (z := ahead) credible_now rfl (sendsTo today) h.lite rfl hoff

variable [Archive] [Now] [Draw] [TrayBed] [Next] [NextDraw]
variable [ArcTheory] [ElemTheory] [Warrant]
variable [Rider] [Cordial] [Treaty] [Gulf.Pierhead] [Fly.Erosion]

/-- Including extra probes. -/
public theorem remark : Remark where
  tour hl hc := (joint_main hl hc).tour hc.guest (lite_bid.relay_off hl)

end

/-! ## Licensing either lane -/

variable [T.Disk.Atlas]

section
variable [Zoom] [Desk] [Compact] [Scenario]

namespace Bid
variable {s : Stagebill} {q t} (h : Bid s q t)
include h

theorem off [Rider] [Cordial] [Gulf.Pierhead] [Fly.Erosion] :
    OffStage s.b q := by
  by_cases hl : Scenario.lane = .main
  · exact h.relay_off hl
  · intro a ha e v x hx _
    have hy := ((h.quay hl).guide.coast ha v e).level hx
    exact (off_depth _).trans_le (hy.trans (le_abs_self _))

variable [ArcTheory] [ElemTheory] [Ward] [D.Geo.Pair] [Warrant]

theorem disk_license (hl : Scenario.lane ≠ .main) :
    License s.b q (broad t) t 0 := by
  have hq : T.Disk.Quiet s.b (zone s.b.vintage) := by
    intro v x hx
    rw [h.lining.quiet v hx, sub_self]
    exact .zero
  exact h.license ⟨le_rfl, h.yaw⟩ (.broad h.fresh ..) ((h.quay hl).guide.outer hq _ _)

variable [Forecast.Ready] [Rider] [Cordial]

theorem unary [Treaty] (ht : t = Toll.base s.b.slip.year) :
    ∃ σ, License s.b q (broad t) t σ := by
  by_cases hl : Scenario.lane = .main
  · exact ⟨_, h.relay_self hl ht⟩
  · exact ⟨_, h.disk_license hl⟩

variable [Sing] [Grain] [Peaks] [Loom] [Facia] [Lock] [Scallops]

omit [ArcTheory] [ElemTheory] in
theorem tested {σ} (hm : License s.b q (broad t) t σ) :
    Evidence (slip 0).time s.b q t := by
  apply h.evidence hm
  by_cases hl : Scenario.lane = .main
  · exact h.relay_face hl
  · intro a ha v w u z ht hz
    exact (h.quay hl).guide.facing ha (time_int ht) hz (h.az ht (h.hall ▸ hz))

theorem own [Treaty] (ht : t = Toll.base s.b.slip.year) :
    Evidence (slip 0).time s.b q t :=
  (h.unary ht).elim fun _ => h.tested

end Bid
end

variable [Forecast.Ready] [ArcTheory] [ElemTheory] [Ward] [D.Geo.Pair] [Warrant]
variable [Rider] [Cordial] [Treaty]
variable [RSky.Lamp] [Cast] [NomNow] [Archive] [Now] [Draw]

theorem joint [Zoom] [Desk] [Compact] [Scenario] [Hand]
    [NomNext] [TrayBed] [Home] [Tray] [Next] [NextDraw] :
    ∃ σ, Joint (broad t₀) σ := by
  by_cases hl : Scenario.lane = .main
  · exact ⟨_, joint_main hl accepted⟩
  · have h := today_bid .full
    have u := h.disk_license hl
    have v := lite_bid.disk_license hl
    have k := lite_bid.quay hl
    have hq : T.Disk.Quiet ahead (zone current.vintage) := by
      intro b x hx
      have e : base current.nom b x = ahead.hall.ann.gCart x := h.lining.quiet b hx
      rw [← e]
      exact (quiet_pair_sky b x).sub_symm
    exact ⟨0, u, v, u.after v rfl rfl (sendsTo today) (k.guide.allow hq _ _)
      ((h.quay hl).guide.after k rfl rfl quiet_pair _ _ _ _)⟩

/-! ## Actual licenses -/

section
variable [Sing] [Grain] [Peaks] [Loom] [Facia] [Lock] [Scallops]

public theorem current_license : Current where
  get := (today_bid _).own rfl
  width := width_now

variable [NomNext] [TrayBed] [Home] [Tray] [Next] [NextDraw]

public theorem future_license : Future where
  get := (later_bid _).own rfl
  lite := joint.elim fun _ j => lite_bid.tested j.lite
  lite_high := (later_bid _).own rfl
  after := joint.elim fun _ j => j.after
  width := (NextDraw.later.coat.lining NextDraw.later.fresh).uniform

end

open D.G D.G.Head
variable [Pen.Press] [Camera] [Flute] [Heads] [D.E.Size] [Maker] [Office] [Company]
variable [FrontTheory] [T.Glide.Safe] [CameraLaw] [Jump]

public theorem gallery : Gallery where
  get := ((today_bid .full).unary rfl).elim fun _ l => l.exhibit credible_now

variable [NomNext] [TrayBed] [Home] [Tray] [Next] [NextDraw]
variable [DSL.ChartTheory] [Wind] [Gulf.Pierhead] [Fly.Erosion]

public theorem nextGallery : NextGallery where
  get := ((later_bid .full).unary rfl).elim fun _ l => l.exhibit credible_next
  earlier := joint.elim fun _ j => (j.tour (broad_clearG _ _ _) lite_bid.off).earlier

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.Passport.remark
  SmoothBranching.ADS.Ext.Silo.Passport.current_license
  SmoothBranching.ADS.Ext.Silo.Passport.future_license
  SmoothBranching.ADS.Ext.Silo.Passport.gallery
  SmoothBranching.ADS.Ext.Silo.Passport.nextGallery

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
