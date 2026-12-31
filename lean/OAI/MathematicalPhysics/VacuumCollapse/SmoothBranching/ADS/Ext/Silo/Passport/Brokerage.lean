module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Stamping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Vault
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Tracks.Footprints
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Quay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloTick

/-!
# Annual entrance conditions

For either year we see that with our budgets we're entering
the geometric regime required to use the short chords, the relay
geometry and the disk constructions. This also prepares for
the symmetry checks (both years, periods of the year in progress).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Desk Calendar D.Geo Rotate Relay

variable [Request] [Design] [Forecast] [Block]

section
variable [Widget] [Press] [T.Disk.Engine] [Head] [Zoom]

/-- Clear weather for stamping the short chords. -/
def ClearYear (b : Brochure) (q : Survey) (P : Tabs.Weather (Fin 3)) (t : Toll) (σ : ℝ) :
    Prop :=
  ∃ l : Wiring b.vintage, ClearD l q.mild P t (folio b q) (all b q) σ

theorem ClearYear.broad [Ward] {b : Brochure} (h : b.vintage.Fresh) (q t σ) :
    ClearYear b q (Passport.broad t) t σ :=
  h.wiring.elim fun l => ⟨l, .broad ..⟩

end

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Script]
variable [Zoom] [Desk] [Compact] [Scenario]

attribute [local instance] Scenario.calendar

local notation "y" => slip 0

namespace Bid

variable {u : Stagebill} {q t} (h : Bid u q t)
include h

theorem lane : u.b.hall.lane = Scenario.lane := h.hall ▸ rfl

theorem quay (hl : Scenario.lane ≠ .main) : T.Disk.Quay u.b t where
  lane := hl
  ticket := h.ticket
  nom := ⟨u.w, ⟨h.coat.minWidth,
    by
      rcases h.rate with ht|⟨_,_,ht⟩
      · rw [ht]; exact ⟨_, .inr (Toll.base_thin _)⟩
      · rw [ht]; exact ⟨_, .inl (Toll.base_thin _)⟩,
    by
      have shift (n : ℕ) : (OfScientific.ofScientific 1 false n : ℝ) = 10 ^ n := by
        rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
        push_cast
        rw [one_mul]
      have e : (1e500:ℝ) = 10 ^ 500 := shift 500
      rw [e]
      exact h.cushion, h.max_charge⟩, h.taut⟩

theorem tick {v v' a : K} (ht : Round (y).time.inherited (y).time.slow (v'-v) a) :
    Wallet.Tick u.b v v' a :=
  ⟨h.nom ht, fun a b c => (h.graze ht a b c).1, fun a b c => (h.graze ht a b c).2.1,
    fun t φ => (h.graze ht t 0 φ).2.2⟩

theorem yaw : 0 ≤ t.η := by
  rcases h.rate with ht|⟨_,_,ht⟩ <;> rw [ht] <;> exact (Toll.base_thin _).fee_nonneg

section
variable [Press] [T.Disk.Engine]

theorem margin {σ} (hs : σ ∈ Set.Icc 0 t.η) :
    MarginD u.b.vintage q.mild (all u.b q) t σ := by
  have ch (s : Slip) : s.x * c 69 ≤ (Toll.base s.year).charge := by
    change _ ≤ s.x * c 99
    eprice [s.pos]
  rcases h.rate with ht|⟨hi,hq,ht⟩
  · subst t
    exact .self h.fresh.seq (Toll.base_thin _) (ch _) hs _
  · subst q t
    have st : (y).SendsTo u.b.slip := h.later hi ▸ sendsTo today
    exact .lite h.fresh.seq st (Toll.base_thin _) (ch _) hs

variable [Widget] [Head]

theorem license [ArcTheory] [ElemTheory] [D.Geo.Pair] [Warrant] {P σ}
    (hs : σ ∈ Set.Icc 0 t.η)
    (hc : ClearYear u.b q P t σ)
    (ho : Outer P t (folio u.b q) (all u.b q) u.b.hall.ann (zone u.b.vintage) σ) :
    License u.b q P t σ := by
  obtain ⟨l,hc⟩ := hc
  exact ⟨hc.valid,hs,h.lining.healthy, ⟨l,inner_file le_rfl h.lining (h.margin hs) hc⟩, ho⟩

end

/-! ## Periods -/

theorem mz (hl : Scenario.lane = .main) : u.b.hall.mz = 1 := by
  rw [h.hall]
  exact ite_eq_left hl

theorem axial (hl : Scenario.lane = .main) {z : K}
    (hz : IntK (u.b.hall.mz * z / (2 * K.pi))) (t : K) :
    Iso.az t z = Iso.az t 0 := by
  rw [h.mz hl, one_mul] at hz
  let n := z / (2 * K.pi)
  have zn : z = n * (2 * K.pi) :=
    (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_pos.ne')).symm
  change IntK n at hz
  apply Iso.ext
  · rw [zn,Iso.m_az,Iso.m_az,Iso.azMat,Iso.azMat,K.sin_int_mul_two_pi hz,
        K.cos_int_mul_two_pi hz,K.sin_zero,K.cos_zero]
  · rfl

open Tracks

variable [Grain] [Peaks] [Loom] [Facia] [Rider] [Cordial] [Lock]

theorem frame (hl : Scenario.lane = .main) : Wallet.FrameSafe u.b :=
  Lock.frame (Cordial.ok hl) (h.relay hl)

theorem relay_period (hl : Scenario.lane = .main) (j) :
    azPeriod (y).time u.b.hall.mz (Tracks.relay u.b j) := by
  intro v v' t z ht hz x
  rw [h.axial hl hz, Iso.pos_az_shift]
  exact ((h.frame hl).echo (h.tick ht) x).through j

variable [Forecast.Ready] [Widget] [Press] [Head] [T.Disk.Engine]
variable [Ward] [Scallops] [D.Geo.Pair] [Warrant]

theorem evidence {σ}
    (hm : License u.b q (broad t) t σ)
    (ho : ∀ a ∈ outer (all u.b q), FacingAz (pitch u.b a) (u.b.slip.leaflet.ratio a)
      (y).time.slow u.b.hall.mz (y).time.inherited (u.b.stave q a) (u.b.band q a)) :
    Evidence (y).time u.b q t := by
  have hf : FoamFor u.b := h.fresh.swash.foam
  have per (j : ℤ) :=
    period u.b hf (fun hl _ => h.relay_period (h.lane ▸ hl) j)
  refine ⟨hm.valid, ?_, fun j => per j false, fun hj => bottom u.b hf hj false,
    fun j => per j true, fun hr hz => h.az hr (h.hall ▸ hz)⟩
  intro a ha
  rcases inner_or_outer ha with hi|hi
  · rw [stave_inner hi, band_inner hi]
    obtain ⟨l,_⟩ := hm.inside
    exact (l.stamp _ (inner_cell hi)).az
      (train today).inherited_pos.ne' (train today).inherited_int _
  · exact ho a hi

end Bid

omit [Aperture] [Vista] [T.Glide.Early] in
theorem time_int [Forecast.Ready] {v t : K}
    (hr : Round (y).time.inherited (y).time.slow v t) : IntK (t / (2 * K.pi)) := by
  have := (train today).inherited_int.mul hr.fast
  rwa [← mul_div_assoc,inv_mul_cancel_left₀ (train today).inherited_pos.ne'] at this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
