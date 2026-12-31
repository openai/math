module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.FolioRoute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Migration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Views
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterTally

/-!
# Geometry budget for the deep annular extension

We specialize the palette of a WKB effective equation relative
to `Wax.Era`, for accurate work deep into the annular corridor.
Only a trim of the year's pens is used (retaining also the guest);
others can't necessarily work with the needed regularity there.

We have extra obligations on **exiting** a station. In particular,
further work has to inherit fields at tight widths that aren't simply
reservoir qualifications for a fresh solve: even program material
has to be imported into the new ledger. `Carrier` describes how to
bring in geometric stock *on top of* that inheritance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc Silo Crown Counter

variable [Request] [Design] [Forecast] [Zoom] (e : Era)

def orbitToll := { Toll.base e.y.year with charge := e.y.x * c 70 }

theorem orbitToll_valid : e.orbitToll.Valid e.y.year e.y.year.uThin := by
  have h := Toll.base_thin e.y.year
  have lo : e.y.year.uCap ≤ e.orbitToll.charge := by
    change _ ≤ e.y.x * c 70
    xpay e.y.pos []
  exact {
    h with
    cap := lo
    charge_min := lo
    charge_max := by change e.y.x * c 70 ≤ _; xpay e.y.pos []
  }

variable [Block] [Relay.Press] [T.Disk.Engine]

abbrev orbit : Orbit where
  y := e.b
  z := e.dummy
  short _ := !e.pb
  slow := e.retained
  fast := ∅
  t := e.orbitToll
  Λ := e.lam
  R := if e.pb then e.y.x * c 91 else e.y.x * c 76
  S := if e.pb then e.y.x * c 92 else e.y.x * c 77
  zone := e.J

abbrev pocketCore := {x | |e.level x| ≤ 60 * e.a}

theorem orbit_charge : e.orbit.t.charge = Scope.width e.y := rfl

variable {e} in
theorem Calibrated.orbit_costs (h : e.Calibrated) : e.orbit.Costs where
  mile := by
    have s := h.zcut.page
    rw [h.step.page] at s
    exact ⟨s, h.step.x⟩
  toll := e.orbitToll_valid
  fee := by rw [orbit_charge]; xpay e.y.pos []
  inWidth := by rw [orbit_charge]; dsimp only [orbit]; split <;> xpay e.y.pos []
  width := by dsimp only [orbit]; split <;> xpay e.y.pos []
  outWidth := by dsimp only [orbit]; split <;> xpay e.y.pos []
  lambda := h.lam

variable [E.Size]

theorem orbit_now {s} (hs : e.orbit.plan.occupied s) : s = .now := by
  cases s
  · exact False.elim (Finset.not_nonempty_empty hs)
  · rfl

theorem orbit_stand (i : e.orbit.plan.Leaf) : i.stand = .now :=
  e.orbit_now i.occupied

theorem orbit_mem (i : e.orbit.plan.Leaf) : i.cell ∈ e.retained := by
  have hi := i.mem
  rw [orbit_stand] at hi
  exact hi

variable [Geo.Widget] [Relay.Head] [G.Office]

abbrev orbitFirm (P : Ledger) : Prop :=
  e.orbit.terrain.Firm e.orbit.m e.orbit.t (e.orbit.air P)

variable {e} in
theorem Calibrated.weather (h : e.Calibrated)
    {P} (climate : e.orbit.Climate P) (firm : e.orbitFirm P)
    (credible : e.orbit.issue.Credible) :
    e.orbit.Weather P where
  toClimate := climate
  toCosts := h.orbit_costs
  solid := firm
  zone := h.room_J
  credible := credible
  portrait i _ hi := by rw [orbit_stand] at hi; contradiction

structure Carrier (P : Ledger) : Prop where
  /-- Ambient stock accepted up to a mask which retains the core. -/
  fresh : ∃ A, ∃ χ : K4 → K,
    e.orbit.terrain.Firm e.orbit.m e.orbit.t A ∧
    (∀ f, A f → e.orbit.air P (fun b z => (χ z.2 : KC) * f b z)) ∧
    ∀ x, |e.level x| ≤ 100 * e.a → χ x = 1
  /-- Core enough for the additional features (lip and guest). -/
  small (i) : Geo.isLip i.cell →
    Migration.Fresh e.pocketCore (e.orbit.terrain.soil i)
  guest (j) : Migration.Small e.pocketCore (fun b v => (e.orbit.terrain.guest j b v).chart)

/-- Combine inheritance with the localized stock. -/
theorem Carrier.orbitFirm [Stave.Theory] {e : Era} {P} (h : e.Carrier P) (c : e.Calibrated)
    (climate : e.orbit.Climate P)
    (old : Migration.History e.orbit.terrain e.orbit.m e.orbit.t (e.orbit.air P)
      (fun i => Geo.isLip i.cell)) :
    e.orbitFirm P := by
  obtain ⟨A, χ, f, cut, core⟩ := h.fresh
  refine Migration.Bridge.firm (χ := χ)
    ⟨?_, cut _, ⟨(climate.bank.stable (Nat.zero_le _)).zero, .const _⟩,
      ⟨climate.bank.sound.one, .const _⟩⟩ f h.small h.guest old
  intro x y hx hy
  apply core
  have hy' : y ∈ disc e.rwth x := by
    change High _ (_ - _)
    rw [← neg_sub]
    exact hy.neg.high (by rw [orbit_charge]; xpay e.y.pos [])
  have m := (c.move hy').abs_lt c.W_exact.low
  rw [abs_of_pos c.W_pos] at m
  calc
    |e.level y| ≤ |e.level y - e.level x| + |e.level x| := by
      simpa using abs_add_le (e.level y - e.level x) (e.level x)
    _ ≤ e.W + 60 * e.a := add_le_add m.le hx
    _ ≤ 100 * e.a := by linarith only [c.W_pos, c.W_a]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
