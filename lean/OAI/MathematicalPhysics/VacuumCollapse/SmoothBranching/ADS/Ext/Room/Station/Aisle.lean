module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Rails

/-!
# Station interface helpers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open Stage Silo

/-- Extra guarantees on the dawn output, for direct use in the
elliptic regime. -/
class DawnHouse [Request] [Design] [Forecast] [Block] [Backdrop] [Vista]
    [DawnStock] [Ell.KRespond] : Prop where
  light : Ell.Light (opening.width opening.N)
    dawnGroundK.h dawnGroundK.a 0 dawnS dawnGroundK.H
  support : Function.support dawnS ⊆ shell 0.34
  close : Price (opening.start - opening.gain) (dawnS - dawnGroundK.S)
  agree : Set.EqOn dawnMist (dawnGroundK.kcr 0 dawnS) (shell 0.36)

section

variable [Request] [Design] [Forecast] [Zoom]
variable {d : Dial} {A : Arena} {seed S g : Cloth K} {G : Ground K} {Λ : K}
variable {load : Cloth K → Cloth K} {R : Reservation}

namespace Session
variable (sess : Session d A seed G Λ load R S g)
include sess

theorem earn {i : ℕ} (hi : i ≤ d.N) {x : KV 4}
    (hx : x ∈ shell 0.36) (deep : x ∈ A.deep i)
    {p : ℝ} (hgoal : p ≤ d.goal) (hask : p ≤ d.ask i - 2*d.gain)
    (hr : x ∈ R.ribbon d.N → p ≤ R.fee + 8*d.gain) :
    Price p (ein Λ g x + load g x + R.nominal x) := by
  have h := ((sess.ein_sub x hx).mono hgoal).add (sess.ledger i hi x deep p hask hr)
  rwa [← add_assoc, ← add_assoc, sub_add_cancel] at h

theorem earn_goal (hd : d.Armed) {x : KV 4}
    (hx : x ∈ shell 0.36) (deep : x ∈ A.deep d.N)
    (hr : x ∈ R.ribbon d.N → d.goal ≤ R.fee + 8*d.gain) :
    Price d.goal (ein Λ g x + load g x + R.nominal x) :=
  sess.earn le_rfl hx deep le_rfl (by linarith only [hd.ask_N, d.gain_pos]) hr

theorem renew (hd : d.Armed) (hR : R = .blank d.goal) {x : KV 4}
    (hx : x ∈ shell 0.36) (deep : x ∈ A.deep d.N) :
    Price d.goal (ein Λ g x + load g x) := by
  subst R
  simpa [Reservation.blank] using sess.earn_goal hd hx deep (fun h => h.elim)

theorem warm (hd : d.Armed) :
    Warm (2*d.first) (A.probe d.N) g :=
  sess.toWarm.mono (hd.width_lt_twice (Nat.le_succ _)).le .rfl

end Session

/-- Rung purchases, using the whole set of steps in the given stage. -/
theorem Session.rung {y : Year} (sess : Session (.dawn y) A seed G Λ load R S g)
    {j : Year.Rank} (hj : j < 9) {x : KV 4} (hx : x ∈ shell 0.36)
    (deep : ∀ i < (Dial.dawn y).N, (Dial.dawn y).stage i = j → x ∈ A.deep i)
    {p : ℝ} (hp : p ≤ stop y j)
    (hr : x ∈ R.ribbon (Dial.dawn y).N → p ≤ R.fee + 8*(Dial.dawn y).gain) :
    Price p (ein Λ g x + load g x + R.nominal x) := by
  obtain ⟨i, hi, hs, _, he⟩ := Dial.dawn_rung y hj
  exact sess.earn hi.le hx (deep i hi hs) (hp.trans (stop_summit y j).le)
    (by linarith only [hp, he, (Dial.dawn y).gain_pos]) hr

end

open Ell Stage.Scenario DawnProgram

theorem Premiere.watches [Request] [Design] [Forecast] [Block] [Backdrop] [Vista]
    [Script] [Cast] [DawnStock] [Bell] [AlmanacTables] [KRespond] [Respond]
    [Aperture] [DawnProgram] [DawnLicense] [DawnShow]
    [Desk] [Desk.Compact] [Scenario] [Hand]
    (p : Premiere) {r : Probes} (hr : r ⊆ prog.arena.probe opening.N) :
    Watches r ground film.twin := by
  rw [p.ground_eq, p.film_eq]
  have hr' : r ⊆ prog.arena.probe 0 :=
    hr.trans (DawnLicense.toBooking.terrain.probe (Nat.zero_le _) (Nat.le_succ _))
  exact
    { source := fun a ha => DawnShow.session.source.watches a (hr ha)
      gauge := fun a ha => DawnLicense.toBooking.watches.gauge a (hr' ha)
      venue := fun a ha => DawnLicense.toBooking.watches.venue a (hr' ha) }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
