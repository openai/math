module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Post
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight.Cast
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPencilAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.ThirdPacketBurstMoor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstRoster -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelTravel -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Post

-- internal

/-!
# Standard route geometry for a single packet

For the flight proofs leading to `PostKit`:
unfolding lemmas, bundle of hypotheses (`Crew`), and scale/time
conditions giving valid solver intervals `stage` etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform [Crew]

public section
noncomputable section

open Packet Fifth ER PS
open scoped Matrix.Norms.Elementwise

section
open scoped Price
variable [Epoch]

section
variable [Cur] (i : BID) (t : ℝ) (l : LF) (f : Script)

-- `Eq.refl _` rather than `rfl` throughout this section: not defeq to clients.

theorem post_eq :
    post i t l f = blink (birth i) l (journey i t l f) := /-impl-/
  Eq.refl _

theorem swell_eq :
    swell i t l f = sailWave (birth i) t l (journey i t l f) := /-impl-/
  Eq.refl _

theorem step_eq (u : ℝ) :
    step i t l f u = berth u (journey i t l f) := /-impl-/
  Eq.refl _

theorem home_eq :
    home i = berth (birth i).early (record (birth i) 0 (baseBeam i)) := /-impl-/
  Eq.refl _

end

class Crew : Prop extends Ladder, FlightFilm, Fact (Source.Good cfg rates), Pencil, Dock where
  roster : Roster
  rate : rates.κ = κ

variable [Crew] {i : ℋ BID} {t : ℋ ℝ} {l : ℋ LF} (hi : Born i)

/-- Echo of a birth. -/
theorem born_shift (hi : Born i) (j : ℋ ℤ) : Born (i.shift j) := hi

theorem lag : Ev (100 < slotLag) := /-impl-/ by
  have : Ladder := inferInstance
  have hd : 0 < DP := by price
  evt [K.large (Real.exp (101 / DP))] with h
  unfold slotLag
  exact lt_of_lt_of_le (by norm_num : (100 : ℝ) < 101)
    ((div_le_iff₀' hd).mp ((Real.le_log_iff_exp_le K.pos).mpr h))

theorem thick {s u : ℋ ℝ} (h : Ev (s + 1 ≤ u)) : Thick (Set.Icc s u) fastT := /-impl-/ by
  refine ⟨Ev.all Set.ordConnected_Icc, s, s + 1, ?_, ?_⟩
  · evt [h]
    price
  · have : Ladder := inferInstance
    simpa only [add_sub_cancel_left, mul_one] using fastT_mag.lo.mono (b := 0) (by price)

-- begin internal

local macro "route" : tactic =>
  `(tactic| (dsimp only [times, seg, Birth.flight, stage, window, Birth.slot] at *; price))

-- end internal

include hi

theorem start : Start i (birth i).early := /-impl-/ by
  evt [lag] with h; route

theorem sea_seg : Sea (birth i) (seg (birth i)) := /-impl-/ by
  refine ⟨(Crew.roster.proper hi).shape, thick ?_, ?_⟩
  · evt [lag] with h; route
  · intro u hu
    apply (Crew.roster.timed hi).flight
    evt [hu, lag] with hu h
    route

theorem stage_seg (ht : Start i t) : Ev (stage (birth i) t ⊆ seg (birth i)) := /-impl-/ by
  evt [ht, lag] with ht h; intro u hu; route

theorem window_stage (ht : Start i t) : Ev (window (birth i) ⊆ stage (birth i) t) := /-impl-/ by
  evt [ht, lag] with ht h; intro u hu; route

theorem reach (ht : Start i t) : Reach (birth i) (stage (birth i) t) t := /-impl-/ by
  refine ⟨(sea_seg hi).restrict (stage_seg hi ht) (thick ?_), ?_, ?_⟩
  · evt [ht, lag] with ht h; route
  · evt [ht, lag] with ht h; route
  · evt [ht, lag] with ht h; intro u hu; route

theorem sail (ht : Start i t) : Sail (birth i) t := /-impl-/
  (reach hi ht).sail (reach hi ht).mem

omit hi

theorem bearing_seg (hl : Quiet i l) : Bearing (seg (birth i)) l := /-impl-/ by
  intro t ht x hx
  rw [← neg_mul]
  exact hl t ht x hx

theorem bearing_stage (hi : Born i) (ht : Start i t) (hl : Quiet i l) :
    Bearing (stage (birth i) t) l := /-impl-/
  (bearing_seg hl).restrict (stage_seg hi ht)

theorem quiet_zero (i : ℋ BID) : Quiet i 0 := /-impl-/ by
  intro t ht x hx
  exact Gauge.Sym.zero

end

theorem crew : Usually Crew := /-impl-/ by
  apply (ladder.and (flightFilm.and (rates_good.and
    (pencil.and (dock.and (roster.and rates_κ)))))).mono
  rintro _ ⟨hl, hf, hg, hp, hd, hro, hr⟩
  have : Fact (Source.Good cfg rates) := ⟨hg⟩
  exact ⟨hro, hr⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Flight
