module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Drama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Mode
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FiniteLength
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.FrameEq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.KappaKnot

/-! The mode family of dramas (relative through absolute) and
the seat time-events on the coefficient object. -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Refinement
open Timepiece.Escapement P2 SharedCat

variable {R : Realization} {z : ℝ} {p : Nat.Primes}
variable (M : Refinement R z p p)

/-- The refined drama at a setting of the seat clock. -/
noncomputable def face [R.World] (M : Refinement R z p p) (n : ℕ) (s : SeatMode p) :
    Drama R z p p n := by
  exact ⟨_, (Track.clothAt M s).level_good n, (Track.clothAt M s).level_bonus n⟩

theorem face_absolute [R.World] (n : ℕ) : M.face n .absolute = M.drama n := by
  exact Drama.ext (congrFun M.fromCloth.symm n)

theorem face_bc [R.World] {m n : ℕ} (s : SeatMode p) (h : m ≤ n) :
    (M.face n s).program.baseChange (M.plusRedHom h) (M.plusRedHom_supported h) =
      (M.face m s).program := by
  exact (Track.clothAt M s).level_bc h _

/-- Seat time-events (input to every mode).
Shown later: countably additive; supported on [0,period).
They act on W itself since actual time was adjoined centrally.
-/
noncomputable def clock [R.World] (M : Refinement R z p p) (n : ℕ) :
    Events ℝ (End (W R p n)) := by
  exact (Events.taut _ _).map ((LengthInf.liftEnd (W R p n)).toRingHom.comp (M.knotAll n))

theorem clock_red [R.World] {m n : ℕ} (h : m ≤ n) (E : Set ℝ) :
    R.red (pow_dvd_pow p.val h) (M.clock n E).hom = (M.clock m E).hom := by
  exact M.knotAll_red h _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
