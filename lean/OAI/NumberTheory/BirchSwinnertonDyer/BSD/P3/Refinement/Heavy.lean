module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.FrameEq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.KappaKnot
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Family

/-! Accessor: mode agenda. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Refinement
open Timepiece.Escapement P2 SharedCat

variable {R : Realization} [R.World] {z : ℝ} {p : Nat.Primes} (M : Refinement R z p p)

theorem face_tape (s : SeatMode p) :
    (fun n => (M.face n s).program) = (Track.clothAt M s).level := by
  rfl

theorem clock_apply (n : ℕ) (E : Set ℝ) :
    (M.clock n E).hom = M.knotAll n (Events.taut _ _ E) := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
