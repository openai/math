module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PortLane
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lanes

/-!
# Fair weather report (API)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

variable {I : Type} {u : I → ℝ}

theorem Context.fair_buoy (C : Context) (Y : Primary)
    {a : I → C.Coast} (h : Slice.Test.Control u 0 a) :
    Shore.Fair u (fun i => C.buoyPilot Y (a i)) := by
  exact (h.buoy_seaworthy (.const ..) (fixed:=True) (fun _ => h) Y).fair trivial

namespace Basin

theorem fair_lane (B : Basin) (Y : Primary) :
    Shore.Fair (fun n : ℤ => (n : ℝ)) (B.lanePilot Y) := by
  exact (B.seaworthy_hub D₀ Y).fair trivial

theorem fair_pier (B : Basin) (Y : Primary) (k : ℕ) :
    Shore.Fair (fun n : ℤ => (n : ℝ)) (B.pierPilot Y k) := by
  exact (B.seaworthy_harbor D₀ Y k).fair trivial

end Basin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
