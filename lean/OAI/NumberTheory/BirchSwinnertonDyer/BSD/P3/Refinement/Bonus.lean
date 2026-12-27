module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.BonusRules
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.FrameEq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AnyBonus


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
open P2

variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p) (n : ℕ)
variable {I ι : Type} [Finite I]

theorem projectiveBonus (B : AxBlock (Axis z) I) :
    IsProjectiveFrame 0 0 (phaseBonus p).Rule ((M.fplus n).wide B) := by
  rw [M.fromCloth]; exact (Track.cloth M).level_bonus n B

theorem fprojectiveBonus (b : Log.Budget ι) (B : ι → AxBlock (Axis z) I) :
    IsProjectiveFrame 0 0 ((phaseBonus p).family b.u).Rule ((M.fplus n).fwide b B) := by
  exact (M.fplus n).family_any b B (phaseBonus p) (fun _ => M.projectiveBonus n _)

variable [LinearOrder I]

theorem frameBonus (B : AxBlock (Axis z) I) :
    IsFrame 0 0 (phaseBonus p).Rule (RΓ ((M.fplus n).mat B)) :=
  (M.projectiveBonus n B).frame_matrix (atlas _)

theorem fframeBonus (b : Log.Budget ι) (B : ι → AxBlock (Axis z) I) :
    IsFrame 0 0 ((phaseBonus p).family b.u).Rule (RΓ ((M.fplus n).fmat b B)) :=
  (M.fprojectiveBonus n b B).frame_matrix (atlas _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
