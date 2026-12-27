module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Pool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track.Pigment

/-!
Seeds for ink on the reserve axis (refinement implementation). This is
an explicit system built from kernel projector entries and the absolute
Witt and time operations.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

variable {R : P2.Realization} {z : ℝ} {c p : Nat.Primes}

noncomputable def seeds [R.World] (_M : Refinement R z c p) : Pool R z c := by
  exact Track.harvest R z c p

variable [R.World] (M : Refinement R z c p)

/-- Maximal extra generators for ink. -/
noncomputable def dye : Pool R z c :=
  M.seeds.enlarge.choose

theorem dye_full : M.dye.Full := M.seeds.enlarge.choose_spec.2

theorem dye_has {s : Set (Axis z)} {x} (h : M.seeds.Has s x) : M.dye.Has s x :=
  M.seeds.enlarge.choose_spec.1 h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
