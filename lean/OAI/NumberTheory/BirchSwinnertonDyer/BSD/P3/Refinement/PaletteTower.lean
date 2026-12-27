module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.InkEq

/-! Saturation of plus support of towers. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes} (M : Refinement R z c p)

theorem saturated (s : Set (Axis z)) :
    (R.tower c).Saturated (fun n => M.palettePlus n s) :=
  M.dye.saturated M.dye_full _ M.plus_le (fun h => M.ink_mem (by rw [M.ink_eq]; exact h)) s

theorem seeds_mem {s : Set (Axis z)} {x} (h : M.seeds.Has s x) (n) :
    R.redF c n x ∈ M.palettePlus n s := by
  apply M.ink_mem
  rw [M.ink_eq]
  exact M.dye.ink_of_has n (M.dye_has h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
