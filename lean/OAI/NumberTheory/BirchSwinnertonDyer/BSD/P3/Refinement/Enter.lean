module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.SeedsEq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.InkEq

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
open P2 Track Log

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
  (M : Refinement R z c p)
  {d : Plain (Axis z)} {l : Lamp c p (Axis z)}

/-- The shining matrices made with the reserved axis are supported in
the enlarged plus palette. -/
theorem hosts (h : Ready R.ref d l) (n : ℕ) :
    (shine R n h).coeHom.over (M.palettePlus n (needs R.ref d l)) := by
  intro i j
  apply M.ink_mem
  rw [ink_eq]
  have hs := harvest_has R h i j
  rw [← M.seeds_eq] at hs
  have e := M.dye.ink_of_has n (M.dye_has hs)
  rw [seeds_red] at e
  exact e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
