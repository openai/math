module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalOrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PaletteClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankMod

/-!
# Refined palette measurement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement


open _root_.CategoryTheory CategoryTheory
open SharedCat P2 Log
open scoped ERankMetric

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p) (n : ℕ) (s : Set (Axis z))

theorem isClosed_palettePlus :
    IsClosed (M.palettePlus n s : Set (End (R.Wmod (c.val ^ n)))) := by
  rw [M.palettePlus_eq, Subring.coe_iInf]
  refine isClosed_iInter fun i => ?_
  rw [Subring.coe_iInf]
  refine isClosed_iInter fun h => ?_
  exact ((R.paletteMod_closed _ _).inter (Set.isClosed_centralizer _)).preimage
    (R.continuous_red _)

instance : (R.read _ (M.palettePlus n s)).ReflectsIsomorphisms :=
  R.read_reflects (M.palettePlus_closed n s)

/-- Refined palette measurement is faithful on represented objects
with closed range in rank distance. -/
theorem probe_palettePlus : PMatProbe (R.apply _ (M.palettePlus n s)) :=
  R.probe_apply (M.isClosed_palettePlus n s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
