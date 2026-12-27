module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Rekindle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Refined
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Adjust
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Measured
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Kappa
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue

/-!
# Phase action theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open P2 SharedCat _root_.CategoryTheory CategoryTheory Common.Hodge
variable {R : Realization} [R.World] {z : ℝ}
variable {p : Nat.Primes} (M : Refinement R z p p) (n : ℕ)
variable {I : Type} [Finite I] [LinearOrder I]
variable (B : AxBlock (Axis z) I)

/-- Existence of measured phase actions. -/
theorem exists_phaseActions :
    ∃ A : PhaseActions p n ((M.fplus n).mat B),
      A.toPhaseEvents.Measured (R.apply (p.val ^ n) (M.palettePlus n B.s)) ∧
      A.Fits (M.windowActs n B) ∧
      A.Rephased (M.windowActs n B) ∧
      ∀ (i : I) (x : Wk0 p),
        A.scalar i (algebraMap _ _ x) =
          CatCenter.tower _ _ (M.kappa n B (algebraMap _ _ x)) := by
  exact ⟨M.radiant n B, M.flame_measured n B, M.radiant_fits n B,
     M.radiant_rephased n B, M.radiant_wk0 n B⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
