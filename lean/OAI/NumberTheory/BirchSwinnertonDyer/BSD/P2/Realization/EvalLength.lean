module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.LengthImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Rank estimate at finite coefficients

The upper bound is sharp on objects, and asymptotically sharp on
morphisms as cyclic modulus grows.
-/

namespace BSD.P2.Realization

open SharedCat P3 Log

variable (R : Realization) {X Y : Raw R.A}

theorem elen_eval_obj (M : ModuleCat ℤ) [Finite M] (X : Raw R.A) :
    elen ((R.eval.obj M).obj X) =
      ENNReal.ofReal (R.rankA.raw (𝟙 X) * Real.log (Nat.card M)) := by
  exact R.elen_eval_obj_impl M X

theorem erk_eval_le (M : ModuleCat ℤ) [Finite M] (f : X ⟶ Y) :
    erk ((R.eval.obj M).map f) ≤
      ENNReal.ofReal (R.rankA.raw f * Real.log (Nat.card M)) := by
  exact R.erk_eval_le_impl M f

theorem erk_eval_lower (f : X ⟶ Y) :
    ∃ C : ℝ, ∀ m : ℕ, 1 < m →
      ENNReal.ofReal (R.rankA.raw f * Real.log m - C) ≤
        erk ((R.eval.obj (CoeffMod.cyc m)).map f) := by
  exact R.erk_eval_lower_impl f

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
