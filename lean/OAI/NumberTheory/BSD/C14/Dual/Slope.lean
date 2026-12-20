module

public import OAI.NumberTheory.BSD.C14.Dual.Basic
public import OAI.NumberTheory.BSD.C03.Slope.Defs
import OAI.NumberTheory.BSD.C03.Slope.HN

/-!
# Dual fee and put
-/

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC} (B : A.Bundle) {s : ℝ}

theorem slopesGE_iff_fee :
    B.SlopesGE s ↔ ∀ X, B.DGood X → s * len X ≤ B.fee X :=
  B.slope_lower_iff

theorem exists_fee_put (s : ℝ) :
    ∃ X, B.DGood X ∧ s * len X - B.fee X = B.put s := by
  refine ⟨toDual (B.strict s), B.good_strict _, ?_⟩
  rw [fee_toDual, price_strict, put_eq]
  change s * (B.rank - len (B.strict s)) - _ = _
  ring

variable {B} {X : B.DCut}

theorem DGood.le_put (hx : B.DGood X) (s : ℝ) :
    s * len X - B.fee X ≤ B.put s :=
  B.le_put hx.good s

theorem SlopesGE.le_fee (h : B.SlopesGE s) (hx : B.DGood X) :
    s * len X ≤ B.fee X :=
  B.slopesGE_iff_fee.mp h X hx

end OAI.NumberTheory.BSD.AC.Bundle
