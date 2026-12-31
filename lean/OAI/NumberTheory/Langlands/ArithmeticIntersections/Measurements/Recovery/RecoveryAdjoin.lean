module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery.RecoveryText
public import OAI.CategoryTheory.Langlands.RibbonGr.GrRibbon
import OAI.CategoryTheory.Langlands.RibbonGr.GradeTrim
import OAI.CategoryTheory.Langlands.RibbonGr.GradeFull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RecoveryClosure

/-! Recovery for actual adjoined ribbons (graded extension). -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery

open Arith CategoryTheory.Langlands.RibbonGr

public theorem recovery_graded (R : Arith) [Full R] [Trimmed R]
    (v : ℕ → R.Place) (h : Pairwise fun i j => (v i).Coprime (v j))
    (sep : Separating R.N) :
    Full (extn R) ∧ Trimmed (extn R) ∧ (emb R).Strong ∧ (ribbons R).Valid ∧
    Both (ribbons R) := by
  have := full R
  exact ⟨this, inferInstance, emb_strong _, valid _,
    recovery_of_charges R v h sep _ _ (emb_strong _) _ (valid _)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Recovery
