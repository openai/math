module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem.Sufficient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RaysProblem.Necessary
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.LMS.JClosure

/-!
## Relative realization (P1)
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith

/-- Equivalence of (i) feasibility, (ii) budget, and (iii) feasibility even in full
trimmed arithmetic. `CompletionTheory`, `HaveCanSpec`, `BsClosed` are global results. -/
public theorem q_realize [LMS.CompletionTheory.{0}] [HaveCanSpec]
    {R : Arith} [Full R] [Trimmed R] [BsClosed R] (hr : R.Abounds)
    {G : SG.{0, 0}} {L : LabelCat R.Bs G} [L.Law]
    {I : Type} [Fintype I] [Nonempty I]
    {v : I → R.Place} (P : RaysProblem L v) :
    (P.Feasible ↔ P.Budget) ∧ (P.Budget ↔ P.FullFeasible) := by
  have := LMS.jTheory.{0}
  have := qAPI
  have := HaveTiltTrick.proved
  exact ⟨⟨fun h => h.budget, fun h => (h.full hr).feasible hr⟩,
    fun h => h.full hr, fun h => (h.feasible hr).budget⟩
