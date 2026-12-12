module

public import OAI.NumberTheory.EffectiveVojta.Algorithm.CutSpecification
import OAI.NumberTheory.EffectiveVojta.Problem.LocalHeightBound
import OAI.NumberTheory.EffectiveVojta.Problem.PatchEncoding
import OAI.NumberTheory.EffectiveVojta.NumberFieldHeights
import OAI.NumberTheory.EffectiveVojta.Contact.CountingFunction

/-! # Soundness at standard points -/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

/-- An answer to the search query (accepted by the test) solves
every problem encoded this way. -/
theorem solved {P : Problem} {α : P.K} {u : Input} (hu : P.Encoded α u)
    (m : Mode) (a : Answer) (ha : task.Accepts (issue u m) a) :
    P.Solved α a.1 (budget m a.2) := by
  have := P.proper
  obtain ⟨q, r, ha, hv, hw⟩ := ha
  obtain ⟨p, hp, hq, hk, hl, hc⟩ := hu.get ha
  refine P.solved_of_num α _ _ p hp ((CutSolver.valid_iff hu.1 hq _).mp hv) ?_
  intro F _ _ _ hb y hy hin he hd
  let w : World := {
    F := F, β := algebraMap P.K F α, xs := p.coord (P.f.pt y), slack := a.2 }
  by_contra bad
  apply hw w ⟨hu.1.eval_map _, (hq.2 _).mpr ⟨_, hy, hin, rfl⟩, he⟩ le_rfl
  rw [← hu.2.2.1] at bad
  refine ⟨?_, _, _, _, hk.reading y hy hin, hl.reading y hy hin, hc.reading _ hy hin hd, bad⟩
  rw [← hu.2.1] at hb
  exact (Module.finrank_mul_finrank ℚ P.K F).symm.le.trans (Nat.mul_le_mul hu.1.finrank_le hb)

set_option synthInstance.maxSize 1000

/-- A sound partial recursive search terminating on promised queries gives both solvers. -/
theorem verified_of_sound (s : Step) (hs : Partrec (run s))
    (h : ∀ q, Promise q → ∃ a ∈ run s q, ∀ w, ¬Reject w q a) :
    SolverSpecification (solve s) (prescribe s) := by
  apply algorithms_correct hs
  intro P α u hu m hm
  obtain ⟨a, ha, h'⟩ := h _ ⟨P, α, u, m, hu, hm, rfl⟩
  exact ⟨a, ha, solved hu m a (task.accepts _ _ h')⟩

end OAI.NumberTheory.EffectiveVojta.Algorithm
