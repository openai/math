module

public import OAI.NumberTheory.Langlands.AG.Reliquary
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.GroundClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.AG.Reliquary.PortAssembly
import OAI.NumberTheory.Langlands.AG.Concrete.PearlClosure

/-! Comparison to ordinary branch model, including operations and certificates. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

theorem branchCapsule (p : ℕ) (k : Type) [Field k] [IsAlgClosed k]
    [Fact p.Prime] [CharP k p] [PerfectRing k p] : Reliquary.Capsule k p := by
  have := chowField k p
  have c := branchCharacter k
  refine Reliquary.capsule (grounded p k) ?_ ?_
  · intro X qp d hs hd A qp'
    exact (c.ordinary hs hd A.classified).1
  · intro X perf d sm A
    exact c.perfected sm A.classified

end OAI.NumberTheory.Langlands.AG.Concrete
