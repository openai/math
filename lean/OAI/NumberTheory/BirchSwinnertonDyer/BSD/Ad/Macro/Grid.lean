module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.TangentProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Cell.Cell

/-!
# Grid and propagation

Two central results:

* Low-energy edges transfer anchor distances along any common
  finite-band restriction.
* A resolved path thickens to a resolved Hodge grid.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro

variable {ι : Type} {e : Macro ι} {I : Span}

/-- Use any peek on a common band (the same on the two real wires).
No fit-in-full hypothesis; may use inner-index dependence.
-/
theorem Roll.Edge.tangency {x y : e.Roll I (Fin 2)} (h : x.Edge y)
    (A : Strip (ι × ℕ) (Fin 2)) (same : ∀ i m n, A i m = A i n)
    (t : ℝ)
    (small :
      ((x.peek A).d2 (e.full.anchor _ t)).Small ∨
      ((y.peek A).d2 (e.full.anchor _ t)).Small) :
    (x.peek A).d2 (e.full.anchor _ t) = (y.peek A).d2 (e.full.anchor _ t) := by
  exact TangentProof.tangency h A same t small

/-- Propagate a resolved path into a whole grid. -/
theorem PathShape.grid {N : ℤ} {C : ℝ} {P : ℤ → e.Roll I (Fin 2)}
    (h : PathShape N C P) :
    ∃ W, Grid N (C + 100 * N + 100) W ∧ W 0 1 = P 0 ∧ W 1 0 = P 1 := by
  exact Cell.path_grid h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
