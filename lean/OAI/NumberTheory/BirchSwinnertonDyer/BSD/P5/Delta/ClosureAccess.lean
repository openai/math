module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.ClosureImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Simultaneous
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Simultaneous

/-!
# Closure on formal faces

Recipe realized by the actual formal face complexes at short
geometry, using the recurrence projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex P4 Invariant P3 Germ Joint

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (T : Finset Nat.Primes) (ht : Guarded T) (e : S ⊆ T)
    (i : Precision.Index) (D : Disk)

theorem closure_eq : closure d S hs T ht e i D = Closing.recipe d S hs T ht e i D := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
