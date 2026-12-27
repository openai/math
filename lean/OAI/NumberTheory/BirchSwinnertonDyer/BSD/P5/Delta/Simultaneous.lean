module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Sequence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.ClosureImpl

/-!
# Simultaneous closure

See `Sequence` for results and `ClosureAccess` for
the face cochain interpretation.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory Limits P4 Invariant P3 Germ Joint

variable {B : Basin}

noncomputable def closure (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (T : Finset Nat.Primes) (ht : Guarded T) (e : S ⊆ T)
    (i : Precision.Index) (D : Disk) : ClosureStep d S hs T ht e i D := by
  exact Closing.recipe d S hs T ht e i D

theorem analytic_vanish (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (i : Precision.Index) (D : Disk) (U : Entries S) (n : ℤ) (hn : n ≤ 1) :
    IsZero (diskObj i D ((analyticY d S hs).obj U) n) := by
  exact Closing.analytic_vanish d S hs i D U n hn

theorem ClosureStep.close_iso {d : Datum B} {S hs T ht e i D} (s : ClosureStep d S hs T ht e i D)
    (U) (n) (hne : n ≠ 2) : IsIso (s.close U n) :=
  (s.close_iso_iff U n).mpr (fun q => local_vanish d S hs q.p q.notMem i D U n hne)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
