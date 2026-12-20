module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.GapData
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.MerSplit

/-!
Internal grouping of geometric inputs (coherent sheaf finiteness,
dimension ≤1, split consequence of bounded regularity).
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d)

structure Adequate : Prop where
  fd_sec {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {E : (P.D n).TB ι} (h : E.Neutral) :
    FiniteDimensional k (E.sec (P.baseD n))
  dim_sec {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {E : (P.D n).TB ι} (h : E.Neutral) :
    Module.finrank k (E.sec (P.baseD n)) = E.sheaf.h (P.baseD n) 0
  fd_h {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {E : (P.D n).TB ι} (h : E.Neutral) :
    letI := E.sheaf.scalar (P.baseD n).spSections
    FiniteDimensional k (E.sheaf.H 1)
  euler {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {E : (P.D n).TB ι} (h : E.Neutral) :
    E.sheaf.euler (P.baseD n) = (E.sheaf.h (P.baseD n) 0 : ℤ) - E.sheaf.h (P.baseD n) 1
  split (n T : ℕ) (c : ℤ) :
    ∃ C, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {E : (P.D n).TB ι},
      P.Bounded c E → P.HasSplit C E ∧ P.HasSplit C (P.more T E)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
