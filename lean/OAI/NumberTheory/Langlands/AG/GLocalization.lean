module

public import OAI.NumberTheory.Langlands.AG.Fr
public import OAI.NumberTheory.Langlands.AG.Length

/-!
# Localization for G by support dimension: API

This part of the foundations (proving the statements in this API) leads to a canonical Frobenius splitting
of G and the presentation as cycles modulo rational equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [Field k]

namespace G

/-- Boundary terms on the closure of x. -/
structure IsBoundaryTerm {X : Space k} (x : X.Pt)
    (i : ℤ) (L : QC.Line (redPt x).space) (M : QC (redPt x).space) : Prop where
  cokernel : ∃ (a : QC.unit _ ⟶ L.sheaf) (b : L.sheaf ⟶ M), SEPair a b
  coh : M.CohOn (dimLE _ (i-1))
  push_coh : ((QC.push (redPt x).ι).obj M).CohOn (dimLE _ (i-1))

/-- Boundaries by pairs of nonvanishing (at generic point) sections
of the same line on the closure of a point of dimension i. -/
def boundaries (X : Space k) (i : ℤ) : Set (filt X (i-1)) :=
  {w | ∃ (x : X.Pt) (L : QC.Line (redPt x).space) (M N : QC (redPt x).space),
    iDim x = i ∧ IsBoundaryTerm x i L M ∧ IsBoundaryTerm x i L N ∧
    w = cl _ ((QC.push (redPt x).ι).obj M) - cl _ ((QC.push (redPt x).ι).obj N)}

end G

variable (k)

/-- Localization API. Closure goal also includes GLengthAPI.
Assumes k perfect positive characteristic in application. -/
class GLocalization : Prop extends GLengthExact k where
  cycle_fr (X : Space k) [QP X] (i : ℤ) (z : G.filt X i) :
    G.cycle X i (G.fr _ z) = G.weight k i • G.cycle X i z
  ker_boundary (X : Space k) [QP X] (i : ℤ) (w : G.filt X (i-1))
      (hw : G.incl _ (dimLE X i) w = 0) :
    w ∈ Submodule.span ℚ (G.boundaries X i)
  ker_eigen (X : Space k) [QP X] (i : ℤ) (w : G.filt X (i-1))
      (hw : G.incl _ (dimLE X i) w = 0) :
    G.fr _ w = G.weight k (i-1) • w

end OAI.NumberTheory.Langlands.AG
