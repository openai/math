module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Basic.NNReal.Basic

/-!
# Strength of an arithmetic map

Paper 1, def. `amb:strong`. Place compatibility separate. We present finite tilts as lists of cuts with
nonnegative coefficients (and an overall constant shift).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped NNReal

variable {R S : Arith}

/-- Transform with finite tilt. Stated without metric/completeness hypotheses;
for `Coherent R` the supremum is attained, real-valued. -/
def Bundle.tiltSup (A : R.Bundle) (J : List (ℝ≥0 × A.Cut)) (x : ℝ) : EReal :=
  ⨆ U : A.Cut, A.d U + ((J.map (fun p => (p.1 : ℝ) * R.rank (p.2 ⊓ U).obj)).sum : ℝ) -
    (x * R.rank U.obj : ℝ)

/-- Strength: finite-tilt transforms unchanged. Note that although tilt cuts are
old, the target supremum ranges over **all** cuts in the target.

Compatibility with designated places is a separate condition; here places themselves
are not designated, so they and their canonical specializations (in the dense case)
can be carried forward automatically.
-/
def Map.Strong (m : Map R S) : Prop :=
  ∀ (A : R.Bundle) (J : List (ℝ≥0 × A.Cut)) (x : ℝ),
    (m.bundle A).tiltSup (J.map fun p => (p.1, m.g.sub p.2)) x = A.tiltSup J x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
