module

public import OAI.NumberTheory.Langlands.ED.Mix.Cylinder
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Contracts for mixed cuts

An upper degree budget penalizing any rank deficit under a cap, also for
all subcuts of the output.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Mix.Patch

open ArithmeticIntersections
open Filter Topology

section
variable {R : Arith} (X : Patch R)

/-- Finite-rate degree budget with saturation. -/
structure Budget (n u d : ℝ) : Prop where
  rank : X.rank ≤ u
  rat : X.V.Rational X.u
  sub (V : X.V.Cut) : V ≤ X.u → X.V.d V ≤ ↑(d + n * (u - R.rank V.obj))

/-- Infinite-rate budget with exact rank. -/
structure Full (u d : ℝ) : Prop where
  rank : X.rank = u
  top : X.d ≤ d

end

/-- Robust convergence of outputs: rank and degree converge, and for each
precision the subcut budget at actual rank holds at some finite rate. -/
structure Sound {I : Type} (U : UFrame I) {R : I → Arith}
    (X : ∀ i, Patch (R i)) (u d : ℝ) : Prop where
  rank : Tendsto (fun i => (X i).rank) U.f (𝓝 u)
  degree : Tendsto (fun i => (X i).d) U.f (𝓝 (d : EReal))
  budget (ε : ℝ) : 0 < ε → ∃ n, ∀ᶠ i in U.f, (X i).Budget n (X i).rank (d + ε)

end OAI.NumberTheory.Langlands.ED.Mix.Patch
