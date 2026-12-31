module

public import OAI.NumberTheory.Langlands.ED.Standard.LanternClosure
public import OAI.NumberTheory.Langlands.ED.Dome.First
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ED.Dome.Restriction

/-!
# Level one determines height (standard geometry)
-/

public section

namespace OAI.NumberTheory.Langlands.ED.Dome

open ArithmeticIntersections FundamentalCurve.HeightFacts Section.Geo
open scoped Standard
attribute [local instance] ClearNight.panes

variable {R : Arith} [R.Coherent] {s : Scalar R} (hs : s.Valid)
include hs

/-- Level one determines height (ambient). -/
theorem first_ambient {F G : Assignment Unit R.B}
    (hf : BundleFamily s F) (hg : BundleFamily s G) (h : First F G) (x : Unit → ℂ) :
    s.vec (lines F) x = s.vec (lines G) x := by
  exact ambient hs hf hg h x

variable [R.NeutralTensor] {U : R.wires.Sub} {c : Bool}

/-- Level one determines height at arithmetic stages. -/
theorem first_stage {F G : Assign U c Unit}
    (hf : BundleFamily (U.scalar s c) F) (hg : BundleFamily (U.scalar s c) G)
    (h : First F G) (x : Unit → ℂ) :
    vecVB U s c F x = vecVB U s c G x := by
  exact stage hs hf hg h x

end OAI.NumberTheory.Langlands.ED.Dome
