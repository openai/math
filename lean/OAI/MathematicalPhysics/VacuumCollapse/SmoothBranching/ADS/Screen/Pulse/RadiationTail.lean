module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.JointCore

/-!
# TT radiation tails

Matching data between long and short regions in ADS qpre. We can use
the same notion at both ends; only the reflecting sign changes. The
time variable is relative to the reference front, measured in units of
the short scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave
open scoped Matrix

variable [Zoom]

abbrev Tail := K → KS2 → KMat 3 3

/-- Include as pure spatial block. -/
def shore (M : KMat 3 3) : KMat 4 4 :=
  Matrix.of (Fin.cons 0 (fun i => ktx 0 (M i)))

/-- An amplitude for the two physical polarizations. -/
structure Ringing (p : ℝ) (T : BandSpec) (v : ℝ) (b : Tail) : Prop where
  even (τ n) : b τ (-n) = b τ n
  symm (τ n) : (b τ n).IsSymm
  normal (τ n) : b τ n *ᵥ n.val = 0
  trace (τ n) : (b τ n).trace = 0
  lifts : Lifts (Function.uncurry b)
  angle (τ n) : Hol (b τ) (kBall p n)
  band (n) : T.string (fun τ => b τ n)
  price (τ n) : Price v (b τ n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
