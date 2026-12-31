module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Flat

/-!
# Ordered-leg form of the flat self-kernel

Writing out contractions of the self-kernel in the ordered slots, rather
than symmetrizing, helps in the finer localization arguments (as in ADS,
`hmem`). We also remove the hard cutoff on the integration angle, using
the symmetry that exchanges the slots.

Taking the half-sum of `afOrder` with the ket arguments interchanged recovers
`af` on helicity packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Smooth partition for the exchange symmetry.
`mixCut θ + mixCut (π-θ) = 1`. -/
def mixCut (θ : K) : K :=
  K.smoothTransition (1/2 + K.cos θ)

/-- Angular integral with smooth cut. -/
def mixFM (a : Twin) : Twin :=
  fun p => ∫ᶻ θ in 0..K.pi, (mixCut θ / K.sin θ) • (mixAvg a θ p - a p)

/-- Self-kernel with smooth cut. -/
def afOrderOp (L : K) (a : Twin) : Twin :=
  fun p => afWeight L p • a p + (detSq p / 2) • mixFM a p

/-- Open-leg contraction on a simple (unsymmetrized) tensor.
Linear in x,y; bra z in the second slot. -/
def afOrder (L : K) (x y z : Rad) : Rad :=
  contract (afOrderOp L (pair x y)) z

/-- Ordered matrix element: bra pair w,z on the output. -/
def afO (L : K) (x y w z : Rad) : KC :=
  kip2 w (afOrder L x y z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
