module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec

/-!
# Homogeneous wall condition over K

These conditions are used on the compact tensors of linear and quadratic
perturbations, in particular for the normalization and alignment of fields
(ADS qres).
We use "normal" boundary conditions: zero lower coefficients and radial gauge.
Here we include existence of an actual collar in radial gauge.
We don't include trace-freeness of the cubic FG coefficient: that will follow
from the equations.

We also name the even and odd projective parity, and inversion symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

variable (h : FG.Disk K K)

def invMat : Matrix (Fin 4) (Fin 4) K := Matrix.diagonal (Fin.cons 1 (-1))

def OddK : Prop :=
  ∀ t, ∀ x ∈ kDisk, h (ktx (t + K.pi) (-x)) = -(invMat * h (ktx t x) * invMat)

def EvenK : Prop :=
  ∀ t, ∀ x ∈ kDisk, h (ktx (t + K.pi) (-x)) = invMat * h (ktx t x) * invMat

def InvK : Prop :=
  ∀ t, ∀ x ∈ kDisk, h (ktx t (-x)) = invMat * h (ktx t x) * invMat

structure KNormal : Prop where
  smooth : SmoothZ h kTube
  symm (x) (hx : x ∈ kTube) : (h x).IsSymm
  period (t x) (hx : x ∈ kDisk) (j : K) (hj : IntK j) :
    h (ktx (t + 2 * K.pi * j) x) = h (ktx t x)
  quiet (t) (w : KS2) : FG.Quiet h t w.1
  radial : ∃ ε : K, 0 < ε ∧ ∀ x ∈ kTube, kZ x ≤ ε → FG.RadialVar h x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
