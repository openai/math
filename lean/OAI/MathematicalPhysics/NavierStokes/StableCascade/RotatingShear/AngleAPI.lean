module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.WeakDefs
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Aperture

/-!
# Reading the shear clock — interface

Paper IV, CF (angle inversion). This is the pointwise-in-label part of
flow recovery. Given the null signal modulo angular polynomials, it finds
the remaining ambiguity in the deformation gradient: affine change of
time, skew rotation and scaling. Spatial synchronization of this gauge is
a separate step.

The temporal test and multiplier conventions are in `WeakDefs`. We work
with smooth (e.g. regularized) variations; all quantitative assumptions on
their time derivatives are explicit. On the nominal motion, we include the
band hypotheses on deformation gradients directly, and impose the rotating
shear through its metric. The result uses just one window at a time.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.RotatingShear

open Analysis.AsymptoticField MaterialKernel Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Linear part of a space-time gauge: infinitesimal similarity and affine
clock. -/
abbrev Generator := Fin 6 → 𝓡

def Generator.mat (g : Generator) : AsymptoticMatrix3 :=
  !![g 0, -g 3, g 2; g 3, g 0, -g 1; -g 2, g 1, g 0]

def Generator.age (g : Generator) (t : 𝓡) : 𝓡 :=
  g 4 * t + g 5

def shear (s : 𝓡) : AsymptoticMatrix3 :=
  !![1, s, 0; 0, 1, 0; 0, 0, 1]

/-- Express a metric tensor in shear coordinates. -/
def reduced (s : 𝓡) (G : AsymptoticMatrix3) : AsymptoticMatrix3 :=
  (shear (-s))ᵀ * G * shear (-s)

/-- Reference shear parameter. -/
def Window.s (W : Window) (c t : 𝓡) : 𝓡 :=
  W.Ω * t + c

variable (a : Aperture) (m : Motion) (W : Window)

/-- Time derivative of the deformation gradient. -/
def A' (t : 𝓡) (x : AsymptoticVector3) :
    AsymptoticMatrix3 := dirDerivWithin univ (1:𝓡) (fun z => m.A z x) t
def dA' (t : 𝓡) (x : AsymptoticVector3) :
    AsymptoticMatrix3 := dirDerivWithin univ (1:𝓡) (fun z => m.dA z x) t

/-- Geometric shear hypotheses on this window. -/
structure ScanHyp (c : 𝓡) : Prop where
  offset : ‖c‖ ≤ exp W.ω
  metric : ∀ x ∈ a.core,
    Band W (fun t => reduced (W.s c t) ((m.A t x)ᵀ * m.A t x) - 1) (exp (-W.ω))
  rate : ∀ x ∈ a.core, ∀ t ∈ W.span,
    exp W.ω ≤ ‖reduced (W.s c t) ((m.A t x)ᵀ * A' m t x) 0 1‖
  avoid : ∀ x ∈ a.core, ∀ u ∈ W.core, ∀ t ∈ m.I \ W.span,
    ‖m.A t x *ᵥ asymptoticUnitVec 2‖ ≤ exp (-W.ω / 10) * ‖m.A t x *ᵥ ![-W.s c u, 1, 0]‖

variable (r : 𝓡 → 𝓡)

/-- Central time hypotheses. Symmetries express curl-freeness of the velocity
and its variation. The shear condition allows (for instance) a small
rate pilot if its deviation in accumulated shear is of order Ω⁻¹. -/
structure WindowHyp : Prop where
  omega : W.ω = a.ω
  gain : 10^9 * a.d ≤ W.δ
  cost : W.δ ≤ 1.19 * a.p
  span : W.span ⊆ m.I
  regular_r : Regular r
  r_bound : ∀ t ∈ W.span, ‖r t‖ ≤ exp a.d
  clock : ∀ t ∈ W.span, dirDerivWithin univ (1:𝓡) r t = m.clock t
  scan : ∃ c, ScanHyp a m W c
  symm : ∀ x ∈ a.core, ∀ t ∈ W.span, ((m.A t x)ᵀ * A' m t x).IsSymm
  tangent : ∀ x ∈ a.core, ∀ t ∈ W.span,
    ((m.dA t x)ᵀ * A' m t x + (m.A t x)ᵀ * dA' m t x).IsSymm
  band_A : ∀ x ∈ a.core, Band W (fun t => m.A t x) (exp a.d)
  band_A' : ∀ x ∈ a.core, Band W (fun t => A' m t x) (exp a.d)
  var : ∀ x ∈ a.core, ∀ t ∈ W.span, ‖m.dA t x‖ ≤ exp a.d
  var' : ∀ x ∈ a.core, ∀ t ∈ W.span, ‖dA' m t x‖ ≤ exp a.d
  dir : ∀ x ∈ a.core, ∀ t ∈ W.span, ∀ v, ‖dirDerivWithin univ v (m.A t) x‖ ≤ exp a.d * ‖v‖
  dir' : ∀ x ∈ a.core, ∀ t ∈ W.span, ∀ v, ‖dirDerivWithin univ v (A' m t) x‖ ≤ exp a.d * ‖v‖

end StableCascade.RotatingShear

end

end OAI.MathematicalPhysics.NavierStokes
