module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Base
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.VectorCalculus.MatrixIdentities
public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.VectorCalculus.ScopedInstances

/-! # Geometry of a moving frame

These are the instantaneous estimates supplied by the constructions
of lenses (see Paper I, "Transport and diffusion of vorticity on a cell scale").

A lens takes a working region (the "active" labels) through a winding
motion. Even for treating the evolution of fields initially supported
there, the estimates on the *global* motion, through all intermediate
times, are important. There can also be "idle" labels in a region the
winding doesn't affect much.

Pieces are sorted by their geometric regime (the depth limit). At a
given instant there is an anisotropic scale triple. In the basic frame,
after factoring those scales from the input axes, we have good Jacobians
on the active set. We require less globally: in particular we track
both condition numbers and variations transverse to the long axis.
The latter help estimate the induced pressure.

In a shear there may additionally be an input-side change of labels,
with controlled first derivative.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set

namespace VorticityPreparation.LocalizedVorticity.Lens
open scoped FastVector

/-- Geometric regimes: shallower for heating (with a weak variant),
deeper for shearing, and a quad regime used for quadratic exploitation.
See `Depth.Safe`. -/
inductive Kind
  | weak
  | heat
  | shear
  | quad
  deriving DecidableEq, Inhabited

abbrev Axes := R3 ≃ₗᵢ[ℝ] R3

/-- Factor scales on the input side of the Jacobian (see
`njac`). Axis 0 is compressed the most (factor d), axis 2 stretched
(factor m). The depth can vary even during a single motion. -/
structure Depth where
  d : ℝ
  e : ℝ
  m : ℝ
  /-- Columns are the axes, ordered matching d/e/m. Orientation
  (positive determinant), if needed, is imposed separately. -/
  axes : Axes

instance : Inhabited Depth :=
  ⟨⟨1, 1, 1, .refl ℝ _⟩⟩

namespace Depth

variable (q : Depth)

def scale : Fin 3 → ℝ := ![q.d, q.e, q.m]

/-- To normalized input variations. -/
def normalize : Mat 3 3 :=
  (matDiag q.scale).comp q.axes.symm.toLinearIsometry.toContinuousLinearMap

def stretch : Mat 3 3 :=
  q.axes.toLinearIsometry.toContinuousLinearMap.comp (matDiag (fun i => (q.scale i)⁻¹))

/-- Jacobian with respect to normalized label coordinates. -/
def njac (B : Motion) (t : ℝ) (x : R3) : Mat 3 3 :=
  (B.D t x).comp q.stretch

/-- Its inverse. -/
def ninv (B : Motion) (t : ℝ) (x : R3) : Mat 3 3 :=
  q.normalize.comp (B.B t x)

structure Ordered : Prop where
  pos : 0 < q.d
  le_e : q.d ≤ q.e
  le_one : q.e ≤ 1
  one_le : 1 ≤ q.m
  det : q.d * q.e * q.m = 1

/-- Depths allowed while in a given regime; `P` absorbs cheap factors. -/
structure Safe (p : Cell) (k : Kind) (P : ℝ) : Prop extends q.Ordered where
  round : k = .shear ∨ k = .quad → q.d = q.e
  shear_m : k = .shear → p.h * q.m ≤ P
  quad_m : k = .quad → p.h * q.m ≤ P * p.E ^ (0.2 : ℝ)
  heat_m : k = .heat ∨ k = .weak → p.h * q.m ≤ P * p.E ^ (-77 : ℝ)
  heat_d : k = .heat ∨ k = .weak → q.d⁻¹ ≤ P * (p.V * p.h)
  heat_e : k = .heat ∨ k = .weak → q.e⁻¹ ≤ P * (p.V * p.h) * p.E ^ (-80 : ℝ)
  weak_d : k = .weak → q.d⁻¹ ≤ P * (p.V * p.h) * p.E ^ (-5 : ℝ)

/-- The basic winding prefix estimates, also allowing in-progress motions. -/
structure Basic (P : ℝ) (A : Set R3) (B : Motion) (t : ℝ) : Prop where
  fwd (x : R3) : ‖B.D t x‖ ≤ P * q.m
  bwd (x : R3) : ‖B.B t x‖ ≤ P * q.m
  cond (x : R3) : ‖B.D t x‖ * ‖B.B t x‖ ≤ P * q.m / q.d
  dbwd (x : R3) : ‖fderiv ℝ (B.B t) x‖ ≤ P * q.m / q.d
  dni : ∀ x ∈ A, ‖(fderiv ℝ (q.ninv B t) x).comp q.stretch‖ ≤ P
  /-- Transverse rows (axis 0, 1) of the normalized inverse on the
  working set can be tested even against Jacobians at arbitrary labels:
  the variation estimate in terms of physical distance has room for
  the cost of another, even un-normalized, inverse Jacobian there. For
  the longitudinal row we allow an extra factor `m`. -/
  cone : ∀ x, ∀ y ∈ A, ∀ i : Fin 3,
    ‖B.B t x‖ * ‖((EuclideanSpace.proj i).comp (q.ninv B t y)).comp (B.D t x - B.D t y)‖ ≤
      max 1 (q.scale i) * (P * q.m / q.d) * dist (B t x) (B t y)
  jac_jet : ∀ x ∈ A, ∀ j, JetBoundAt j 2 ((P * q.m)⁻¹) (q.njac B t) x P
  inv_jet : ∀ x ∈ A, ∀ j, JetBoundAt j 2 ((P * q.m)⁻¹) (q.ninv B t) x P

end Depth

structure Idle (P : ℝ) (I : Set R3) (F : Motion) (t : ℝ) : Prop where
  fwd : ∀ x ∈ I, ‖F.D t x‖ ≤ P
  bwd : ∀ x ∈ I, ‖F.B t x‖ ≤ P
  dbwd : ∀ x ∈ I, ‖fderiv ℝ (F.B t) x‖ ≤ P

structure Relabel (k : Kind) (P : ℝ) (C : Motion) : Prop where
  fwd (x : R3) : ‖C.D 0 x‖ ≤ P
  bwd (x : R3) : ‖C.B 0 x‖ ≤ P
  trivial : k ≠ .shear → C 0 = id

/-- The frame at this instant admits the indicated depth. The key
field `factor` says we can peel off a controlled input relabeling
(possibly nontrivial only for `shear`), leaving a good basic lens. -/
structure Depth.View (q : Depth) (p : Cell) (k : Kind) (P : ℝ)
    (A : Set R3) (F : Motion) (t : ℝ) (side : (R3 → R3) → Prop) : Prop where
  safe : q.Safe p k P
  factor : ∃ B C : Motion, side (B 0) ∧ side (C 0) ∧
    q.Basic P (C 0 '' A) B 0 ∧ Relabel k P C ∧ F t = B 0 ∘ (C 0)
  dbwd_shear : k = .shear → ∀ x, ‖fderiv ℝ (F.B t) x‖ ≤ P / (p.h * q.d)
  rough (x : R3) : JetBoundAt 2 1 1 (F.D t) x (P * p.V ^ 7)
  rough_inv (x : R3) : JetBoundAt 2 1 1 (F.B t) x (P * p.V ^ 7)
  active : ∀ x ∈ A, JetBoundAt 2 1 ((q.m + p.h⁻¹)⁻¹) (F.B t) x (P / q.d)

def sidePer (L : ℝ) (f : R3 → R3) : Prop := IsPer L (f - id)
def sideSupp (S : Set R3) (f : R3 → R3) : Prop := ∀ x ∉ S, f x = x

/-- Snapshot in the torus. Periodicity is witnessed by lattice-equivariance
of the map and the factors. We also carry a speed estimate through the
construction (e.g. during a lens loop that samples densely while visiting the
same depths many times). -/
structure Frame (p : Cell) (k : Kind) (P : ℝ)
    (A : Set R3) (F : Motion) (t : ℝ) : Prop where
  domain : sidePer p.L (F t)
  view : ∃ q : Depth, q.View p k P A F t (sidePer p.L)
  speed (x : R3) : JetBoundAt 1 1 1 (F.velocity t) x P
  badge : Idle P {x | F t x ∈ p.badge} F t

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
