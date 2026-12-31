module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRBasic

/-!
# One-sided paraproducts and superposition

Definitions for V §A4.

`para` is the spatial paradifferential multiplication used throughout. The
patch stencils and partition of unity are supplied as a `ConeCover`; on
the whole torus this data can be arbitrary, and on domains it is usually
chosen inward-pointing. We use the low pass with finite moment cancellation
from `Sob.R.Basic`. Always include the coarse term.

Basic convention for nonlinearities: real-valued functions of a tuple of
real arguments (including jets etc.); an extra base argument is allowed.
Directions can be complexified downstream.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ}

/-- Real part in physical space. -/
def realD (u : D d) : D d :=
  (2 : ℂ)⁻¹ • (u + conjD u)

/-- Frequency index of the smoothed coefficient paired with the n-th dyadic block,
using coarse threshold `b`. For n ≤ b the coefficient is kept fixed; thus,
by telescoping, we just get a single coarse term with input smoothed at b. -/
def paraIdx (b n : ℕ) : ℕ := (4 * max b n) / 5

/-- One-sided paraproduct for a fixed sampling cone. -/
def Stub.para (a : Stub d) (b : ℕ) (f u : D d) : D d :=
  fun k => ∑' n, mulD (a.low (paraIdx b n) f) (a.ana n u) k

/-- One-sided paraproduct T_f u with coarse threshold b, using the sampling
cones and partition c. -/
def para (c : ConeCover d) (b : ℕ) (f u : D d) : D d :=
  ∑ i, c.localize i ((c.stub i).para b f u)

/-- Left symbol of the single-stencil paraproduct. -/
def Stub.paraSym (a : Stub d) (b : ℕ) (f : D d) (z : X d × X d) : ℂ :=
  ∑' n, syn (a.low (paraIdx b n) f) z.1 * a.anaSym n z.2

/-- Left symbol of T_f. -/
def paraSym (c : ConeCover d) (b : ℕ) (f : D d) (z : X d × X d) : ℂ :=
  ∑ i, c.weight i z.1 * (c.stub i).paraSym b f z

/-- The stencil to evaluate over u samples only in v. -/
def ConeCover.Samples (c : ConeCover d) (u v : Set (X d)) : Prop :=
  ∀ i x, x ∈ cell u → x ∈ tsupport (c.weight i) →
    ∀ w ∈ (c.stub i).shifts, x + w ∈ cell v

section

variable {ι : Type}

/-- Base periodicity of a nonlinearity. -/
def BasePer (F : X d × (ι → ℝ) → ℝ) : Prop :=
  ∀ y, Per fun x => F (x, y)

/-- Smooth superposition, used for fields regular enough that ordinary Fourier
synthesis is valid. Only the real part of each field is read. -/
def compD (F : X d × (ι → ℝ) → ℝ) (u : ι → D d) : D d :=
  fcr fun x => F (x, fun i => synr (u i) x)

variable [Fintype ι]

/-- Vertical partial derivative of a nonlinearity. -/
def vert (i : ι) (F : X d × (ι → ℝ) → ℝ) : X d × (ι → ℝ) → ℝ := by
  classical
  exact pd (Sum.inr i) F

/-- Remainder of paralinearization of F evaluated on a tuple u of real fields
(or the real parts of complex fields). -/
def parRem (c : ConeCover d) (b : ℕ) (F : X d × (ι → ℝ) → ℝ)
    (u : ι → D d) : D d :=
  compD F u - ∑ i, para c b (compD (vert i F) u) (realD (u i))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
