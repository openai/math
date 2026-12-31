module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRayDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Framed propagation on one fiber

Definition for both phase and amplitude solvers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Micro

open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- The coefficients for transport: in the frame, a forced matrix ODE.
`q` is the inverse temporal coefficient in transport. -/
structure Wire (ι : Type) where
  A : Matrix ι ι ℝ
  F : Matrix ι ι ℝ
  q : ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ
local notation "G" => ι → ℝ

/-- Inhomogeneous variation of constants. -/
def run (A : ℝ → M) (f : ℝ → G) (s : ℝ) (v : G) (t : ℝ) : G :=
  ampAlong A s t *ᵥ v + ∫ r in s..t, ampAlong A r t *ᵥ f r

def Wire.inject (c : Wire ι) (f : G) : G :=
  c.q • (c.F *ᵥ f)

/-- Transport in this frame. -/
def send (c : ℝ → Wire ι) (f : ℝ → G) (s : ℝ) (v : G) (t : ℝ) : G :=
  (c t).F⁻¹ *ᵥ run (fun r => (c r).A) (fun r => (c r).inject (f r)) s ((c s).F *ᵥ v) t

lemma send_free (c : ℝ → Wire ι) (s : ℝ) (v : G) (t : ℝ) :
    send c 0 s v t = (c t).F⁻¹ *ᵥ (ampAlong (fun r => (c r).A) s t *ᵥ ((c s).F *ᵥ v)) := by
  simp only [send, Wire.inject, run, Pi.zero_apply, Matrix.mulVec_zero, smul_zero,
    intervalIntegral.integral_zero, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Light
