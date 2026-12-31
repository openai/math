module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Defs

/-!
# Terminal signal estimates: predicates

See Cm2.2 for the signal space. A minimal internal regularity condition (`Rapid`)
lets us work pointwise. Externally we require a weighted off-band estimate to all
orders. In return the only changing norm is the sup norm.

A wire operation will use a sum of terms of a single *normal form* (NF), including a
temporal multiplier as final coefficient of each term. A **shell** is the admissible
class of multipliers; its compact two-chart bounds are uniform through all orders over YY.
It realizes the spatial decay needed for write trains. Moreover in the spectral
representation one gets convolution by a `Wash` kernel with rapid decay; its width is
wavelength divided by aperture.

All predicates are local to a calendar window. Through this file `a` usually denotes
a requested cost (lower bound). In particular 0 means subpower.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param
open scoped ContDiff

/-- Spectral convolution kernel of an unscaled temporal multiplier. -/
def core (m : Spec1) : Spec1 := proj 1 m

/-- Multiply by a cutoff of radius 2R. For the ROM printer we will truncate
spectral convolutions to finite width this way. -/
def cut (R : ℝ) (f : Spec1) : Spec1 := fun q => win (q/R) * f q

variable [Scale]

/-- Signal representative of cost `a`. -/
structure Band (a : Hy ℝ) (f : Hy Spec1) : Prop where
  rapid : Ev (Rapid f)
  bound (q : Hy ℝ) : ‖f q‖ ≲[sub] hh ^ a
  tails (q : Hy ℝ) (off : ¬ q - 1 ≲[sub] hh ^ e)
    (j : Hy ℕ) (hj : Std YY j) : ‖f q‖ * (1 + |q|) ^ j ≺[powb] 1

/-- Compact derivative bound. -/
def Edge (a : Hy ℝ) (m : Hy Spec1) : Prop :=
  ∀ (j : Hy ℕ), Std YY j → ∀ v : Hy ℝ, Ev (|v| ≤ 2) →
    ‖iteratedDeriv j m v‖ ≲[sub] hh ^ a

/-- Bounds of a coefficient on both charts (in particular for the compactified
exterior after division by the envelope, even when `k` is large). -/
structure Shell (k : Hy ℕ) (a : Hy ℝ) (m : Hy Mask) : Prop where
  fit : Ev (Fit k m)
  left : Edge a m.1
  right : Edge a m.2

/-- A convolution kernel of width `μ`, smooth through `k`. -/
structure Wash (μ : Hy ℝ) (k : Hy ℕ) (a : Hy ℝ) (f : Hy Spec1) : Prop where
  pos : Ev (0 < μ)
  diff : Ev (ContDiff ℝ k f)
  rapid : Ev (∀ (i : ℕ), i ≤ k → Rapid (iteratedDeriv i f))
  weight (i : Hy ℕ) (hi : Ev (i ≤ k)) (j : Hy ℕ) (hj : Std YY j) (q : Hy ℝ) :
    μ^(i+1) * ‖iteratedDeriv i f q‖ * (1 + |q| / μ) ^ j ≲[sub] hh ^ a

/-- Acceptable wavelength. -/
structure WaveOK (h : Hy ℝ) : Prop where
  pos : Ev (0 < h)
  size : h ≐[sub] hh

/-- Aperture range needed for the basic spectral estimates.
We often allow a dummy aperture 1. -/
structure ApertureOK (H : Hy ℝ) : Prop where
  pos : Ev (0 < H)
  upper : H ≲[sub] 1
  lower : hh ^ (0.5 : ℝ) ≲[sub] H

structure FrameOK (F : Hy Frame) : Prop where
  wave : WaveOK F.h
  waveIn : WaveOK F.hIn
  aper : ApertureOK F.H
  aperIn (i : Hy (Fin 4)) : ApertureOK (F.HIn i)
  span : F.span ≐[sub] hh ^ (e / 2)
  dil : F.d ≲[sub] hh ^ e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
