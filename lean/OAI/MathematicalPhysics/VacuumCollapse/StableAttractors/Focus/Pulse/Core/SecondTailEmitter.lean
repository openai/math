module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Scroll
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Emission profile by a truncated primitive

Implementation definitions for `Pulse.emit`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core

set_option autoImplicit false

open ER Veil Tail Wedge Set Filter Topology Gauge
open Source (Profile)
variable {c : Source.Config} {j : Job c}

variable (v : j.Venue)

def patches (w : ℝ) := ⋃ i, v.patch i w

def shift (x : X 3) (t : ℝ) := x - t • axis (X 3) 0

def Room (δ : ℝ) : Prop := 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ x : X 3,
  shift x t ∈ patches v j.w → x ∈ patches v (2*j.w)

def width := Classical.epsilon (Room v)

def cut (δ t : ℝ) := Real.smoothTransition (2 - 2*t/δ)

def weight (χ : ℝ → ℝ) (n : ℕ) (t : ℝ) := χ t * (t^n / n.factorial)

def convolve (δ : ℝ) (b : ℝ → ℝ) (f : Profile) : Profile :=
  fun x => ∫ t in 0..δ, b t • f (shift x t)

/-- Truncated n-fold longitudinal primitive with cutoff near δ. -/
def prim (δ : ℝ) : ℕ → Profile → Profile
  | 0 => id
  | n+1 => convolve δ (weight (cut δ) n)

def long (n : ℕ) (f : Profile) : Profile := pds (List.replicate n 0) f

def tones (j : Job c) := Tick.tones ⟨j.order, false⟩

def coeff (u : Harp j) (i : j.Id) (h : Tone) : X 3 → Fin 2 → ℂ :=
  (v.patch i j.w).indicator (u i h.k ∘ (v.sail i).load)

def realVec : (Fin 2 → ℂ) →L[ℝ] X 2 :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

def harpSum (u : Harp j) (i : j.Id) (ζ : X 3) (θ : ℝ) : X 2 :=
  ∑ h ∈ tones j, realVec (h.cis θ • coeff v u i h ζ)

/-- Phase sample: read the phase on the flight, far enough in the past
that all positive powers of depth are negligible. -/
def sample (k : ℝ) (φ : ScalF) (i : j.Id) (ζ : X 3) :=
  φ (v.fly i (X.cons (-k) ζ))

/-- Raw oscillatory profile from compressed labels, sampled phase,
and the sum over the emission harmonics. -/
def raw (k : ℝ) (u : Harp j) (φ : ScalF) : Profile :=
  fun ζ => ∑ i, harpSum v u i ζ (k * sample v k φ i ζ)

def pref (j : Job c) (k : ℝ) := k⁻¹ * a k ^ j.order

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Pulse.Core
