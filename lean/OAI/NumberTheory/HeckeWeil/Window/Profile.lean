module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Function

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win

open Set MeasureTheory

/-- Top angle cell; coordinates after folding. -/
abbrev cell : Set ℝ := Icc 0 1

/-- Uniform angular distribution. -/
def ang : Measure ℝ := volume.restrict cell

instance : IsProbabilityMeasure ang := ⟨by simp [ang, cell]⟩

instance : NullSingletonClass ang := by unfold ang; infer_instance

/-- Temperatures, in log slope and angle coordinates. -/
abbrev Heat := ℝ × ℝ → ℝ

/-- log-slope × top cell -/
def beam : Measure (ℝ × ℝ) := volume.prod ang

/-- Full log slope × cell region. -/
def region : Set (ℝ × ℝ) := univ ×ˢ cell

/-- Angles of anchors are only used on `cell`.
Bounded measurable anchor profile. -/
structure Bdd (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  bdd : ∃ C, ∀ θ ∈ cell, |g θ| ≤ C

/-- A true angular anchor, used as tap. -/
structure IsTap (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  convex : ConvexOn ℝ cell g
  continuous : ContinuousOn g cell

/-- Momentum at radius r, angle θ. First coordinate vertical. -/
def mom (r θ : ℝ) : ℝ × ℝ := (r, r * θ)

/-- Coordinates of a momentum away from the vertex. -/
def polar (z : ℝ × ℝ) : ℝ × ℝ := (-Real.log z.1, z.2 / z.1)

/-- Momentum cone on an angle set (always includes vertex). -/
def cone (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | z = 0 ∨ (0 < z.1 ∧ z.2 / z.1 ∈ S)}

/-- Energy for a window temperature f(s,θ), in momentum coordinates.
Of interest only on the cone (at its vertex vanishes). -/
def energy (f : Heat) (z : ℝ × ℝ) : ℝ :=
  z.1 * f (polar z)

/-- Temperature from energy. -/
def heat (e : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.exp x.1 * e (mom (Real.exp (-x.1)) x.2)

/-- Rectangular temperature on log slope-angle region. -/
def box (I S : Set ℝ) (t : ℝ) : ℝ × ℝ → ℝ := (I ×ˢ S).indicator fun _ => t

/-- Log slope translation. -/
def move (h : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ :=
  f (x.1 - h, x.2)

/-- Subtract a constant from energy and cut at zero. -/
def lose (k : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ :=
  max (f x - k * Real.exp x.1) 0

/-- f supported on I in log slope on top cell. -/
def BandOn (f : Heat) (I : Set ℝ) : Prop :=
  ∀ x ∈ region, x.1 ∉ I → f x = 0

/-- Upper bound on top cell. -/
def Cap (f : Heat) (T : ℝ) : Prop :=
  ∀ x ∈ region, f x ≤ T

/-- Temperature profile for a window on log slope-angle space.
Except for measurability we only impose conditions on `region`. -/
structure Profile (f : Heat) : Prop where
  measurable : Measurable f
  nonneg : ∀ x ∈ region, 0 ≤ f x
  bdd : ∃ T, Cap f T
  supp : ∃ L U, BandOn f (Icc L U)

/-- Regularity condition sometimes needed only on output energy for supply:
lower semicontinuity almost everywhere (for profiles: approximate energy
from below by Lipschitz minorants). -/
def LowerOK (f : Heat) : Prop :=
  ∀ᵐ x ∂beam, LowerSemicontinuousWithinAt f region x

/-- Scaled energy bound on the cell. s=0 is the unlimited regime. -/
def EB (s : ℝ) (f : Heat) (E : ℝ) : Prop :=
  ∀ x ∈ region, s * (Real.exp (-x.1) * f x) ≤ E

/-- Band-width bound: fits in a closed band of displacement `L`. -/
def Width (f : Heat) (L : ℝ) : Prop :=
  ∃ b, BandOn f (Icc b (b + L))

/-- Profile with width and scaled energy bounds. -/
structure Fits (s : ℝ) (f : Heat) (L E : ℝ) : Prop extends Profile f where
  width : Width f L
  eb : EB s f E

/-- Two profiles on a common band of log-length L. -/
def JointBand (L : ℝ) (f g : Heat) : Prop :=
  ∃ b, BandOn f (Icc b (b + L)) ∧ BandOn g (Icc b (b + L))

/-- Loss of k in scaled energy. If k>0 and s=0, complete loss. -/
def burn (s k : ℝ) (f : Heat) : Heat :=
  if s = 0 ∧ 0 < k then 0 else lose (k / s) f

/-- Clip to temperature below t. -/
def below (t : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ := min (f x) t

/-- Subtract floor t and clip at zero. -/
def above (t : ℝ) (f : Heat) (x : ℝ × ℝ) : ℝ := max (f x - t) 0

/-- Restrict to angles. -/
def angles (S : Set ℝ) (f : Heat) := (univ ×ˢ S).indicator f

end OAI.NumberTheory.HeckeWeil.Win
