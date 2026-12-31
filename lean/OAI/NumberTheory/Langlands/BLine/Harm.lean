module

public import OAI.NumberTheory.Langlands.BLine.Box
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-! # Harmonic functions, weakly subharmonic functions -/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Harmonic near `x`, via the span of logarithms convention. -/
def HarmAt (x : BLine K) (f : K → ℝ) : Prop :=
  ∃ (s : Finset K) (m : K → ℝ) (c : ℝ), (∀ a ∈ s, 0 < x a) ∧
    ∀ᶠ z in x.cn, f z = c + ∑ a ∈ s, m a * Real.log (dist z a)

/-- Harmonic near `S`. -/
def HarmOn (S : Set (BLine K)) (f : K → ℝ) : Prop :=
  ∀ x ∈ S, HarmAt x f

/-- Conditions for a bounded weakly subharmonic function on an open (local boundedness).
Auxiliary for `WPSHAt`/`WPSHOn`. -/
structure BoundPSH (U : Set (BLine K)) (f : K → ℝ) : Prop where
  bounded : ∀ x ∈ U, ∃ C : ℝ, ∀ᶠ z in x.cn, |f z| ≤ C
  upper : ∀ z, pt z ∈ U → UpperSemicontinuousAt f z
  compare : ∀ (b : Box K), b.set ⊆ U → ∀ h, HarmOn b.set h →
    (∀ x ∈ b.bd, ∀ᶠ z in x.cn, f z ≤ h z) →
    ∀ z, pt z ∈ b.set → f z ≤ h z

/-- Locally bounded, weakly subharmonic near `x`. -/
def WPSHAt (x : BLine K) (f : K → ℝ) : Prop :=
  ∃ U ∈ 𝓝 x, BoundPSH U f

/-- Locally bounded, weakly subharmonic near `S`. -/
def WPSHOn (S : Set (BLine K)) (f : K → ℝ) : Prop :=
  ∀ x ∈ S, WPSHAt x f

/-- Upper extension value; finite when `f` is locally bounded. -/
def extend (f : K → ℝ) (x : BLine K) : ℝ :=
  limsup f x.cn

end OAI.NumberTheory.Langlands.BLine
