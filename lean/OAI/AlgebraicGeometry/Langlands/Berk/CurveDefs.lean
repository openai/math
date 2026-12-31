module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import OAI.NumberTheory.Langlands.BLine.Harm
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! # Weakly subharmonic functions on analytic curves

Definitions via line charts; transport across charts in CurvePSH. -/

@[expose] public section

noncomputable section
open Topology Filter Set

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable (K) in
/-- Classical neighborhoods of a Berkovich point. -/
def cn (x : Berk A) : Filter (A →ₐ[K] K) :=
  comap pt (𝓝 x)

/-- Upper extension value; finite for locally bounded functions. -/
def extend (u : (A →ₐ[K] K) → ℝ) (x : Berk A) : ℝ :=
  limsup u (x.cn K)

/-- Harmonic germ. -/
inductive HarmAt (x : Berk A) : ((A →ₐ[K] K) → ℝ) → Prop
  | const (r : ℝ) : HarmAt x (fun _ => r)
  | log (a : A) (ha : 0 < x a) : HarmAt x (fun z => Real.log ‖z a‖)
  | add {u v} : HarmAt x u → HarmAt x v → HarmAt x (u + v)
  | const_mul {u} : HarmAt x u → ∀ c : ℝ, HarmAt x (fun z => c * u z)
  | congr {u v} : HarmAt x u → u =ᶠ[x.cn K] v → HarmAt x v

def HarmOn (s : Set (Berk A)) (u : (A →ₐ[K] K) → ℝ) : Prop :=
  ∀ x ∈ s, HarmAt x u

variable (K A) in
/-- Line chart of a curve; local homeomorphism preserving classical and harmonic structure. -/
structure Chart where
  e : OpenPartialHomeomorph (BLine K) (Berk A)
  point : K → (A →ₐ[K] K)
  coord : (A →ₐ[K] K) → K
  map_pt {a} : BLine.pt a ∈ e.source → e (BLine.pt a) = pt (point a)
  symm_pt {z} : pt z ∈ e.target → e.symm (pt z) = BLine.pt (coord z)
  harm_iff {x} {u : (A →ₐ[K] K) → ℝ} :
    x ∈ e.source → (HarmAt (e x) u ↔ BLine.HarmAt x (u ∘ point))

/-- Weakly subharmonic germ.

We only use this notion on charted opens of curves; the existence of a chart
is part of the definition. Any chart can be used. -/
def WPSHAt (x : Berk A) (u : (A →ₐ[K] K) → ℝ) : Prop :=
  ∃ c : Chart K A, x ∈ c.e.target ∧ BLine.WPSHAt (c.e.symm x) (u ∘ c.point)

def WPSHOn (s : Set (Berk A)) (u : (A →ₐ[K] K) → ℝ) : Prop :=
  ∀ x ∈ s, WPSHAt x u

end OAI.AlgebraicGeometry.Langlands.Berk
