module

public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol
variable [Scale]

/-- Time sheet of constant width. -/
def band (w : 𝓡) : Sheet 𝓡 := ⟨univ, fun _ => {v | |v| ≤ w}⟩

/-- Open horizontal slab extending down to depth `b`, up to height `t`. -/
def slab (b t : 𝓡) : Set 𝓒 := {z | -b < cim z ∧ cim z < t}

/-- Downward slab height up to and a little beyond the boundary. -/
def brim (w w' : 𝓡) := ∀ r : ℝ, 1 < r → w' < fixed r * w

/-- Positive infinitesimal relative slowdown, still valuation one. -/
abbrev SmallLag (κ : 𝓡) : Prop := 0 < κ ∧ brim 1 (1 + κ) ∧ ‖κ‖ = 1

/-- A wave extends, after choosing an imaginary part, to an asymmetric slab.
One can go down through the critical boundary with an extra cost there. -/
structure Crest (w h a b : 𝓡) (f : 𝓡 → 𝓡) (A : ℝ) : Prop where
  fee : LineExtensionBound (band w) f A
  support : ∀ t, t ∉ Icc a b → f t = 0
  pulse : ∀ x y, ‖intervalIntegral x y f‖ ≤ A * ‖h‖
  continuation : ∀ u, w ≤ u → brim w u →
    ∃ F : 𝓒 → 𝓒, Hol F (slab u (2 * h)) ∧
      (∀ x : 𝓡, cre (F x) = f x) ∧
      ∀ z ∈ slab u (2 * h),
        ‖F z‖ ≤ A / ‖w‖ ^ 2 ∧
        (0 ≤ cim z → ‖F z‖ ≤ A) ∧
        (cre z ∉ Icc a b ∨ h ≤ cim z → F z = 0)

/-! ## Runs and derivative prices -/

/-- With time and labels ranging independently in fixed regions and
with no change of spatial caps we can pay for primitives on each
lane without having to change rates. -/
structure Run (X : Type) where
  time : Sheet 𝓡
  land : Sheet X

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

def Run.sheet (r : Run X) : Sheet (𝓡 × X) :=
  ⟨r.time.dom ×ˢ r.land.dom, fun p => {v |
    (v.2 = 0 ∧ v.1 ∈ r.time.dir p.1) ∨
    (v.1 = 0 ∧ v.2 ∈ r.land.dir p.2)}⟩

structure Run.Good (r : Run X) : Prop where
  time : r.time.OK
  land : r.land.OK
  ord : r.time.dom.OrdConnected
  diameter : ∀ t ∈ r.time.dom, ∀ u ∈ r.time.dom, ‖u - t‖ ≤ 1
  widths : ∀ t ∈ r.time.dom, ∀ v ∈ r.time.dir t, ‖v‖ ≤ 1

variable {X₀ : ℕ → Type} [Model X X₀]

/-- Price for spatial variation, the norm on a ray after subtracting the
value at its center. -/
def Shift (S : Sheet X) (f : X → 𝓡) (p : ℝ) : Prop :=
  ∀ x v, Ray S x v → Fare (fun t => f (x + t • v) - f x) p

/-- Price including a time derivative. -/
structure Timed {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {Y₀ : ℕ → Type} [Model Y Y₀]
    (k : Run X) (f : 𝓡 × X → Y) (A : ℝ) : Prop where
  bill : LineExtensionBound k.sheet f A
  rate : LineExtensionBound k.sheet (dirDerivWithin univ (1, 0) f) A

/-- Prices including an optional collection of spatial derivatives.
E.g., empty when only billing, late chart derivatives in §RQ.
Directions can vary with label, with *no* regularity assumed for
these vector fields themselves. -/
structure Watch {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {Y₀ : ℕ → Type} [Model Y Y₀]
    (k : Run X) (ways : Set (X → X)) (f : 𝓡 × X → Y) (A : ℝ) : Prop where
  bill : LineExtensionBound k.sheet f A
  space : ∀ v ∈ ways, LineExtensionBound k.sheet (fun p => dirDerivWithin univ (0, v p.2) f p) A

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
