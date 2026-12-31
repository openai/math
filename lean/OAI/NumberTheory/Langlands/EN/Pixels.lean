module

public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Evaluations inside an ambient geometry

This is used to construct the evaluated geometries by closing evaluated
regular states. We work inside some (possibly larger) ambient geometry
at each evaluation. No splitting law on the latter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab MeasureTheory Filter

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω]

/-- AE core. -/
structure PixelMap (G : Geo K) (μ : Measure Ω) (H : Ω → Geo K) where
  image {A} (x : State G A) (ω : Ω) : State (H ω) A
  rate_eq (ω) : rate (H ω) = rate G
  image_zero (A ω) : image (0 : State G A) ω = 0
  integrable_dist_sq {A} (x y : State G A) :
    Integrable (fun ω => dist (image x ω) (image y ω) ^ 2) μ
  integral_dist_sq {A} (x y : State G A) :
    ∫ ω, dist (image x ω) (image y ω) ^ 2 ∂μ = dist x y ^ 2
  ae_push {A B} (e : Gate A B) (x) :
    ∀ᵐ ω ∂μ, image (push e x) ω = push e (image x ω)
  ae_tens {A B} (x : State G A) (y : State G B) :
    ∀ᵐ ω ∂μ, image (x ⊗ₑ y) ω = image x ω ⊗ₑ image y ω
  ae_warm {A} (x : State G A) (t) :
    ∀ᵐ ω ∂μ, image (warm x t) ω = warm (image x ω) t
  ae_interp {A} (x y : State G A) (t) :
    ∀ᵐ ω ∂μ, image (interp x y t) ω = interp (image x ω) (image y ω) t

variable {G : Geo K} {μ : Measure Ω} {H : Ω → Geo K}

namespace PixelMap

variable (P : PixelMap G μ H)

/-- Essentially bounded evaluated norm. -/
def Reg {A} (x : State G A) : Prop :=
  ∃ M : ℝ, ∀ᵐ ω ∂μ, dist (P.image x ω) 0 ≤ M

def Nearest : Prop :=
  ∀ {A B : Lab K} (x : State G (A.prod B)) (a b),
    ∀ᵐ ω ∂μ, dist (P.image x ω) (P.image (splitProj x) ω) ≤
      dist (P.image x ω) (P.image (a ⊗ₑ b) ω)

def Thick : Prop := ∀ A, Dense {x : State G A | P.Reg x}

def PastingOn (s : Set Ω) : Prop :=
  ∀ {A} (x y : State G A), ∃ z, ∀ᵐ ω ∂μ,
    (ω ∈ s → P.image z ω = P.image x ω) ∧
    (ω ∉ s → P.image z ω = P.image y ω)

def Pasting : Prop :=
  ∀ ⦃s⦄, MeasurableSet s → P.PastingOn s

end PixelMap

variable [TopologicalSpace Ω]

/-- Regular states have everywhere meaningful evaluations. -/
structure Pixels (G : Geo K) (μ : Measure Ω) (H : Ω → Geo K)
    extends PixelMap G μ H where
  continuous_dist {A} {x y : State G A} :
    toPixelMap.Reg x → toPixelMap.Reg y →
      Continuous (fun ω => dist (image x ω) (image y ω))
  image_push {A B} (e : Gate A B) {x} (hx : toPixelMap.Reg x) (ω) :
    image (push e x) ω = push e (image x ω)
  image_tens {A B} {x : State G A} {y : State G B}
      (hx : toPixelMap.Reg x) (hy : toPixelMap.Reg y) (ω) :
    image (x ⊗ₑ y) ω = image x ω ⊗ₑ image y ω
  image_warm {A} {x : State G A} (hx : toPixelMap.Reg x) (t ω) :
    image (warm x t) ω = warm (image x ω) t
  image_interp {A} {x y : State G A} (hx : toPixelMap.Reg x) (hy : toPixelMap.Reg y) (t ω) :
    image (interp x y t) ω = interp (image x ω) (image y ω) t

end OAI.NumberTheory.Langlands.EN
