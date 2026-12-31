module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Sharp
public import OAI.NumberTheory.Langlands.Colors

/-!
# Markings interface for color prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open Filter Topology CategoryTheory
open FundamentalCurve Forms Pairing
open scoped RealInnerProductSpace

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} {X : Axes K n} {C : X.Colors}

variable [Points k]

/-- Unary anchors are attained in the chart. -/
def _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Imprints (m : Metering K) : Prop :=
  ∀ v, ∃ x : ℕ → Phi (K.A (K.ord 1)),
    Tendsto (fun r => (m.marking _).put (x r)) atTop (𝓝 ((m.marking _).embed v))

/-- A projection marking for each color. -/
structure Colors.Echo (C : X.Colors) (m : Metering K) where
  mark (b : X.Actor) (i : Fin n) : Phi b.R →+ K.H
  le (b i p) : ‖mark b i p‖ ^ 2 ≤ (C.fee b i).q p
  includes {b i} {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] K.R} {f}
      (u : Includes b i ρ f) (x) :
    mark b i (Phi.map f x) = m.vmap ρ x

/-- Desired axes result assuming the mixed target. -/
def Colors.Reduction (C : X.Colors) (m : Metering K) : Prop :=
  C.Mixed m → X.Sharp m

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
