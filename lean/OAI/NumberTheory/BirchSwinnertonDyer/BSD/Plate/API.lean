module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Maps.Proper.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.VK.Peak.Impl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Metric
open scoped Topology

/-- Polynomial-growth holomorphic interpolation. `X` has global local
coordinates `x`, and becomes proper on adjoining an extra holomorphic
coordinate `w`. Interpolate on any finite subset of a single fiber.
The growth estimate uses chart size.
-/
public theorem peak_interpolate {ι X : Type} [Fintype ι] [TopologicalSpace X]
    [T2Space X] [SecondCountableTopology X]
    (x : X → (ι → ℂ)) (w : X → ℂ) (hx : IsLocalHomeomorph x)
    (hw : ∀ z ψ, ContinuousAt ψ z → x ∘ ψ =ᶠ[𝓝 z] id → DifferentiableAt ℂ (w ∘ ψ) z)
    (hp : IsProperMap (fun p ↦ (x p, w p)))
    (t : (ι → ℂ) × ℂ) (S : Set X) (hS : S.Finite)
    (ht : ∀ p ∈ S, (x p, w p) = t) (g : X → ℂ) :
    ∃ f : X → ℂ, Set.EqOn f g S ∧
    (∀ z ψ, ContinuousAt ψ z → x ∘ ψ =ᶠ[𝓝 z] id → DifferentiableAt ℂ (f ∘ ψ) z) ∧
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ p r (ψ : (ι → ℂ) → X), 0 < r → r ≤ 1 → ψ (x p) = p →
        ContinuousOn ψ (ball (x p) r) → (∀ z ∈ ball (x p) r, x (ψ z) = z) →
        ∀ M : ℝ, (∀ z ∈ ball (x p) r, ‖w (ψ z)‖ ≤ M) →
        r ^ Fintype.card ι * ‖f p‖ ≤ C * (1 + ‖x p‖ + M) ^ N := by
  exact VK.Peak.interpolate x w hx hw hp t S hS ht g

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
