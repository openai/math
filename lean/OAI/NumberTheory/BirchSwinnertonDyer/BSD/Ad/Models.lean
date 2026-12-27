module
import Mathlib.Analysis.Calculus.FDeriv.Const
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.B.API

/-!
# Positivity

On a topological parameter space K equipped with a notion of test disk,
call an internal family of cloud points **positive** if uniformly (for gap)
approximable by holomorphic images of constant presentations of controlled size.

The consequence: volumes approximable by internal scalar functions,
upper semicontinuous, disk maximum property after subtracting real parts of
holomorphic functions. This module is independent of RS/U-analysis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open H.Row H2 _root_.Filter Filter

variable {A B : Slot} {e : Env}
variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]
  {test : (ℂ → K) → Prop} {other : (ℂ → L) → Prop}

/-- Continuous and holomorphic on test disks. -/
def DiskHol (test : (ℂ → K) → Prop) (f : K → ℂ) :=
  Continuous f ∧ ∀ d, test d → ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ (f ∘ d) z

/-- Scalar consequence of positivity. -/
def DiskUpper (test : (ℂ → K) → Prop) (v : K → ℝ) :=
  UpperSemicontinuous v ∧ ∀ d, test d →
    ∀ g : ℂ → ℂ, (∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ g z) →
      ∃ z : ℂ, ‖z‖ = 1 ∧ v (d 0) - (g 0).re ≤ v (d z) - (g z).re

/-- Matrix on internal sequences, holomorphic index by index. -/
def OpHol (test : (ℂ → K) → Prop) (F : (ℕ → K) → Op A B) :=
  ∀ i a b, ∃ f, DiskHol test f ∧ ∀ x : ℕ → K, F x i a b = f (x i)

theorem OpHol.const (f : Op A B) : OpHol test (fun _ => f) :=
  fun _ _ _ => ⟨fun _ => _, ⟨continuous_const, fun _ _ _ _ => differentiableAt_const _⟩, fun _ => rfl⟩

namespace Cloud

variable [Live A] [Live B]

/-- A raw positive model. -/
def Model (test : (ℂ → K) → Prop) (X : (ℕ → K) → Cloud e A) :=
  ∃ (B : Slot) (y : Program e B) (F : (ℕ → K) → Op A B),
    y.Nice A.own ∧ OpHol test F ∧ ∀ x,
      (F x).Surj ∧ (y.push (F x)).Admitted ∧ ofProg (y.push (F x)) = X x

/-- Positive internal family. Uniform approximation for gap. -/
def Positive (test : (ℂ → K) → Prop) (X : (ℕ → K) → Cloud e A) :=
  ∀ ε : ℝ, 0 < ε → ∃ X', Model test X' ∧
    ∀ x, gap (X x) (X' x) ≤ ε ∧ gap (X' x) (X x) ≤ ε

end Cloud
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
