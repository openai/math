module

public import Mathlib.Analysis.Complex.Basic

/-!
# Tube of a central fiber

These definitions supply the tube used in
[compact specialization](Spill.lean),
which maps Betti cohomology of the tip fiber to that of the central fiber.

A tube here is an open embedding of a variable-radius family
of disks into a space over the complex line. Further conditions
(needed e.g. for Galois-equivariant specialization) such as covering
the central fiber are assumed separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Metric Filter
open Topology

namespace BSD.P6.PoGeo.Bubble

variable {X : Type} [TopologicalSpace X]

/-- Tube in a family over the line, with variable positive radius. -/
structure Tube (p : X → ℂ) (A : Type) [TopologicalSpace A] where
  radius : A → ℝ
  continuous_radius : Continuous radius
  radius_pos (a) : 0 < radius a
  τ : {w : A × ℂ // ‖w.2‖ < radius w.1} → X
  isOpenEmbedding : IsOpenEmbedding τ
  over (w) : p (τ w) = w.1.2

namespace Tube

variable {p : X → ℂ} {A : Type} [TopologicalSpace A] (T : Tube p A)

attribute [fun_prop] continuous_radius

@[fun_prop]
lemma continuous_τ : Continuous T.τ := T.isOpenEmbedding.continuous

/-- Fiber domain. -/
def domain (z : ℂ) : Set A := {a | ‖z‖ < T.radius a}

lemma isOpen_domain (z : ℂ) : IsOpen (T.domain z) :=
  isOpen_lt continuous_const T.continuous_radius

/-- Central map. -/
def center (a : A) : X := T.τ ⟨(a, 0), by simp [T.radius_pos]⟩

lemma over_center (a : A) : p (T.center a) = 0 := T.over _

@[fun_prop]
lemma continuous_center : Continuous T.center := by
  unfold center
  fun_prop

/-- Tube covers central fiber. -/
def Covers : Prop := ∀ x, p x = 0 → ∃ a, T.center a = x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Bubble.Tube
