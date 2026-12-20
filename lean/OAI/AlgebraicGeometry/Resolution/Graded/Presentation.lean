module

public import Mathlib.Data.Set.Card
public import OAI.AlgebraicGeometry.Resolution.Graded.Cox.Frame
public import OAI.AlgebraicGeometry.Resolution.Graded.LaurentMonomial
public import OAI.AlgebraicGeometry.Resolution.Graded.MarkedAlgebra.Basic
public import OAI.RingTheory.Dimension.TranscendenceDegree
import Mathlib.Algebra.Algebra.Rat

/-!
# Scalar and componentwise degree bounds for Cartier expansions

A presentation is a homogeneous generating tuple with distinguished algebra and boundary
generators. A Cox frame assigns an integral character to each generator and a radius
vector to each valuation. Pairing characters with radii bounds the values of the generators.

Each generator has a Laurent expansion in the tuple. Outside a set of size at most the
transcendence degree, the exponents are divisible by the characteristic. Refining the
frame turns scalar bounds for these expansions into componentwise degree bounds on the
support of the radii.
-/

open OAI.RingTheory OAI.RingTheory.Dimension

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.Resolution.Graded

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A homogeneous generating tuple with designated base and marked entries. -/
structure Presentation (s : MarkedAlgebra k K) where
  Index : Type u
  [finite : Fintype Index]
  coord : Index → K
  coord_ne_zero (j : Index) : coord j ≠ 0
  coord_mem (j : Index) : coord j ∈ s.A
  coord_homogeneous (j : Index) : s.weight.Homogeneous (coord j)
  base : Set Index
  mark : Set Index
  image_base : coord '' base = s.generators
  image_mark : coord '' mark = s.mark

namespace Presentation

attribute [instance] finite

variable {s : MarkedAlgebra k K} (P : Presentation s)

/-- Coordinate values. -/
noncomputable def value (x : s.CenteredValuation) (j : P.Index) : ValueField :=
  x.valuation.value (P.coord j)

/-- Characters and radii. -/
abbrev Frame (T : Type u) := Cox.Frame s.CenteredValuation P.Index ValueField T

variable {T : Type u} [Fintype T]

/-- Conditions relating the frame to the grading and the boundary. The algebra
generators have degree zero. The marked generators all have one degree, and at
each valuation at least one attains its weight. -/
structure Compatible (F : P.Frame T) : Prop where
  bounds : F.Bounds P.value
  base_zero : ∀ j ∈ P.base, F.degree j = 0
  marked : ∃ b ≤ 0, ∀ j ∈ P.mark, F.degree j = b
  exists_active : ∀ x, ∃ j ∈ P.mark, P.value x j = F.weight x j
  outside : ∀ x, x.depth = 0 → F.radius x = 0

/-- At `x`, each coordinate `j` can be expressed as a Laurent polynomial. Exponents must be

* nonnegative at inactive coordinates,
* divisible by the characteristic off a fixed index set `Y`,
* subject to a predicate `p j`.
-/
def CartierExpansion (F : P.Frame T) (x : s.CenteredValuation)
    (p : P.Index → (P.Index → ℤ) → Prop) : Prop :=
  ∃ Y : Set P.Index, Y.ncard ≤ (enatTrdeg k K).toNat ∧
    ∀ j, P.coord j ∈ Submodule.span k (laurentMonomial P.coord '' {a |
      (∀ i, P.value x i ≠ F.weight x i → 0 ≤ a i) ∧
      (∀ i ∉ Y, (ringChar k : ℤ) ∣ a i) ∧ p j a})

/-- Uniform scalar weight bounds on the exponents in a finite set of Cartier expansions. -/
def ScalarBounds (F : P.Frame T) : Prop :=
  ∃ D : Set (P.Index → ℤ), D.Finite ∧ ∀ x, P.CartierExpansion F x
    (fun j a => a ∈ D ∧ Cox.dot a (F.weight x) ≤ F.weight x j)

/-- Componentwise degree bounds on the support of each radius vector. -/
def VectorBounds (F : P.Frame T) : Prop :=
  ∀ x, P.CartierExpansion F x (fun j a => ∀ t, F.radius x t ≠ 0 →
    Cox.dot a F.degree t ≤ F.degree j t)

/-- Some compatible frame has anchors and uniform scalar bounds. -/
def AdmitsAnchoredFrame : Prop :=
  ∃ (T : Type u) (_ : Fintype T) (F : P.Frame T),
    P.Compatible F ∧ P.ScalarBounds F ∧ F.Anchored P.value

lemma mark_nonempty : P.mark.Nonempty := by
  rw [← Set.image_nonempty (f := P.coord), P.image_mark]
  exact s.mark_nonempty

lemma mark_mem {j : P.Index} (h : j ∈ P.mark) : P.coord j ∈ s.mark := by
  change P.coord j ∈ (s.mark : Set K)
  rw [← P.image_mark]
  exact ⟨j, h, rfl⟩

lemma exists_mark {f : K} (h : f ∈ s.mark) : ∃ j ∈ P.mark, P.coord j = f := by
  change f ∈ P.coord '' P.mark
  rw [P.image_mark]
  exact h

variable {P} {F : P.Frame T}

lemma Compatible.weight_mark (h : P.Compatible F) (x : s.CenteredValuation) {j : P.Index}
    (hj : j ∈ P.mark) :
    F.weight x j = -x.depth := by
  obtain ⟨b, -, hb⟩ := h.marked
  have hw {i : P.Index} (hi : i ∈ P.mark) : F.weight x i = F.weight x j := by
    change Cox.dot (F.degree i) (F.radius x) = Cox.dot (F.degree j) (F.radius x)
    rw [hb i hi, hb j hj]
  apply le_antisymm
  · obtain ⟨i, hi, eq⟩ := h.exists_active x
    rw [← hw hi, ← eq]
    exact x.le_neg_depth (P.mark_mem hi)
  · obtain ⟨f, hf, eq⟩ := x.exists_eq_neg_depth
    obtain ⟨i, hi, rfl⟩ := P.exists_mark hf
    rw [← hw hi, ← eq]
    exact h.bounds.le_weight x i

lemma Compatible.radius_eq_zero_iff (h : P.Compatible F) (x : s.CenteredValuation) :
    F.radius x = 0 ↔ x.depth = 0 := by
  refine ⟨fun hx => ?_, h.outside x⟩
  obtain ⟨j, hj⟩ := P.mark_nonempty
  rw [← neg_eq_zero, ← h.weight_mark x hj]
  change Cox.dot (F.degree j) (F.radius x) = 0
  rw [hx, Cox.dot_zero]

end Presentation

end OAI.AlgebraicGeometry.Resolution.Graded
