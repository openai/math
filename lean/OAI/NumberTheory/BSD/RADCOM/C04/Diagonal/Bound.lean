module
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.BoxDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

namespace DiagBound
variable {α : Type*}

/-- A test rectangle. -/
structure Test (α : Type*) where
  h : ℝ
  g : α
  y : ℝ
  z : ℝ

/-- Allowed age suffix, depth threshold, and weights of anchor labels. -/
structure Valid (B : Box) (a c u t : ℝ) (s : Finset α) (d : α → ℝ) : Prop where
  h_pos : 0 < B.h
  u_nonneg : 0 ≤ u
  u_le : u ≤ B.h
  t_nonneg : 0 ≤ t
  d_nonneg : ∀ i ∈ s, 0 ≤ d i
  sum_le : ∑ i ∈ s, d i ≤ B.nuHi * a + c

/-- Allowed rectangles. -/
structure Allowed (B : Box) (depth : ℝ → Prop) (u t : ℝ)
    (s : Finset α) (d : α → ℝ) (r : Test α) : Prop where
  h_nonneg : 0 ≤ r.h
  h_le : r.h ≤ B.h
  y_nonneg : 0 ≤ r.y
  z_nonneg : 0 ≤ r.z
  depth_ok : depth r.y
  small : B.nuLo * (r.h - u + r.y) + r.z ≤ t ∨
    (r.g ∈ s ∧ B.nuLo * r.y ≤ t + d r.g ∧ r.z ≤ d r.g)

/-- Integrated positive part `(t - b v)₊` for `0 < v < h-u`, for
`b = B.nuLo` and `t ≥ 0`. -/
def area (B : Box) (u t : ℝ) : ℝ :=
  (t^2 - (max (t - B.nuLo * (B.h - u)) 0)^2) / (2 * B.nuLo)

/-- The bound on relative codimension. -/
def frac (B : Box) (a c u t : ℝ) (s : Finset α) (d : α → ℝ) : ℝ :=
  (u + ((B.h - u) * (∑ i ∈ s, (t + d i) * d i) +
    area B u t * (B.nuHi * a + c - ∑ i ∈ s, d i)) / (B.nuLo * a * c)) / B.h

end DiagBound

open DiagBound

/-- The diagonal bound (`rank`: primal rank). -/
def DiagBound {L : Type*} [LE L] {α : Type*}
    (B : Box) (a c : ℝ) (depth : ℝ → Prop)
    (rank : L → ℝ) (top : L)
    (pref : ℝ → L) (rect : ℝ → α → ℝ → ℝ → L) : Prop :=
  ∀ ⦃u t : ℝ⦄ ⦃s : Finset α⦄ ⦃d : α → ℝ⦄, Valid B a c u t s d →
  ∀ ⦃tests : Finset (Test α)⦄, (∀ r ∈ tests, Allowed B depth u t s d r) →
  ∃ x ≤ top, x ≤ pref u ∧ (∀ r ∈ tests, x ≤ rect r.h r.g r.y r.z) ∧
    rank top - rank x ≤ rank top * frac B a c u t s d

end OAI.NumberTheory.BSD.RADCOM
