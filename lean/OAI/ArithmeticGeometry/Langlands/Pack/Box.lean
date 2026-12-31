module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Small doubling scalar boxes and growth tests

Inputs to arithmetic transfer tests shared by Papers 7 and 8. Boxes are sparse representatives, not full tiles;
filling them to a transversality tile is up to the geometric user. All
logarithmic sizes are in nats and the field is real or p-adic (dimension one).
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open scoped Pointwise

/-- A raw arithmetic box. `m` is log-size scale (also the coarse depth),
`err` is a slack. See `Box.Valid`. -/
structure Box (K : Type) where
  pts : Finset K
  m : ℝ
  err : ℝ

/-- Set of points. -/
def Box.carrier {K : Type} (B : Box K) : Set K := B.pts

variable {K : Type} [NormedField K]

/-- Log-scale separation at log-depth `prec`. -/
def Sep (prec : ℝ) (s : Set K) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Real.exp (-prec) ≤ dist x y

/-- Coverable at given log-precision and log-size upper bound. -/
def Cover (prec logSize : ℝ) (s : Set K) : Prop :=
  ∃ t : Finset K, t.card ≤ Real.exp logSize ∧
    ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ Real.exp (-prec)

/-- Valid coarse arithmetic box. Includes convenient fixed-order doubling
bound at no extra cost, even without tolerance. -/
structure Box.Valid (B : Box K) : Prop where
  pos : 0 < B.m
  slack : 1 ≤ B.err
  zero : 0 ∈ B.pts
  symm : -B.carrier = B.carrier
  bound : ∀ x ∈ B.pts, ‖x‖ ≤ 1
  size : Real.exp (B.m - B.err) ≤ B.pts.card
  sep : Sep B.m B.carrier
  double : ∃ t : Finset K, t.card ≤ Real.exp (B.m + B.err) ∧
    (64 : ℕ) • B.carrier ⊆ (t : Set K)

/-- Low expansion upper test. Usually D = B.carrier. -/
def Box.Small (B : Box K) (prec extra : ℝ) (a : K) (D : Set K) : Prop :=
  Cover prec (B.m + extra)
    ((8 : ℕ) • B.carrier + ((a * ·) '' (D - D)))

/-- No high-expansion lower witness. -/
def Box.Thin (B : Box K) (prec extra : ℝ) (a : K) (D : Set K) : Prop :=
  ∀ t : Finset K, (t : Set K) ⊆ B.carrier + ((a * ·) '' D) → Sep prec (t : Set K) →
    t.card ≤ Real.exp (B.m + extra)

end OAI.ArithmeticGeometry.Langlands.Pack
