module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision
public import Mathlib.Basic.Complex.Basic

/-!
# Hodge–Riemann input

For Paper IX (real Schur indices). We package positivity
on odd primitive cohomology only. Complex-linear cohomology with an
antilinear operator suffices: on Betti cohomology with real Chern
normalization the operator will be the composite of coefficient conjugation
with the Weil operator over ℂ.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

variable {K : Type} [Field K]
variable {R : Type} [Field R]

/-- Primitive for cup product with the degree-two element h. -/
def Primitive (A : GAlg R) (d : ℕ) (h : A 2) {k : ℕ} (x : A k) : Prop :=
  A.cup rfl x (A.pow h (d - k + 1)) = 0

/-- A ratio version avoids having to use a particular trace normalization. -/
def Positive (A : GAlg ℂ) (d : ℕ) (h : A 2)
    {k : ℕ} (hle : k ≤ d) (x y : A k) : Prop :=
  ∃ z : ℂ, (0 : ℝ) < (-1) ^ ((k+1)/2) * z.re ∧
    A.cup (by omega) (A.cup rfl x y) (A.pow h (d-k)) = z • A.pow h d

/-- Picard classes arising from projective embeddings. -/
def IsHyperplane (X : Over (spec K)) (l : Pic X.left) : Prop :=
  ∃ (n : ℕ) (f : X ⟶ proj K n),
    ClosedImm f.left ∧ Pic.pull f.left (projO K n) = l


structure HROperator (T : HTheory K ℂ) where
  op {X} (hx : SP X) (i : ℕ) : T.H X i →ₗ⋆[ℂ] T.H X i
  natural {X Y} (hx : SP X) (hy : SP Y) (f : X ⟶ Y) (i : ℕ) (x : T.H Y i) :
    op hx i (T.pull f i x) = T.pull f i (op hy i x)
  one {X} (hx : SP X) :
    op hx 0 (T.H X).one = (T.H X).one
  cup {X} (hx : SP X) {i j k : ℕ} (e : i+j=k) (x : T.H X i) (y : T.H X j) :
    op hx k ((T.H X).cup e x y) = (T.H X).cup e (op hx i x) (op hx j y)
  c {X} (hx : SP X) (l : Pic X.left) :
    op hx 2 (T.c X l) = T.c X l
  positive {X} (hx : SP X) (hc : ConnectedSpace X.left.Pt)
    {d : ℕ} (hd : dim X.left = d)
    {l : Pic X.left} (hh : IsHyperplane X l)
    {k : ℕ} (hk : Odd k) (hle : k ≤ d) (x : T.H X k)
    (hp : Primitive (T.H X) d (T.c X l) x) (hne : x ≠ 0) :
    Positive (T.H X) d (T.c X l) hle x (op hx k x)

def HR (T : HTheory K ℂ) : Prop := Nonempty (HROperator T)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
