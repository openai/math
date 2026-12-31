module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.PageOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet

/-!
# Nonarchimedean witnesses
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Sheet

open Filter Blk
open scoped Ac Classical

variable {F : Type} [Field F] (S : Sheet F)
  {B : Type} {s : Assay F B} {p : B → ℕ+} {A D E A' D' : Row s.C}
  {R R' T T' C C' : Type}

/-- Scalar cost on nonzero entries. -/
def log (K : ℕ+) (x : F) : ℝ := S.scale K * Real.log (S.abs K x)

/-- Score rule for center matrix. -/
def Budget (K : ℕ+) (u : C → ℝ) (v : C' → ℝ) (M : Matrix C' C F) (d : ℝ) : Prop :=
  ∀ i j, M i j ≠ 0 → S.log K (M i j) + u j ≤ v i + d

/-- A column witness, with an allowed slack.
`M` maps row-tape pairs forward (typically a `lane` matrix). -/
def Cols [Fintype R] [Fintype T] [Fintype C']
    (K : ℕ+) (X : Tri F R T C) (Y : Tri F R' T' C')
    (M : Matrix (R' × T') (R × T) F) (d : ℝ) : Prop :=
  ∃ N : Matrix C' C F, M * X.mat = Y.mat * N ∧ S.Budget K X.score Y.score N d

/-- Arrow witness, with vanishing slack. -/
def Witness (x : s.Page p A) (f : Mor A.obj D.obj) (y : s.Page p D) : Prop :=
  ∃ a : A.Same D, ∀ ε : ℝ, 0 < ε → ∀ᶠ K in S.U,
    S.Cols K (x.tri K) (y.tri K) (lane (Assay.tapeCast p a) (s.ev f K)) ε

/-- Witness relation on page charts. -/
def rel (s : Assay F B) (p : B → ℕ+) : (s.charts p).Rel where
  holds := S.Witness

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
