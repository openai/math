module

public import OAI.NumberTheory.Langlands.Calibration.API

/-!
# Abstract gluing theorem with negative tails (statement)

Like the earlier experimental GlueAPI, but using a tail instead
of a fixed shift in the square, and asking that these tails can go
arbitrarily far to the left.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Limits

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A] {S : ActionA C.ac A}

/-- A square with a tail correction. -/
structure Sway (S : ActionA C.ac A) where
  J : End S
  L : End S
  R : End S
  left : Edge J L
  right : Edge J R
  tail : C → C
  susp ⦃X Y⦄ : C.susp X Y → C.susp (tail X) (tail Y)
  triangle (X : C) : ∃ g : L.func.obj X ⊞ R.func.obj X ⟶ X ⊞ tail X,
    C.tri (biprod.lift (left.arrow.app X) (right.arrow.app X)) g

structure Sway.Meets (D : Sway S) (U V : ℕ → C → Prop) (k : ℕ) : Prop where
  joint (X : C) : U k (D.J.func.obj X) ∧ V k (D.J.func.obj X)
  left (X : C) : U k (D.L.func.obj X)
  right (X : C) : V k (D.R.func.obj X)
  tail_left {X} : U 1 X → U 1 (D.tail X)
  tail_right {X} : V 1 X → V 1 (D.tail X)

def Sways (S : ActionA C.ac A) (P : Price C) (U V : ℕ → C → Prop) (k : ℕ) : Prop :=
  ∀ d : ℝ, ∃ D : Sway S, D.Meets U V k ∧
    ∀ a X, P.Low a X → P.Low (a - d) (D.tail X)

class SwayAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  glue {C : TriCat.{0}} {S : ActionA C.ac A} {P : Price C}
      {U V : ℕ → C → Prop} {k N : ℕ} {l r g : C → ℝ} :
    Regular S → Lit S P → P.Complete →
    Sways S P U V k → 2 * (k+1) ≤ N → IsCover P U V N →
    l ∈ dir S P → r ∈ dir S P → Matches U V N l r g → IsCharge g → g ∈ dir S P

end OAI.NumberTheory.Langlands.Calibration
