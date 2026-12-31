module

public import OAI.NumberTheory.Langlands.BlochKato.Square.StationSweep

/-!
# Exact pair test sufficient for the sweep inequality

The pass relation can include support requirements. For any two apart
natural families we want such a test passing the pair up to small discard,
output bounded by their meet. We can then test generated subfamilies:
the movement property takes shifted seed pairs to the desired target,
and the merge properties allow joins in each input with discard.
The length axiom here is only for the exact test.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

variable {B : Bouquet}

/-- Test after narrowing with arbitrarily small loss at both widths. -/
def Nearly (u v : Width) (P : B.Crown → B.Crown → Prop) (x y : B.Crown) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s t, s ≤ x ∧ t ≤ y ∧ P s t ∧
    gap (x u) (s u) < ε ∧ gap (y v) (t v) < ε

structure PairSweep (C : Canopy) where
  /-- A two-input test, target comes first. -/
  pass (u v : Width) (target x y : C.Crown) : Prop
  merge {u v z x y s t} (h : pass u v z x y) (k : pass u v z s t) :
    pass u v z (x ⊔ s) (y ⊓ t) ∧ pass u v z (x ⊓ s) (y ⊔ t)
  mask_pass {u v z x y} (h : pass u v z x y) (U V : Set Width) (Z : C.Crown)
      (le : u ∈ U → v ∈ V → z (u+v) ≤ Z (u+v)) :
    pass u v Z (mask U x) (mask V y)
  move {u v z x y} (h : pass u v z x y) (p q) (Z)
      (le : C.shift (p+q) z ≤ Z) :
    pass (u + C.wt p) (v + C.wt q) Z (C.shift p x) (C.shift q y)
  count {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
      (z : C.Crown) (x s t : ℕ → C.Crown) (hx : Monotone x)
      (hs : ∀ k, s k ≤ x (k+1))
      (h : ∀ k, pass (fun _ => p) (fun _ => q) z (s k) (t k)) :
    ∑ k ∈ Finset.range n,
      (diagonalLen p (s k) - diagonalLen p (x k)) * diagonalLen q (t k) ≤
      diagonalLen (p+q) z * q ^ 2

/-- A sweep available for a pair, passing it up to discard at all widths. -/
def Sweeps {C : Canopy} (T : PairSweep C) (x y : C.Crown) : Prop :=
  ∀ u v, Nearly u v (T.pass u v (x ⊓ y)) x y

end OAI.NumberTheory.Langlands.BlochKato.Square
