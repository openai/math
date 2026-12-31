module

public import OAI.NumberTheory.Langlands.RepeatGate
public import Mathlib.Analysis.InnerProductSpace.Basic
public import OAI.Probability.Langlands.NormalCall

/-! # Finite-board landscape certificates -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands Probability.Langlands


/-- A slot of bits. -/
abbrev Letter (n : ℕ) := Fin (4 ^ n) → Bool

/-- A board with one slot per index. -/
abbrev Word (n : ℕ) (I : Type) := I → Letter n

variable {n : ℕ} {I : Type} [Finite I]

/-- Move the slots according to a permutation. -/
def move (n : ℕ) (σ : Equiv.Perm I) : MatIso (Word n I) (Word n I) :=
  .ofEquiv (Equiv.arrowCongr σ (Equiv.refl _))

/-- Rational gate on the active slots only.
The matrix acts at fixed inactive labels and does not depend on those labels. -/
structure Local (active : I → Prop) (g : MatIso (Word n I) (Word n I)) : Prop where
  zero : ∀ (a b : Word n I) (i), ¬active i → a i ≠ b i → g.mat a b = 0
  same : ∀ (a b a' b' : Word n I), (∀ i, active i → a i = a' i ∧ b i = b' i) →
    (∀ i, ¬active i → a i = b i ∧ a' i = b' i) → g.mat a b = g.mat a' b'

variable {E : Type} [NormedAddCommGroup E]

def travel (y : I → E) (σ : Equiv.Perm I) : ℝ :=
  √(∑ᶠ i, ‖y i - y (σ i)‖ ^ 2)

/-- A simultaneous swap of k positive copies between two distinct colors. -/
structure Swaps (y : I → E) (σ : Equiv.Perm I) (k : ℕ) (a b : E) : Prop where
  invol : Function.Involutive σ
  ne : a ≠ b
  pairs : ∀ i, σ i ≠ i → y i = a ∧ y (σ i) = b ∨ y i = b ∧ y (σ i) = a
  count : Nat.card {i // σ i ≠ i ∧ y i = a} = k
  pos : 0 < k

structure Ruler (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  C : ℝ
  cp : 0 < C
  s : ℕ → E → ℝ
  lower (v : E) : ‖v‖ ≤ C * s 1 v
  upper (v : E) : s 1 v ≤ C * ‖v‖
  smul (k : ℕ) (v : E) (t : ℝ) : 0 < t → s k (t • v) = t * s k v
  quad (k : ℕ) (v : E) : s (4*k) v = 2 * s k v

variable [NormedSpace ℝ E] {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]

/-- Requested moves for a certificate point.
`h` scales the whole certificate. -/
structure Cert (S : LMS C)
    (r : Ruler E) (y : I → E) (ε : ℝ)
    (G : Finset (MatIso (Word n I) (Word n I))) (h : ℝ)
    (A : Row C) (x : S (A.reps (Word n I))) : Prop where
  blank (g : MatIso (Word n I) (Word n I)) :
    Local (fun i ↦ y i = 0) g → S.gate g x = x

  gate : ∀ g ∈ G, (∃ a, Local (fun i ↦ y i = a) g) → dist x (S.gate g x) ≤ ε * h
  dist_le (σ : Equiv.Perm I) :
    dist x (S.gate (move n σ) x) / h ≤ r.C * travel y σ + ε
  gaussian (σ : Equiv.Perm I) (hσ : Function.Involutive σ) (t : ℝ) (ht : 0 ≤ t) :
    |gap (S.gate (move n σ) x) (shift x (t*h)) / h -
      normalCall (dist x (S.gate (move n σ) x) / h) t| ≤ ε
  swaps (σ : Equiv.Perm I) (k : ℕ) (a b : E) (hσ : Swaps y σ k a b) :
    |dist x (S.gate (move n σ) x) / h - r.s k (b - a)| ≤ ε

def Certified (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LMS C) : Prop :=
  ∃ r : Ruler E, ∀ (i : Finset ℕ) (y : i → E) (ε : ℝ), 0 < ε → ∀ q : ℕ,
    ∀ᶠ n in atTop, ∀ G : Finset (MatIso (Word n i) (Word n i)), G.card ≤ q →
      ∀ h : ℝ, 0 < h → ∃ (A : Row C) (x : S (A.reps (Word n i))),
        A.dim = 1 ∧ Cert S r y ε G h A x

end OAI.ArithmeticGeometry.Langlands.LAND
