module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.WeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlDefs

/-!
# Truncated evaluations on prefix columns

Use finite slot prefixes of increasing duration, without choosing depth
block decompositions. If evaluations E_j agree with their next truncation
up to exponential decay, each compatible tame column has a unique evaluation,
estimated by E_j up to exponential accuracy. This lets us pass operator
identities from sections to all columns.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

/-- Budget for controlling prefix estimates. -/
abbrev pc (j : ℕ) := ell j

/-- Budget with a prefix index added. -/
abbrev paced {I : Type*} (u : I → ℝ) (x : I × ℕ) := |u x.1| + pc x.2

variable {p : Nat.Primes}

namespace Ops

variable (O : Ops p)

/-- Tame at a point. -/
def Fit {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R) :=
  O.Tame (fun _ : Unit => 0) (fun _ => X)

/-- Exponential decay with depth. -/
def Decay {I : Type*} (u : I → ℝ) (j : I → ℕ) {a b : I → Type}
    [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    (X : ∀ i, Matrix (a i) (b i) O.R) :=
  ∃ δ : ℝ, 0 < δ ∧ O.Weight u (fun i => -(δ * j i)) X

abbrev Fades {a b : ℕ → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]
    (X : ∀ i, Matrix (a i) (b i) O.R) :=
  O.Decay pc id X

end Ops

/-- A prefix tower with evaluations into a fixed target. `s` is its shape,
even when representing the target as a projective summand. -/
structure Port (O : Ops p) (s : Log.Shape) where
  slot : ℕ → Log.Shape
  pi (j) : Matrix (slot j) (slot (j + 1)) O.R
  E (j) : Matrix s (slot j) O.R

namespace Port

variable {O : Ops p} {s : Log.Shape} (P Q : Port O s)

/-- `E` consistent to exponentially good precision. -/
structure Regular : Prop where
  tame : O.Tame pc P.E
  diff : O.Fades (fun j => P.E (j + 1) - P.E j * P.pi j)

/-- Column `x` at a port. -/
structure Column {d : Type} [Finite d] (x : ∀ j, Matrix (P.slot j) d O.R) : Prop where
  tame : O.Tame pc x
  pi (j) : P.pi j * x (j + 1) = x j

/-- Column `x` evaluates to `X`. -/
structure Shows {d : Type} [Finite d] (x : ∀ j, Matrix (P.slot j) d O.R)
    (X : Matrix s d O.R) : Prop extends P.Column x where
  tail : O.Fades (fun j => X - P.E j * x j)

/-- Compatibility of prefix operator `f` with target operator `F`. -/
def Rel (f : ∀ j, Matrix (Q.slot j) (P.slot j) O.R) (F : Matrix s s O.R) : Prop :=
  ∀ ⦃d : Type⦄ [Finite d] {x : ∀ j, Matrix (P.slot j) d O.R} {X : Matrix s d O.R},
    P.Shows x X → Q.Shows (fun j => f j * x j) (F * X)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Port
