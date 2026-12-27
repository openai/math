module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Shallow

/-!
# A finite patching stage: hypotheses on the module

There is no continuity or topology in these hypotheses. The group G includes
the finite projective jet at p and formal auxiliary diamond generators.
Actions and intertwining assertions are only required on a designated finite
subgroup H of an ambient additive group V.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

variable (p : Primes) (m : ℕ) (Q : Type*)

/-- Abstract diamond group on Q generators. -/
abbrev Diamonds := Q → Multiplicative (ZMod ((p : ℕ)^m))

abbrev Deck := Jet p m × Diamonds p m Q

variable {p m Q}

/-- A diamond generator. -/
def diamond (p : Primes) (m : ℕ) (q : Q) : Deck p m Q :=
  (1, by classical exact Pi.mulSingle q (Multiplicative.ofAdd 1))

variable {V G I : Type*} [AddCommGroup V]

structure Action [Monoid G] (H : AddSubgroup V) (a : G → AddMonoid.End V) : Prop where
  mem (g) (x) : x ∈ H → a g x ∈ H
  one (x) : x ∈ H → a 1 x = x
  mul (g h) (x) : x ∈ H → a (g*h) x = a g (a h x)

structure Intertwines (H : AddSubgroup V) (a : G → AddMonoid.End V)
    (f : AddMonoid.End V) : Prop where
  mem (x) : x ∈ H → f x ∈ H
  comm (g) (x) : x ∈ H → f (a g x) = a g (f x)

/-- Residual eigenspace. -/
def Fiber (t : I → AddMonoid.End V) (e : I → ZMod p) (x : V) : Prop :=
  (p : ℕ) • x = 0 ∧ ∀ i, t i x = (e i).val • x

def Averaging [Group G] (H : AddSubgroup V) (a : G → AddMonoid.End V) : Prop :=
  ∀ [Fintype G], ∃ r : H →+ H,
    ∀ x : H, ∀ h : ∀ g, a g⁻¹ x ∈ H,
    ∑ g, a g (r ⟨_, h g⟩) = x.val

structure Stage (H : AddSubgroup V) (a : Deck p m Q → AddMonoid.End V)
    (t : I → AddMonoid.End V) (e : I → ZMod p) (b N : ℕ) : Prop where
  action : Action H a
  finite : Finite H
  killed : ∀ x ∈ H, (p : ℕ)^m • x = 0
  averaging : Averaging H a
  lift : ∀ i < m, ∀ x ∈ H, (p : ℕ) • x = 0 → ∃ y ∈ H, (p : ℕ)^i • y = x
  trace (i) : Intertwines H a (t i)
  small : Nat.card {x // x ∈ H ∧ Shallow p a 1 x} ≤ b
  square : ∀ q : Q, ∀ x ∈ H, Fiber t e x →
    ((a (diamond p m q) - 1)^2 : AddMonoid.End V) x = 0
  thin : Nat.card {x // x ∈ H ∧ Fiber t e x ∧ (∀ d, a (1,d) x = x) ∧ Shallow p a (2*N) x}
    < 2^(N*N)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
