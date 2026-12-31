module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.PowerTrace
public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Algebra.Group.Conj

/-!
# Abstract moment method setup

The group will be an arithmetic path group on a punctured affine
line. A multiset of Frobenii is given at each positive degree.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

set_option autoImplicit false
open NumberTheory.Langlands.Extensions.Multiset (powerSum)

structure Scene (G : Type*) [Group G] where
  q : ℝ
  pos : 0 < q
  obs : ℕ → Multiset G
  card (n : ℕ) : 0 < n → (obs n).card ≤ q ^ n
  powers (n m : ℕ) : 0 < n → 0 < m → ∀ g ∈ obs n, ∃ h ∈ obs (n*m), IsConj (g^m) h

namespace Scene

open NumberTheory.Langlands

variable {k : Type} [Field k] {G : Type*} [Group G] (s : Scene G) (ι : k →+* ℂ)

/-- A Frobenius, including conjugates. -/
structure Mark where
  n : ℕ
  pos : 0 < n
  g : G
  conjugate : ∃ h ∈ s.obs n, IsConj g h

/-- Stalk trace sum. -/
def Lef (X : FRep k G) (n : ℕ) : ℂ :=
  ((s.obs n).map (fun g => ι (X.char g))).sum

def square (X : FRep k G) (n : ℕ) : ℝ :=
  ((s.obs n).map (fun g => ‖ι (X.char g)‖^2)).sum

def RealTrace (X : FRep k G) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ g ∈ s.obs n, (ι (X.char g)).im = 0


def Functional (X : FRep k G) (b : k) : Prop :=
  ∃ f : X →ₗ[k] k, f ≠ 0 ∧ ∀ (x : s.Mark) v, f (X.ρ x.g v) = b ^ x.n * f v

/-- Trace formula and degree-two functional. -/
def Valid [TopologicalSpace k] [TopologicalSpace G] : Prop :=
  ∀ X : FRep k G, X.IsContinuous →
    ∃ t u : Multiset ℂ,
      (∀ n : ℕ, 0 < n → s.Lef ι X n = powerSum u n - powerSum t n) ∧
      (∀ α ∈ u, ∃ b : k, α = s.q * ι b ∧ s.Functional X b)

/-- Target lemma, to be proved by the moment method. -/
def Parseval [TopologicalSpace k] [TopologicalSpace G] : Prop :=
  ∀ X V : FRep k G, X.Embeds V → V.IsContinuous → s.RealTrace ι V →
    ∀ B C : ℝ, 0 ≤ B →
      (∀ n : ℕ, 0 < n → s.square ι X n ≤ C * (s.q * B^2)^n) →
        ∀ n : ℕ, 0 < n → ∀ g ∈ s.obs n, ∀ a ∈ X.roots g, ‖ι a‖ ≤ B ^ n

end Scene

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
