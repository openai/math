module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B.Expr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mini
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Mode

/-!
# The finite patching criterion: input/output
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)


variable {p : Primes} (X : Start p) (S Q : Finset Primes) (m : ℕ)

/-- Auxiliary primes. We always ask congruence modulo p as well as p^m. -/
structure TW : Prop where
  disjoint : Disjoint S Q
  dvd (q) : q ∈ Q → p.val^m ∣ q.val - 1
  mod_p (q) : q ∈ Q → (q.val : ZMod p) = 1
  regular (q) : q ∈ Q → (X.r.tr (Frob q))^2 ≠ 4

variable (c : (q : Primes) → Mode p q)

/-- An allowed support point. -/
structure Point (ρ : GRep Gℚ (Cp p)) : Prop where
  lift : X.Lift ρ
  finite : Module.Finite ℤ_[p] (Algebra.adjoin ℤ_[p] (Set.range ρ.tr))
  unram (q) : q ∉ S → q ∉ Q → ρ.UnramAt q
  allows (q) : q ∈ S → q ≠ p → (c q).Allows (ρ.loc q)

section

variable {V : Type} [AddCommGroup V] [Module ℤ_[p] V]

/-- A lit piece of H, via operator f, supported on finitely many points. -/
def Lit (H : AddSubgroup V) (a : Deck p m Q → AddMonoid.End V)
    (t : Gℚ → AddMonoid.End V) (d : ℕ) : Prop :=
  ∃ f : AddMonoid.End V, Intertwines H a f ∧ Intertwines H t f ∧
    (∃ x ∈ H, Shallow p a d x ∧ f x ≠ 0) ∧
    ∃ Z : Finset (GRep Gℚ (Cp p)), (∀ ρ ∈ Z, Point X S Q c ρ) ∧
      ∀ u : Expr p Gℚ, (∀ ρ ∈ Z, u.eval ρ.tr = 0) →
        ∀ x ∈ H, u.op t (f x) = 0

/-- Outputs, local (synthetic global eigenvalues) and global. -/
structure Output (H : AddSubgroup V) (a : Deck p m Q → AddMonoid.End V)
    (t : Gℚ → AddMonoid.End V) (r n : ℕ) : Prop where
  synthetic (y : (q : Primes) → GRep (Gq q) ℤ_[p]) :
    (∀ q ∈ S, LocalRestore (X.r.loc q) (y q)) →
    (∀ q ∈ S, q ≠ p → (c q).Allows (y q)) →
    ∃ x ∈ H, Shallow p a n x ∧ addOrderOf x = p.val^r ∧
      ∃ ρ : GRep Gℚ (Mini p r), X.MiniLift ρ ∧ Mini.Eigen t ρ x ∧
        ∀ q ∈ S, Mini.Fits ρ (y q)
  restore (ρ : GRep Gℚ ℤ_[p]) :
    X.Restore ρ →
    (∀ q ∉ S, ρ.UnramAt q) →
    (∀ q ∈ S, q ≠ p → (c q).Allows (ρ.loc q)) →
    ∃ x ∈ H, Shallow p a n x ∧ addOrderOf x = p.val^r ∧
      ∀ g, t g x = ρ.tr g • x

end


/-- Filling lit modes at any requested length, up to a linear penalty. -/
def Fills (cost : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℤ_[p] V]
    {H : AddSubgroup V} {a : Deck p m Q → AddMonoid.End V}
    {t : Gℚ → AddMonoid.End V}
    {b N d : ℕ} {c : (q : Primes) → Mode p q},
  Stage H a t X.r.tr b N →
  (∀ q ∈ S, q ≠ p → (c q).Valid (X.r.loc q)) →
  Lit X S Q m c H a t d →
  ∀ r, 0 < r → cost b N d * r ≤ m →
    Output X S Q m c H a t r (cost b N d * r)

/-- The patch theorem's conclusion. -/
def Patches : Prop :=
  ∃ (q : ℕ) (cost : ℕ → ℕ → ℕ → ℕ), (∀ b N d, 0 < cost b N d) ∧
    ∀ (m : ℕ) (avoid : Finset Primes), ∃ Q : Finset Primes, Q.card = q ∧
      Disjoint avoid Q ∧ TW X S Q m ∧ Fills X S Q m cost

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
