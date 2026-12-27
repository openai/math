module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NTors

/-!
# Residual condition on an elliptic curve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common

namespace TorScope

-- Optional nudge for instance-search transparency around torsion points over ℚ̅.
-- Both algebras definitionally equal.
scoped instance : Algebra ℚ (AlgebraicClosure ℚ) :=
  @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)

end TorScope

/-- Torsion points over the algebraic closure. -/
abbrev Tor {K : Type} [Field K] (E : EC K) (n : ℕ) := ntors (E.pts (AlgebraicClosure K)) n

variable (E E' : EC ℚ)

/-- The p-torsion is isomorphic to the residual representation. -/
def Realizes (p : Nat.Primes) (r : GRep Gℚ (ZMod p)) : Prop :=
  ∃ e : (Fin 2 → ZMod p) ≃+ Tor E p, ∀ (g : Gℚ) v,
    (e ((r g).mulVec v)).val = g • (e v).val

/-- Two curves have Galois-equivariantly isomorphic p-torsion. -/
def Congruent (p : Nat.Primes) : Prop :=
  ∃ e : Tor E p ≃+ Tor E' p, ∀ (g : Gℚ) x y,
    y.val = g • x.val → (e y).val = g • (e x).val

/-- Suitable residual datum at p. -/
def Big (p : Nat.Primes) : Prop :=
  ∃ X : Start p, Realizes E p X.r

variable {E E'} {p : Nat.Primes}

theorem Realizes.congruent {r : GRep Gℚ (ZMod p)} (h : Realizes E p r)
    (he : Congruent E E' p) : Realizes E' p r := by
  obtain ⟨e, he'⟩ := h
  obtain ⟨f, hf⟩ := he
  exact ⟨e.trans f, fun g v => hf g _ _ (he' g v)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
