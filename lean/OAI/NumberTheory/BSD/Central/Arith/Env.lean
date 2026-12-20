module

public import OAI.NumberTheory.BSD.Central.Arith.Defs
public import OAI.NumberTheory.BSD.C04.PlaceEnv

/-!
# The place environment of an arithmetic system
-/

@[expose] public section
noncomputable section

open Filter

namespace OAI.NumberTheory.BSD.ArithSys

variable (S : BSD.ArithSys)

/-- Rational places at a cofinite set of (good) primes. -/
abbrev env (pr : Set Nat.Primes) [Fact (pr ∈ cofinite)] : PlaceEnv S.A pr where
  place p := S.place p.val
  wt_one _ := S.n_place _
  coprime h := S.coprime_place (Subtype.val_injective.ne h)
  cofinite := Fact.out

variable {pr pr' : Set Nat.Primes} [Fact (pr ∈ cofinite)] [Fact (pr' ∈ cofinite)]

theorem env_place (p : pr) :
    (S.env pr).place p = S.place p.val := rfl

theorem env_restrict (h : pr' ⊆ pr) :
    (S.env pr).restrict h Fact.out = S.env pr' := rfl

end OAI.NumberTheory.BSD.ArithSys
