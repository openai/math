module

public import Mathlib
public import OAI.NumberTheory.BirchSwinnertonDyer.FrobeniusData
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Monodromy
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Answer

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrobeniusData

open Abelian Filter Monodromy

variable {K : Type} [Field K] [NumberField K]

def AgreeRoots (F : FrobeniusData K) (V W : Rho (Galois K)) : Prop :=
  ∀ᶠ v in cofinite, V.roots (F.frob v) = W.roots (F.frob v)

/-- Allowed weights: start with representations of pure integral Frobenius spectra,
then allow sums, duals, Tate twists, subquotients. -/
inductive Weighted (F : FrobeniusData K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] : Rho (Galois K) → Prop
  | pure (V : Rho (Galois K)) (w : ℕ)
      (h : ∀ᶠ v in cofinite, PureAt ⊤ (F.q v) w (V.roots (F.frob v))) :
      Weighted F ℓ V
  | prod {V W} : Weighted F ℓ V → Weighted F ℓ W → Weighted F ℓ (V.prod W)
  | dual {V} : Weighted F ℓ V → Weighted F ℓ V.dual
  | twist {V} (i : ℤ) :
      Weighted F ℓ V → Weighted F ℓ (V.twist ((zpowGroupHom i).comp (cyclo K ℓ)))
  | sub {V W : Rho (Galois K)} (f : V.ρ.IntertwiningMap W.ρ) :
      Function.Injective f → Weighted F ℓ W → Weighted F ℓ V
  | quot {V W : Rho (Galois K)} (f : W.ρ.IntertwiningMap V.ρ) :
      Function.Surjective f → Weighted F ℓ W → Weighted F ℓ V

/-- A realization with cofinite E-rationality. -/
structure Realization (F : FrobeniusData K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (E : IntermediateField ℚ ℂ) (V : Rho (Galois K)) : Prop where
  semisimple : V.Semisimple
  weak : Weak ℓ V.char
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ V.ρ.ker
  weighted : Weighted F ℓ V
  finite : FiniteDimensional ℚ E
  rational : ∀ᶠ v in cofinite, Rational E (V.roots (F.frob v))

/-- Compatibility conclusion (applied to the abelian parts). -/
def Match (F : FrobeniusData K) (ℓ ℓ' : Nat.Primes) (E : IntermediateField ℚ ℂ)
    (X Y : Rho (Galois K)) : Prop :=
  ∀ v, F.p v ≠ ℓ → F.p v ≠ ℓ' →
    (F.inertia v ≤ X.ρ.ker ↔ F.inertia v ≤ Y.ρ.ker) ∧
    (F.inertia v ≤ X.ρ.ker →
      X.roots (F.frob v) = Y.roots (F.frob v) ∧ Rational E (X.roots (F.frob v)))

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {E : IntermediateField ℚ ℂ}
  {F : Frame K} {V : Rho (Galois K)}

private theorem toWeighted (h : (ofFrame F).Weighted ℓ V) : Monodromy.Weighted F ℓ V := by
  induction h with
  | pure V w h => exact .pure V w h
  | prod _ _ hv hw => exact .prod hv hw
  | dual _ hv => exact .dual hv
  | twist i _ hv => exact .twist i hv
  | sub f hf _ hw => exact .sub f hf hw
  | quot f hf _ hw => exact .quot f hf hw

private theorem toRealization (h : (ofFrame F).Realization ℓ E V) :
    Monodromy.Realization F ℓ E V :=
  ⟨h.semisimple, h.weak, h.unram, toWeighted h.weighted, h.finite, h.rational⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.FrobeniusData

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

open Abelian

/-- For compatible semisimple realizations, the abelian parts are compatible
and the connected algebraic monodromy groups are isomorphic, with conjugacy
when their defining representations are irreducible. -/
theorem monodromy_independence (K : Type) [Field K] [NumberField K] :
    ∃ F : FrobeniusData K,
    ∀ (ℓ ℓ' : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] [Algebra ℚ_[ℓ'] ℂ] (E : IntermediateField ℚ ℂ),
      -- The abelian part
      (∀ V W : Rho (Galois K),
        F.Realization ℓ E V → F.Realization ℓ' E W → F.AgreeRoots V W →
          F.Match ℓ ℓ' E (ab V) (ab W)) ∧
      -- The connected monodromy group
      (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ ρ' : Galois K →* GL n ℂ),
        F.Realization ℓ E (Rho.ofGL ρ) → F.Realization ℓ' E (Rho.ofGL ρ') →
        F.AgreeRoots (Rho.ofGL ρ) (Rho.ofGL ρ') →
          GroupMatch (group ρ) (group ρ')) := by
  refine ⟨FrobeniusData.ofFrame (canonical K), ?_⟩
  intro ℓ ℓ' _ _ E
  obtain ⟨hab, hgroup⟩ := goal K ℓ ℓ' E
  constructor
  · intro V W hv hw h
    exact hab V W (FrobeniusData.toRealization hv) (FrobeniusData.toRealization hw) h
  · intro n _ _ ρ ρ' hv hw h
    exact hgroup n ρ ρ' (FrobeniusData.toRealization hv) (FrobeniusData.toRealization hw) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy

end
