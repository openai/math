module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Goal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Places
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps

/-!
Covariant API. Use with realizes_dual.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian

open BSD BSD.Common Filter

variable {ι K : Type} [Finite ι] [Field K] [NumberField K] [Places K]
    (A : ι → GS K) [∀ i, (A i).IsAV] (r : Recipe ι) (d : ℕ)

lemma claims :
    TheoremAt (standard K) (fun i => (A i).spec) r d :=
  theoremAt _ (fun i => (A i).asAVBundle.spec_isAV) r d

def localData : LocalData (standard K) := (claims A r d).1.choose

lemma localData_local (v : FPlace K) :
    Local (fun i => (A i).spec) r d (standard K) v (localData A r d v) :=
  (claims A r d).1.choose_spec v

abbrev factors (τ : Rho (Galois K)) : FPlace K → Multiset ℂ :=
  twisted (localData A r d) τ

variable (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K))
    (h : Realizes (fun i => (A i).spec) r d ℓ V.dual)
include h

lemma global_dual :
    Global (localData A r d) ℓ d V.dual V :=
  (claims A r d).2 _ (localData_local A r d) ℓ _ _ h V.dual_dual

lemma factors_eq (τ : Rho (Galois K)) (ht : τ.Artin)
    (v : FPlace K) (hne : ℓ ≠ v.p) :
    factors A r d τ v = (frobPoly true (V.dual.tprod τ).ρ v).roots :=
  (localData_local A r d v).eq_frob hne h τ ht

lemma factors_triv_eq (v : FPlace K) (hne : ℓ ≠ v.p) :
    factors A r d (.triv _) v = (frobPoly true V.dual.ρ v).roots := by
  obtain ⟨e⟩ := V.dual.tprod_triv
  rw [factors_eq A r d ℓ V h _ Rho.artin_triv v hne, frobPoly_equiv _ e]

lemma factors_triv_eventually :
    ∀ᶠ v : FPlace K in cofinite, factors A r d (.triv _) v = V.roots v.arithFrob := by
  filter_upwards [(global_dual A r d ℓ V h).agrees _ Rho.artin_triv] with v eq
  exact eq.trans (congrFun (Rho.roots_eq_of_char (by ext; simp)) _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
