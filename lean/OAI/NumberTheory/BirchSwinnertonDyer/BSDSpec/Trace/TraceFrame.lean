module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Places and Frobenius

A framing fixes the routine choices of prolongations and Frobenius elements
for each number field. Throughout: **arithmetic** Frobenius (thus use its
inverse for conventions with geometric Frobenius).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian

/-- Labeling (`index` is bijective) and choices of prolongations and
arithmetic Frobenius lifts for every finite prime of `K`.
`q` is residue cardinality, `p` the underlying rational prime;
`decomp` and `inertia` are decomposition and inertia groups. -/
structure Frame (K : Type) [Field K] [NumberField K] where
  V : Type
  index : V ≃ FinitePrime K
  q : V → ℕ
  p : V → Nat.Primes
  prolong (v : V) : Prolong (index v)
  frob : V → Galois K
  decomp : V → Subgroup (Galois K)
  inertia : V → Subgroup (Galois K)
  q_eq (v : V) : q v = Abelian.q (index v)
  p_dvd (v : V) : (p v).val ∣ q v
  arithmetic (v : V) : (prolong v).Arithmetic (frob v)
  mem_decomp (v : V) (σ) : σ ∈ decomp v ↔ (prolong v).Decomposition σ
  mem_inertia (v : V) (σ) : σ ∈ inertia v ↔ (prolong v).Inertia σ

abbrev Framing := (K : Type) → [Field K] → [NumberField K] → Frame K

/-- ℓ-adic cyclotomic character with scalars extended to ℂ. -/
def cyclo (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Galois K →* ℂ :=
  let χ := (cyclotomicCharacter (AlgebraicClosure K) ℓ.val).comp
    (MulSemiringAction.toRingAut (Galois K) (AlgebraicClosure K))
  let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  i.toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp χ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
