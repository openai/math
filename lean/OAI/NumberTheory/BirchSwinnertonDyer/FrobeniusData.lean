module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian

/-- Labeling (`index` is bijective) and choices of prolongations and
arithmetic Frobenius lifts for every finite prime of `K`.
`q` is the residue cardinality, `p` the underlying rational prime, and
`inertia` the inertia group at the chosen prolongation. -/
structure FrobeniusData (K : Type) [Field K] [NumberField K] where
  V : Type
  index : V ≃ FinitePrime K
  q : V → ℕ
  p : V → Nat.Primes
  prolong (v : V) : Prolong (index v)
  frob : V → Galois K
  inertia : V → Subgroup (Galois K)
  q_eq (v : V) : q v = Abelian.q (index v)
  p_dvd (v : V) : (p v).val ∣ q v
  arithmetic (v : V) : (prolong v).Arithmetic (frob v)
  mem_inertia (v : V) (σ) : σ ∈ inertia v ↔ (prolong v).Inertia σ

def FrobeniusData.ofFrame {K : Type} [Field K] [NumberField K] (F : Frame K) :
    FrobeniusData K where
  V := F.V
  index := F.index
  q := F.q
  p := F.p
  prolong := F.prolong
  frob := F.frob
  inertia := F.inertia
  q_eq := F.q_eq
  p_dvd := F.p_dvd
  arithmetic := F.arithmetic
  mem_inertia := F.mem_inertia

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

end
