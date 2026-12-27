module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.SharpAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.ComparatorInput
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Instance
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TransferAPI
import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight

/-!
# Sharp estimates for abelian varieties

Path with explicit costs.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7

open BSDSpec.Abelian BSDSpec.P7 BSDSpec.Trace
open Filter Common Transfer Sums
open scoped Topology ComplexConjugate ComplexOrder

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : AV K)
  {G : Type} [Group G]

private lemma rate [Fintype G]
    (π : Galois K →* G) (hs : Function.Surjective π)
    (ho : IsOpen (π.ker : Set (Galois K)))
    (b : G → ℂ) (hb : ClassFn b) (N : ℕ) (hN : Budget ⊥ b N)
    (c : FinitePrime K → ℂ) (hi : TraceInput A π b c) :
    Rate (aggregate q c) (1/2) 0 0 (cost K (2 * A.spec.dim) N (1/2)) := by
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let := padicComplex ℓ
  have hc := hi ℓ
  have h := (A.pure_tateRep ℓ).quality
  rw [Nat.cast_one] at h
  have hi : ¬ Active (1/2) := by norm_num [Active, m]
  have hd := h.rate_class_centered π hs ho hb hN (c := fun v ↦ c v.toPrime)
  rw [aggregate_eq]
  rw [head, _root_.ite_eq_right hi] at hd
  simpa [GS.dim_tateRep, A.spec_dim] using hd (by simpa using hc)

open TwistLocal

public theorem sharp_pf : SharpAV := by
  intro K _ _ X hX G _ _ π hs ho b hb N hN
  let := choices K
  constructor
  · intro D hD φ hf c hc
    exact rate hX.av π hs ho b hb N hN c (input_trace hX.av π ho b hb D hD φ hf c hc)
  intro τ h ht D' hD
  obtain ⟨s,p⟩ := exists_packet hX.av h
  rw [(p.twist D').mp hD, TwistLocal.factor]
  exact Log.single_rate (goodQ_q K) p.valid
    (rate hX.av π hs ho b hb N hN _ (p.input h π b ht))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7
