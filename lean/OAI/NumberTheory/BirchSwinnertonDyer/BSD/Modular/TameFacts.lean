module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameImpl.TameImpl

/-!
# Wild inertia and tame generator inputs
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular


open Filter Topology

variable (q : Nat.Primes)

lemma Wq_le : Wq q ≤ Iq q := by
  exact TameImpl.Wq_le q

lemma Wq_normal : (Wq q).Normal := by
  exact TameImpl.Wq_normal q

lemma Wq_closed : IsClosed (Wq q : Set (Gq q)) := by
  exact TameImpl.Wq_closed q

lemma exists_isTameGen : ∃ τ : Gq q, IsTameGen τ := by
  exact TameImpl.exists_isTameGen q

variable {q}

lemma Fq_conj {σ : Gq q} (hσ : σ ∈ Iq q) :
    (σ ^ q.1)⁻¹ * (Fq q * σ * (Fq q)⁻¹) ∈ Wq q := by
  exact TameImpl.Fq_conj hσ

lemma Wq_tendsto {σ : Gq q} (hσ : σ ∈ Wq q) :
    Tendsto (fun n : ℕ => σ ^ (q.1 ^ n)) atTop (𝓝 1) := by
  exact TameImpl.Wq_tendsto hσ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
