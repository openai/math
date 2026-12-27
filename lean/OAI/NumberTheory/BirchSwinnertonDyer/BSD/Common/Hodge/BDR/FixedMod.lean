module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.TateVanishing

/-! Invariants modulo any filtration step in B_dR. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

variable {p : Nat.Primes}

lemma fixed_mod_fil (K : Base p) {i : ℤ} {x : BDR p}
    (h : ∀ g, K.iota g • x - x ∈ fil p i) :
    ∃ c : K, x - algebraMap _ _ c ∈ fil p i := by
  exact ⟨_, fixed_extract K h⟩

-- also re-export a fact from PeriodAction
lemma stable_fil (g : Gp p) {i : ℤ} {x : BDR p} (h : x ∈ fil p i) :
    g • x ∈ fil p i := by
  exact smul_mem_fil g h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
