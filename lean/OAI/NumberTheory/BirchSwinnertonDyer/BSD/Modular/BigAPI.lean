module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Big

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Frame

/-!
# Existence of a normalized residual representation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common

theorem exists_realizes (E : EC ℚ) (p : Nat.Primes) (hp : 2 < p.val) :
    ∃ r, Realizes E p r ∧ r.Cyclo p ∧ r qbarConj = signMat _ := by
    obtain ⟨ρ,h,hc⟩ := exists_framed E p
    exact ⟨ρ.extend (ZMod p), h.realizes, h.cyclo.extend _, by
      rw [GRep.extend_apply, hc hp, signMat_map]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
