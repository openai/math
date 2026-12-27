module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GoodAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-! For the abelian-variety entry, support is precisely good reduction
outside the puncture set. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Common P4

variable (A : AV ℚ)

theorem Common.AV.cof_goodAt_iff (p : Nat.Primes) :
    A.cof.GoodAt p ↔ A.GoodAt (ratPlace p) := by
  refine ⟨fun h => ?_, AV.cof_goodAt⟩
  obtain ⟨ℓ,hℓ⟩ := exists_ne p
  rw [A.goodAt_iff_degree]
  have hΔ := A.eulerCompatible.inertia_iff hℓ (A.vpCofIso ℓ)

  have ha : Fintype.card A.cof.ι = 2 * A.dim := by
    change Fintype.card A.cofShape = _
    rw [← Module.finrank_fintype_fun_eq_card ℤ_[ℓ], (A.tateCofEquiv ℓ).finrank_eq, GS.finrank_Tp]
  rw [← ha, ← hΔ, MatRep.ker_toCRep]
  rintro _ ⟨g,hg,rfl⟩
  exact h.unram hℓ hg

theorem P4.Entry.av_iff (S : Set Nat.Primes) :
    Entry S A.toGS.primary ↔ ∀ p ∉ S, A.GoodAt (ratPlace p) := by
  simp only [← A.cof_goodAt_iff]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
