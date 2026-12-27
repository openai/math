module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BKTate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.D

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodAction

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes} (K : Base p)

lemma Base.cyc_iota (g : GalAbs K) : cyc ℚ_[p] p (K.iota g) = cyc K p g :=
  cyc_restrict p _ _ K.clos.toRingEquiv.toRingHom (K.iota_apply g)

lemma BDR.iota_smul_t (g : GalAbs K) (n : ℤ) :
    K.iota g • (BDR.t p ^ n) = tateChar K p ℚ_[p] n g • (BDR.t p ^ n) := by
  rw [smul_t_zpow, chiQp_zpow, K.cyc_iota, tateChar_apply]

variable (p) in
lemma BDR.t_power_cris (n : ℤ) : t p ^ n ∈ cris p := by
  exact t_zpow_mem_cris p n

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
