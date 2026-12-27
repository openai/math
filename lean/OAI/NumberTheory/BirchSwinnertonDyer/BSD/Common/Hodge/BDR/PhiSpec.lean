module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodRings

/-!
# Frobenius specification

We work in B_dR, so it's convenient to extend Frobenius as an arbitrary
ℚ_p-linear function off B_st. Also provide restrictions back to period
rings of interest.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR

structure IsPhi (p : Nat.Primes) (F : BDR p →ₗ[ℚ_[p]] BDR p) : Prop where
  map_one : F 1 = 1
  map_mul {x y} : x ∈ st p → y ∈ st p → F (x*y) = F x * F y
  map_smul (g : Gp p) {x} : x ∈ st p → F (g • x) = g • F x
  mem_acris {x} : x ∈ acris p → F x ∈ acris p
  mem_crisPlus {x} : x ∈ crisPlus p → F x ∈ crisPlus p
  mem_cris {x} : x ∈ cris p → F x ∈ cris p
  mem_st {x} : x ∈ st p → F x ∈ st p
  map_ainf (x : AInf p) : F (algebraMap _ _ x) = algebraMap _ _ (AInf.phi x)
  map_t : F (t p) = (p : BDR p) * t p
  map_lambda : F (lambda p) = (p : BDR p) * lambda p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.BDR
