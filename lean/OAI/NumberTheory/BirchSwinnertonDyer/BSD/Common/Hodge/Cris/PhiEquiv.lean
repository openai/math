module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DiscPhi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DRegular

/-!
# Frobenius automorphism of crystalline periods
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes} (K : Base p) (V : CRep ℚ_[p] (GalAbs K))
  [Module.Finite ℚ_[p] V]

namespace Cris

lemma bijective_phi : Function.Bijective (phi K V) := by
  exact bijective_phi_of_finite K V D.padicFinite

def phiEquiv : Cris K V ≃ₗ[ℚ_[p]] Cris K V :=
  LinearEquiv.ofBijective (phi K V) (bijective_phi K V)

lemma phiEquiv_apply (v : Cris K V) : phiEquiv K V v = phi K V v := rfl

lemma phiEquiv_zpow_succ (j : ℤ) (v : Cris K V) :
    (phiEquiv K V ^ (1+j)) v = phi K V ((phiEquiv K V ^ j) v) := by
  rw [zpow_add, zpow_one]; rfl

open CategoryTheory in
lemma phiEquiv_zpow_map {V W : CRep ℚ_[p] (GalAbs K)}
    [Module.Finite ℚ_[p] V] [Module.Finite ℚ_[p] W]
    (f : V ⟶ W) (j : ℤ) (v : Cris K V) :
    (phiEquiv K W ^ j) (map K f v) = map K f ((phiEquiv K V ^ j) v) := by
  induction j using int_induction with
  | h => rw [zpow_zero, zpow_zero]; rfl
  | hs j =>
    rw [add_comm, phiEquiv_zpow_succ, phiEquiv_zpow_succ, ← phi_map,
      (bijective_phi K W).injective.eq_iff]

end Cris
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
