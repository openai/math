module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfPrism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

/-! # Clearance-zero inverse columns for effective letters -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch
variable {R : Realization} {p : Nat.Primes}
variable {I : Type} (S : Sense R p I) (A : Primary) (i : I) (c : ℝ)

lemma globalShoot_basis :
    ((A.obj.matRep p).globalShoot S.n c).map S.per.incl =
      ((S.basis (Wrd.ins (.plus A) i c) i)⁻¹).val := by
  rw [basis_ins, Letter.phaseEt_plus]
  exact MatRep.DRWeights.globalShoot (A.height_spec.localRep p) S.n c

lemma clears_effective_impl :
    (S.basis (Wrd.ins (.plus A) i c))⁻¹.Clears 0 := by
  intro j
  rw [Pi.zero_apply, Pi.inv_apply]
  by_cases h : j = i
  · subst j
    apply Period.Clears.of_map
    rw [pow_zero, one_smul]
    exact S.globalShoot_basis A i c
  · rw [S.unary_basis_ins _ _ _ j h, inv_one, Units.val_one]
    exact Period.Clears.of_map (by rw [Matrix.map_one, pow_zero, one_smul] <;> simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
