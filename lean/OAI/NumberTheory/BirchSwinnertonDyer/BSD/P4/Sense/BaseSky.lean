module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BaseAccessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Fusion

/-! Window compatibility through the base iso. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem base_hom : S.base.hom = (S.fixed 1 0).back0 S.clears_base_inv () := by
  rw [← cancel_mono S.base.inv, Iso.hom_inv_id, S.base_inv, Splice.back0_out0, ite_eq_left rfl]

theorem respects_base_inv : (S.sliceSky 1 0).Respects S.scalar (Sat.ofNat S.base.inv) := by
  rw [S.base_inv, Splice.out0, Sat.ofNat_nat]
  exact ((S.fixed 1 0).respects_out _ _ _).relax _

theorem respects_base : S.scalar.Respects (S.sliceSky 1 0) (Sat.ofNat S.base.hom) := by
  rw [S.base_hom, Splice.back0, Sat.ofNat_nat]
  exact ((S.fixed 1 0).respects_back _ _ _).relax _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
