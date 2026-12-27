module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Kummer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Exp

/-!
# Kummer in exponential coordinates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
open P4 Hodge CRep

lemma kummer_bkExp (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)
    (x : Y.boundedOver ℚ_[p]) :
    Y.kummerCofQ p (ratPlace p).prolong.toRingHom x.val =
      bkExp (base p) _ ((Y.cofLieChart p).symm (Y.padicLogOver _ x)) := by
  obtain ⟨z, hz⟩ := H1.mk_surjective (Y.kummerCofZ p (ratPlace p).prolong.toRingHom x.val)
  symm
  rw [kummerCofQ_apply, ← hz, SHom.H1_mk]
  refine (bkExp_eq_iff ..).mpr ?_
  exact Y.cof_hasLog p x _ ((Y.kummerCofZ_eq_mk_iff ..).mp hz.symm)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
