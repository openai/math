module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Static
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Exp

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Path
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochGood
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochSelmer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.WeightsBridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Cris
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.DResults

/-!
# Period-column counts and crystalline determinants
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury
open Common Hodge P6.SampleSpec Module BSDSpec.Samples BSDSpec.Ports.Treasury

variable (A : AV ℚ) [A.BlochSetup] (p : Nat.Primes)

public lemma low_g : Low atlas (profile A.G.cof) p (Nat.card A.MarkIdx) := by
  rw [Nat.card_eq_fintype_card, ← finrank_eq_card_basis A.basisG]
  exact P5.Libra.low A.G p

public lemma low_c : Low atlas (profile Coeff.tate.gauss) p (Nat.card Unit) := by
  rw [Nat.card_unique, ← Rose.finrank_tangent p]
  have h : Rose.Y.obj.DRWeights 0 1 := Rose.Y_weights.mono (by decide) le_rfl
  obtain ⟨hd,hw⟩ := (MatRep.drWeights_iff ..).mp (h.localRep p)
  exact P5.Libra.low_of Rose.Y.obj p hw ((MatRep.isDR_iff _).mp hd).isDR

lemma rankCris {V : Coeff} (h : V.GoodAt p) :
    finrank ℚ_[p] (Cris (base p) (V.localRep p).V) = Fintype.card V.ι :=
  ((MatRep.isCris_iff _).mp h.isCris).finrank_eq.trans (finrank_fintype_fun_eq_card ℚ_[p])

public lemma crisDet_g {p : Nat.Primes} (good : A.GoodAt (ratPlace p)) :
    CrisDet atlas (profile A.G.cof) p (A.selEuler p) :=
  crisDet _ p _ (rankCris p (AV.G_goodAt good)) (A.delta_good good)

public lemma crisDet_c (hp : p.val ≠ 2) :
    CrisDet atlas (profile Coeff.tate.gauss) p (Rose.euler p) :=
  crisDet _ p _ (rankCris p (Rose.Y_goodAt p hp)) (Rose.det_one_sub_phi p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury
