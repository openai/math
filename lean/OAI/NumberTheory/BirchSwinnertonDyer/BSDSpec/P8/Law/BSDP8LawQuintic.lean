module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.StatementsP8LawQuintic
public import OAI.NumberTheory.BirchSwinnertonDyer.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.CrossPolar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Generators

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MWBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.QuinticLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Residual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Eleven.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LiftFile.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Tamagawa

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law

open BSD.P8 BSD.P8.Law BSD.Common BSD.P6.Three89

public theorem quintic {P : Biext F1.toGS F1.toGS} (h : EC.Seal F1 P)
    (hr : F1.rank = 1) (hx : IsMWBasis (fun _ : Fin 1 => R)) (hs : Nat.card F1.Sha = 1) :
    Quintic F1.toGS.spec P.spec R := by
  have hd := F1.spec_dim.trans F1.dim_eq_one
  have hy : Hypotheses F1.spec five P.spec := by
    refine ⟨F1.spec_isAV, hd.symm ▸ Nat.zero_lt_one,
      autoDual_spec.mpr ⟨h.dual,h.symmetric⟩, ⟨2,rfl⟩,
      (F1.spec_componentUnit_iff _).mpr ⟨1,by decide,kills _⟩,
      (shaClean_spec ..).mpr ?_,
      fullImage_of_isometries (by rw [F1.dim_eq_one]; decide) h.dual h.symmetric
        (fun L _ => Key.surj_F1_five L)⟩
    have := (Nat.card_eq_one_iff_unique.mp hs).1
    exact fun _ _ => Subsingleton.elim ..
  refine quinticLaw hd hr R hx hy (conclusions_ec _ hd _ _ hy) ?_ ?_
  · ext q
    rw [eligible_iff]
    exact and_iff_right_of_imp fun e => by
      change 5 ∣ q.val - 1 at e
      exact good _ q (by omega) (by omega)
  · obtain ⟨C,c,g⟩ := Contact.Eleven.lift h
    exact ⟨C.spec,(C.spec_covers ..).mpr c,fun q e => (C.spec_good _).mpr (g q e)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Law
