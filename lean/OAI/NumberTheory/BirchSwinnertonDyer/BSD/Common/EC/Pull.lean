module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Points

/-!
# Puncturing doesn't change degree‐one cohomology
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate
namespace BSD.Common.EC

public lemma sap_pull_bijective {K : Type} [Field K] (E : EC K) (a : K →+* ℂ)
    (M : Type) [AddCommGroup M] :
    Function.Bijective ((Sing.bPull (E.sap.ι.pt a).hom.continuous M).slice 1) := by
  exact SapProof.pull_bijective E a M

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
