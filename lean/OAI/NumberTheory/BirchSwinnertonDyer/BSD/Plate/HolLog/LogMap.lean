module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheorySmooth

/-!
# Holomorphic logarithmic to smooth comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace HolLog

open CategoryTheory
open scoped BSD.Common.Analytic

abbrev stage := SNC.inside ℂ ⋙ HolDR.stage

/-- The comparison via restriction to the interior. -/
@[instance_reducible]
def toSm : HolLog.Hom (Sm.pre stage) :=
  (HolDR.toSmooth.pre (SNC.inside ℂ)).comp restrict

theorem toSm_linear : toSm.Linear ℂ :=
  (HolDR.toSmooth_linear.pre (SNC.inside ℂ)).comp restrict_linear

theorem cup_toSm :
    cup.CommSq (Sm.cup.pre stage) toSm toSm toSm :=
  cup_restrict.trans (HolDR.cup_toSmooth.pre (SNC.inside ℂ))

theorem toSm_one (K) : toSm.app K (one K) =
    Sm.fromGlob.app (stage.obj K) (1 : (K.U.space.scene (.id ℂ)).dR) :=
  (congrArg (HolDR.toSmooth.app K.U) (restrict_one K)).trans (HolDR.toSmooth_one _)

end HolLog

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
