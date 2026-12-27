module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Finish
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire

/-!
# Elliptic BSD: the independent proof, Weierstrass formulation
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Common

public theorem strong_elliptic_independent : BSDSpec.Elliptic.Strong := by
  apply Comparator.Elliptic.strong
  intro E
  obtain ⟨h,-,c⟩ := Interpolation.bsd E
  exact ⟨h, E.entireL, fun _ _ => E.entireL_differentiable.analyticAt _,
    fun _ hs => E.entireL_eq_L hs, c⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
