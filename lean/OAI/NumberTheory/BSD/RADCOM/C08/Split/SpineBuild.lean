module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Spine
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Theory
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowLinear
import OAI.NumberTheory.BSD.RADCOM.C03.NeutralScale
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Applying our splitting theory
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet
universe u

public theorem spine [UPTheory] [Theory.{u}] [SplittingTheory] [Coh.NSatTheory] :
    Spine.{u} where
  splitting := by
    intro W _ _ _ _ _ _ _ _ U _
    have := SplittingTheory.splitting W
    have := Coh.NSatTheory.sat W
    exact Theory.splitting W.N ((algebraMap KB _).comp (algebraMap ℚ KB)) U

end OAI.NumberTheory.BSD.RADCOM.Split
