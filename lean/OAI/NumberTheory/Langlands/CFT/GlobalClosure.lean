module

public import OAI.NumberTheory.Langlands.CFT.GlobalAPI
public import OAI.NumberTheory.Langlands.CFT.BrauerAPI
public import OAI.NumberTheory.Langlands.CFT.ExistenceAPI
public import OAI.NumberTheory.Langlands.PNT.IndexBound.Index
import OAI.NumberTheory.Langlands.CFT.LocalClosure
import OAI.NumberTheory.Langlands.PowerClosure
import OAI.NumberTheory.Langlands.CFT.Global.Formation
import OAI.NumberTheory.Langlands.CFT.Global.Existence
import OAI.NumberTheory.Langlands.CFT.Global.Upper

/-! Closure from the analytic index bound. Existence additionally uses finite
abelian reciprocity in the form NormRec, itself to be derived from formation.
-/

public section

namespace OAI.NumberTheory.Langlands.CFT

theorem globalFormation [PNT.IndexBound] : GlobalFormation := by
  have := localFormation
  exact Global.formation localPowerLaw

theorem brauerInjection [PNT.IndexBound] : BrauerInjection := by
  have := localFormation
  have := globalFormation
  exact Global.injection

theorem brauerSum [PNT.IndexBound] : BrauerSum := by
  have := localFormation
  have := globalFormation
  exact Global.brauer

theorem globalNormOpen : GlobalNormOpen := by
  have := localFormation
  exact Global.norm_open localPowerLaw

theorem globalExistence : NormRec → GlobalExistence := by
  have := localFormation
  exact Global.existence localPowerLaw

end OAI.NumberTheory.Langlands.CFT
