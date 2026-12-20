module
public import OAI.NumberTheory.BSD.RADCOM.C11.Build.Split
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatService
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeService
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealService
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.SplitService
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Net
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Stage.Real
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-! # Assembly of graded sequences -/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Build
open Sheet

public theorem sequence
    [PowerService] [PowerGradeService] [Energy.GradedEI.{1}]
    [UPTheory] [PowerRealService.{1}] [Realize.SplitService.{1}] :
    SequenceTask where
  grade := by
    intro _ G _ W T D _ _ _ _ _ _ Φ _ hpad F _ _ ι U _ L _ _ R u _ β S _ s hs _ hg
    have hr i := (hs.valid i).realize hpad (hg i)
    exact ⟨hs.world, hs.vanish, fun i => (hr i).1, fun i => (hr i).2⟩

end OAI.NumberTheory.BSD.RADCOM.C11.Build
