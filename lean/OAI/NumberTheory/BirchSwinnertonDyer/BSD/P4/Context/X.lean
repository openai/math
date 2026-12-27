module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Live
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MakeAssembly


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

open P2 Log

/-- The integral coefficient model over expanded leg twists. -/
noncomputable def Xleg (C : Context) {α I : Type} [Fintype I] [LinearOrder I]
    (b : Budget α) (B : α → AxBlock ℝ I) (w : α → Wrd I) :
    Sh I (TTb b I) (Obj (VP C.R.plot b (fun i => C.R.live (B i).s))) := by
  exact (C.model.legPack b B w).val

theorem isPMat_Xleg (C : Context) {α I : Type} [Fintype I] [LinearOrder I]
    {b : Budget α} {B : α → AxBlock ℝ I} {w : α → Wrd I}
    (hw : C.model.Valid b B w) :
    IsPMat (TTb.rays b I) (C.Xleg b B w) := by
  exact C.model.pm_legPack b B w hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
