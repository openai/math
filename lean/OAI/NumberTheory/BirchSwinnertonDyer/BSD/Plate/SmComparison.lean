module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmPeriod
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer

/-! Accessor for the implementation of global smooth periods. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

private theorem period_actual : Glob.period = Glob.actual := by
  rfl

theorem Glob.period_eq : Glob.period = Sm.period.comp Sm.fromGlob.route :=
  period_actual.trans Glob.actual_eq

theorem Dia.smPer_fromGlob (D : Dia StageCat) (x) :
    D.smPer (Sm.fromGlob.ev D x) = D.globPer x :=
  congrArg (fun p => p.ev D x) Glob.period_eq.symm

theorem Stage.smPer_dRToRΓ {X : Type} [TopologicalSpace X] (M : Stage X) (x) :
    M.smPer (M.dRToRΓ.H x) = M.per x :=
  Dia.smPer_fromGlob (.of (.of M)) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
