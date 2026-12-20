module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Subset
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Realize

/-!
# Batch service via Kit laws
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Kit

variable [MotionLaw] [DisplayLaw] [RatesLaw] [NaturalLaw] [PriceLaw] [SignalLaw]

private theorem done
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [W.RRegular P] (k : Kit T W P) :
    k.engine.Furnished k.K k.Y := by
  have rates := RatesLaw.get k
  have motion := MotionLaw.get k
  have short : k.engine.Short k.ready :=
    ⟨rates.one, rates.two, (PriceLaw.get k).bound⟩
  have runs := short.rounds motion.ext motion.timed (DisplayLaw.get k).panel
  exact ⟨runs.laws motion.ext (NaturalLaw.get k), (SignalLaw.get k).read⟩

public theorem batchService : BatchService where
  engine P _ K good Y hy tag := by
    let k : Kit _ _ P := ⟨K,good,Y,hy,tag⟩
    exact ⟨k.engine, done k⟩

end OAI.NumberTheory.BSD.RADCOM.Trials
