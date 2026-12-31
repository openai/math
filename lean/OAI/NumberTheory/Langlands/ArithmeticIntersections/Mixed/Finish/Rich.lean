module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Conclusion
public import OAI.NumberTheory.Langlands.Base.BaseSplitting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Radix
public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SaturationFinal
import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI.StrongClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI.LargeClosure
import OAI.NumberTheory.Langlands.OC.GlobalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceBridgeClosure
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.Base.HaveScaled

/-!
# Rich closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Finish

open Arith

theorem richness_core [HullAPI] [Transverse.BaseStrongAPI] [LargeBatteryAPI] [OC.PathAPI]
    [PlaceBridgeAPI] [Base.HaveHome] [Base.HaveScaled] : Rich.Conclusions := by
  exact ⟨fun B _ =>
    { casts := Rich.casts B.exists_ec.choose_spec
      splitting := B.splitting
      spare := Rich.spare B (fun _ _ => B.ordinary.link _ _) },
    fun _ _ _ => inferInstance⟩

theorem richness : Rich.Conclusions := by
  let := HullAPI.proved
  let := Transverse.BaseStrongAPI.proved
  let := LargeBatteryAPI.proved
  let := OC.pathAPI
  let := Arith.PlaceBridgeAPI.proved
  let := Base.haveHome
  let := Base.haveScaled
  exact richness_core

end Finish

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
