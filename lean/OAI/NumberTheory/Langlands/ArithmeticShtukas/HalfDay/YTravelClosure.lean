module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Cedar
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Dividend
import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Tine
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NectarClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.RainIntegralClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Entrance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.ClearanceClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MorayClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather

/-!
Activation of YTravel.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
variable [Zenith]

private theorem picnic : ∀ᶠ t in season,
    YTravel.Picnic t.W t.d t.r t.c := by
  filter_upwards [executed, skylight, weather, illuminated, tendsto_day.eventually Day.port,
    nectar, serves, hired, enamel]
    with t ex glass sky lamps port sweet turn fee gloss
  refine ⟨ex.sunny,glass,sky,?_,port,sweet,turn,fee,gloss,?_⟩
  · intro d hd
    obtain ⟨s,h⟩ := lamps d hd
    exact ⟨s,h.toPrepared,h.lit.festival⟩
  · intro r
    exact Clearance.painted_basis r.start.t.sched _ r.spring.spans

attribute [local instance]
  motionKit Concrete.crc Dust.chartKit
  Oriel.whAPI Oriel.bureauAPI Oriel.tileAPI
  MotionKit.book sealLaw DayLaw.proved YTravel.tine

public theorem travel : ∀ᶠ t in season, YTravel.Travels t.W t.d t.r t.c := by
  filter_upwards [picnic, tendsto_day.eventually Solo.weather] with t kit both
  let := both.1
  let := both.2
  exact YTravel.travels kit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
