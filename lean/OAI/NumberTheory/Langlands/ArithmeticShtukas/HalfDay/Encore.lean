module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Plays
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Sapling
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Accepted.Sunbath
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.License
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NoonBase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Public
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Lantern
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Dry
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.RegionalClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Bearing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.DawnClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.SalaryLaunch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Reception
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Solis
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.RevueClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.MarketLaw.Close
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.RevivalLaw.RevivalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BroadcastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.StageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Horizontal audibility

Activation of the generic detection argument (Noon L5).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
variable [Zenith]

public theorem eventually_audible : ∀ᶠ t in season, t.Each Estate.Audible := by
  have := stageKit
  have := Supply.standardLaw
  have := themeGrow
  have := cableKit
  have := Emission.bareDepotLaw
  have := Lab.BookLaw.proved
  have := haveMintLaw
  have := DG.roofLaw
  have := DG.Db.law
  have := Lite.RevueLaw.proved
  have := Telemetry.MarketLaw.proved
  have := Telemetry.RevivalLaw.proved

  filter_upwards [executed, yearReady, amberLaw, dawn, fireplace, reception, solis,
    eventually_public, cool,
    tendsto_day.eventually (Day.eventually_r Closure.broadcasts)]
    with t years sky amber calendar stove sensor prizes plays dry reach

  have := t.hasDonors
  obtain ⟨α, rooted⟩ := Telemetry.sapling t.d years sky
    (Gig.shoulder t.W.foundryReady) amber.rseated amber.gseated
  obtain ⟨e, ok, shine⟩ := calendar α rooted
  have openSky := ok.exposed sky amber
  have receives := sensor α e ok
  have cov := reach t.c t.r.flowsInto_citrus t.g.setup

  intro p b s
  obtain ⟨warm, wage⟩ := stove p α e openSky
  exact Telemetry.audible years ok shine cov warm wage (plays p b s) (dry p b s)
    receives ⟨1, zero_lt_one⟩ (prizes p b s α e ok _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
