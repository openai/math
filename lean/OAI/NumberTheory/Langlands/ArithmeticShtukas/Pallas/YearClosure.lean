module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Concert
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Music
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Scope
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearFold
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Noon
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.Fr.API.Full
import OAI.NumberTheory.Langlands.Cyc.Potential
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StageAPI.Finish
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.EdgeClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure

/-!
# Year closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

theorem yearReady [VelocityKit.{0}] [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K]
    [W.toAtrium.Physical] [W.ConcertLaw] [W.Musical] [ScopeAPI W.T]
    (guide : Camp.Guide _ _ W.good) : W.YearReady := by
  have := haveTrajectory
  have := HaveDiagActual.proved
  have := HaveAtlas.proved
  have := SecantAPI.proved
  have := SecantAPI.laws W.T
  have := Digit.shellAPI
  have : Rates.StageAPI.{0} := Rates.StageAPI.closed
  have : ∀ p : Nat.Primes, Fr.API p := fun _ => Fr.API.proved _
  have : ∀ p : Nat.Primes, Cyc.PotentialLaw p := fun _ => Cyc.potentialLaw _
  obtain ⟨A,valid,_⟩ := HaveAtlas.valid W.T
  refine W.yearFold A (fun U => g.edgeLaw g.S₀ U.f)
    (fun d h => (W.bravo d h).chorus) ?_ guide
  exact W.diurnal g.setup.okLie (fun d h => (W.scope d h).familyLaw)
    (fun d h => (W.scope d h).heights) W.playbill (fun d h => (W.bravo d h).refrain)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
