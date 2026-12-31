module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.EncoreAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandEnd
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.SpoolClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HorizontalLockAPI.LockClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure
import OAI.NumberTheory.Langlands.PlaceTower.LensClosure
import OAI.NumberTheory.Langlands.Rack.MarkGeoClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.Rack.Law
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.LightClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Tori.DiagClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Tori.ReflexClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.Fr.API.Full

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections FundamentalCurve LatticeModifications

theorem encoreAPI : EncoreAPI := by
  exact @encore
    interpolationAPI
    Arith.haveGroupingKit
    TowerCompletionAPI.proved
    SecantAPI.proved
    PNT.chebotarev
    HorizontalLockAPI.proved
    Arith.EvalRank.proved
    BT.aptAPI
    Pulse.HitAPI.proved
    ShellProof.shellAPI
    Compression.Closure.spliceAPI
    PlaceTower.lensAPI
    Rack.markGeoAPI
    (by have := HaveDiagActual.proved; infer_instance)
    Rack.transferAPI
    Rack.natTransferWorks
    Compression.Closure.thermalAPI
    Compression.Closure.thermalNaturalAPI
    Compression.Closure.actAPI
    Compression.Closure.finiteAPI
    Compression.lightAPI
    Tori.diagLaw
    Tori.diagApprox
    Tori.reflexLaws
    haveKinematics'
    Digit.shellAPI
    FieldSetup.Ledger.orchestraAPI
    rankQuotients
    (fun p => Fr.API.proved p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
