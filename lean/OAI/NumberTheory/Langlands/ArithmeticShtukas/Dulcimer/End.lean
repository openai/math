module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RotatesProof
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Show
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Brief
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScalarAPI.RollScalar
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Compression Audition FieldSetup Tori

theorem festival
    [Pulse.Reprise] [Bandstand.InterpolationAPI]
    [HaveGroupingKit] [TowerCompletionAPI] [SecantAPI] [PNT.Chebotarev]
    [HorizontalLockAPI] [EvalRank] [BT.AptAPI.{0}]
    [ArtinLevelAPI] [TransitionAPI] [SingleLevelActionAPI] [GLift.CueAPI]
    [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
    [Rack.MarkGeoAPI.{0,0}] [HaveDiagFlat] [Rack.TransferAPI.{0,0}]
    [Rack.NatTransferWorks.{0,0}]
    [ThermalAPI] [ThermalNaturalAPI] [ActAPI] [FiniteAPI] [LightAPI]
    [DiagLaw] [DiagApprox] [ReflexLaws] [HaveKinematics] [Digit.ShellAPI] [Ledger.OrchestraAPI]
    [RankQuotients.{0}]
    (frame : ∀ p : Nat.Primes, Fr.API p) :
    AliasLaw where
  multitalented T := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g _ b S hsplit hf hs
    have := T.complete.complete
    have := Pulse.ScalarAPI.proved g.E
    have : Pirouette := ⟨fun G _ => rotates _ G⟩
    exact showtime T hf g hs b hsplit frame (brief T hf g hs b hsplit)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
