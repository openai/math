module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.InterpolationAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandPropagate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Teaser
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScalarAPI.RollScalar
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Compression Audition FieldSetup Tori

theorem encore
    [InterpolationAPI]
    [HaveGroupingKit] [TowerCompletionAPI] [SecantAPI] [PNT.Chebotarev]
    [HorizontalLockAPI] [EvalRank] [BT.AptAPI.{0}]
    [Pulse.HitAPI] [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
    [Rack.MarkGeoAPI.{0,0}] [HaveDiagFlat] [Rack.TransferAPI.{0,0}]
    [Rack.NatTransferWorks.{0,0}]
    [ThermalAPI] [ThermalNaturalAPI] [ActAPI] [FiniteAPI] [LightAPI]
    [DiagLaw] [DiagApprox] [ReflexLaws] [HaveKinematics] [Digit.ShellAPI] [Ledger.OrchestraAPI]
    [RankQuotients.{0}]
    (frame : ∀ p : Nat.Primes, Fr.API p) :
    EncoreAPI where
  sanctioned T := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g _ hsplit hf S hs
    have := T.complete.complete
    have := Pulse.ScalarAPI.proved g.E
    have := (T.levelLock S).canFold
    refine certified T hf g hs hsplit frame ?_
    intro J _ _ _
    exact teaser T hf g hs hsplit J (fun u => InterpolationAPI.interpolate hf hs u)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
