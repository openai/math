module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Gate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer.Heat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ReadyTune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandSound
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Cadenza
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandAir
import OAI.NumberTheory.Langlands.Vocal

/-! Joint forecast, assuming the short-pulse supply. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup EN
open Compression Pulse FieldSetup Audition _root_.Filter

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) [AuthenticPolicy g T.K] {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)
variable (sh : Shell g)
variable [SecondCountableTopology T.K]

open Tori
variable [Rack.MarkGeoAPI.{0,0}] [HaveDiagFlat]
include hf

omit [AuthenticPolicy g T.K] in
lemma soundcheck : ∀ d ∈ crowdK T f g sh S, d.Soundcheck := by
  rintro _ ⟨d,_,_,_,s,hc,r,hr⟩
  obtain ⟨mix,m,v,o⟩ := hc.mixed
  exact ⟨((hf.ready _).member s hc.actual).toValid, mix, m,
    hr.chimes hc.chorus mix.watch (fun _ _ e => (v.domain e).1) (fun _ _ => o),
    v.on⟩

variable [HorizontalLockAPI] [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}]
variable [Reprise] [Pirouette] [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
variable [Rack.TransferAPI.{0,0}]
variable [Rack.NatTransferWorks.{0,0}]
variable [ThermalAPI] [ThermalNaturalAPI] [ActAPI] [FiniteAPI] [LightAPI]
variable [DiagLaw] [DiagApprox] [ReflexLaws] [HaveKinematics] [Digit.ShellAPI] [Ledger.OrchestraAPI]
variable [T.SecantLaws] [RankQuotients.{0}]
variable [Bandstand.InterpolationAPI] [Absorption T.K] [ScalarAPI g.E]
variable [ScopeAPI T] [Picard T.K] [Hushing T]
include hs

theorem showtime (hsplit : ∃ n, g.split = P.K n)
    (frame : ∀ p : Nat.Primes, Fr.API p)
    (brief : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
      ∀ᶠ m in comap Micro.M atTop,
        (pit T f g sh S).clip (crowdK T f g sh S) (KF T.K g.i) m ι) :
    (pit T f g sh S).Multitalented (crowdK T f g sh S) (KF T.K g.i) := by
  have := (T.levelLock S).canFold
  have a : (pit T f g sh S).audition.Air := by
    obtain ⟨p,s,e⟩ := Bandstand.air T f g S
    exact ⟨p,s,e⟩
  have sig : ∀ d ∈ crowdK T f g sh S,
      ∀ {M : Lab finiteKit} {ι : Type} [Fintype ι] [DecidableEq ι] m w (z : Msg ι Unit M) t,
      (pit T f g sh S).airy d.sys w (d.signal m w z t) := by
    rintro _ ⟨d,_,_,_,s,hc,r,_⟩ M ι _ _ m w z t
    have := hf.lift
    exact ⟨inferInstance, f.lift.foam_pennant 1 s (((f.choir s.e).sing m z t).take w)⟩
  refine ⟨?_, brief, a, sig, anchors T hf g hs sh, hums T hf g hs sh⟩
  filter_upwards [gate T hf g hs sh hsplit, Ear.room Unit, Pit.Mic.articulate a] with m prev room art
  intro M k z hz b c hb hc j w
  obtain ⟨x,hx,fix,h⟩ := prev hz hb hc j w
  refine ⟨x,hx,fix,?_⟩
  intro d hd t c' k' hat hk
  have ad := art d (soundcheck T hf g sh d hd) (fun w => sig d hd m w)
  have hl : b.On t c c' S P := by
    obtain ⟨d,_,_,hd,s,hc',r,hr⟩ := hd
    exact ⟨hb, hc, hat, rfl, hd, pristine g sh hs _ hd⟩
  have := frame d.p
  obtain ⟨o,fam⟩ := Ledger.OrchestraAPI.ready d.scope
  exact ad.detour a room hz hx (hl.airtight j o) (hl.arioso o fam j) (h d hd hat hk)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dulcimer
