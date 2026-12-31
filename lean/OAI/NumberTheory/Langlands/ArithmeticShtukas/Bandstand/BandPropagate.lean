module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ReadyTune
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandSound
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandThermal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandBrief
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Preview.BandPreview
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.OrchestraAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Cadenza
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.BandAir
import OAI.NumberTheory.Langlands.Vocal

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}]
variable {B : Base} [B.Valid] [SlopeTensor B.R] [B.R.GroupingKit]
variable (T : Tower B) [T.Valid] [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R} (hf : f.Headliner)
variable (g : Config F) {S : Finset Nat.Primes} (hs : g.S₀ ⊆ S)
variable [SecondCountableTopology T.K]

open EN Compression Audition _root_.Filter FieldSetup Tori

variable [HorizontalLockAPI] [AuthenticPolicy g T.K] [T.D.sub.sys.Complete] [EvalRank] [BT.AptAPI.{0}]
variable [Pulse.HitAPI] [ShellAPI] [SpliceAPI] [PlaceTower.LensAPI]
variable [Rack.MarkGeoAPI.{0,0}] [HaveDiagFlat] [Rack.TransferAPI.{0,0}]
variable [Rack.NatTransferWorks.{0,0}]
variable [ThermalAPI] [ThermalNaturalAPI] [ActAPI] [FiniteAPI] [LightAPI]
variable [DiagLaw] [DiagApprox] [ReflexLaws] [HaveKinematics] [Digit.ShellAPI] [Ledger.OrchestraAPI]
variable [T.SecantLaws] [RankQuotients.{0}]

include hf hs

theorem certified (hsplit : ∃ n, g.split = P.K n)
    (frame : ∀ p : Nat.Primes, Fr.API p)
    (preview : ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      ∀ᶠ m in comap Micro.M atTop, Preview T f g S m J) :
    (bandstand T f g S).Certified (crowd T f g S) := by
  have := (T.levelLock S).canFold
  have hp : ∀ p ∉ S, g.setup.Pristine p :=
    fun p h => Ledger.OrchestraAPI.pristine g (mt (@hs p) h)
  have a := air T f g S
  have sig : ∀ d ∈ crowd T f g S, ∀ {M : Lab finiteKit} m w (z : Msg g.setup.Main Unit M) t,
      (bandstand T f g S).airy d.sys w (d.ear.signal m w z t) := by
    rintro _ ⟨d,_,_,s,hc,r,_⟩ M m w z t
    have := hf.lift
    exact ⟨inferInstance, f.lift.foam_pennant 1 s (((f.choir s.e).sing m z t).take w)⟩
  refine ⟨⟨?_, brief T hf g hs hp hsplit⟩, a, sig, anchors T hf g hs, hums T hf g hs⟩
  intro J _ _ _
  filter_upwards [preview J, Ear.room J, Pit.Mic.articulate a] with m prev room art
  intro M k z hz b c hb hc j w
  obtain ⟨x,hx,h⟩ := prev hz hb hc j w
  refine ⟨x,hx,?_⟩
  rintro _ ⟨d,hd,rfl⟩ t c' k' hat hk
  have ad := art d (soundcheck T hf g d hd) (fun w => sig d hd m w)
  have hl : b.On t c c' S P := by
    obtain ⟨d,_,hd,s,hc',r,hr⟩ := hd
    exact ⟨hb, hc, hat, rfl, hd, hp _ hd⟩
  have := frame d.p
  obtain ⟨o,fam⟩ := Ledger.OrchestraAPI.ready d.scope
  exact ad.detour a room hz hx (hl.airtight j o) (hl.arioso o fam j) (h d hd hat hk)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand
