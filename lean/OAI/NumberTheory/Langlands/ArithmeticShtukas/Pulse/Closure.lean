module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Rushes.Rush
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Patent
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Study.LineFacts
import OAI.NumberTheory.Langlands.Digit.Closure
import OAI.NumberTheory.Langlands.Digit.ShellClosure
import OAI.NumberTheory.Langlands.Fr.FramedClosure
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MinClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SystemRestrictionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Ember
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pricing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.CueAPI.CueClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.ChamberClosure
import OAI.NumberTheory.Langlands.Fr.Observation.Partial
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.BandClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PiecingClosure
import OAI.NumberTheory.Langlands.PNT.ClosureChebotarev
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.Rack.DeleteClosure
import OAI.NumberTheory.Langlands.Rack.MarkGeoClosure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Backstage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Broadcasting
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PostProduction
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Spin
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Disc
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Sweep
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Store
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Cheb

/-!
# Pulse production (wiring)
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticGeometry.Langlands LatticeModifications

open ArithmeticIntersections Meters Arith

attribute [local instance]
  boxBranchAPI
  Digit.api Digit.shellAPI
  LMS.jTheory
  DeviationAPI.proof EvalRank.proved haveMinimize HaveTiltTrick.proved
  haveGroupingKit SystemGrouping.of_grouping
  Price.apertureTheory Price.pricingTheory Price.emberTheory
  GLift.CueAPI.proved Fr.Observation.of_played Compression.bandClass
  ShellProof.playedAPI ShellProof.gaugeRefineAPI
  piecing PNT.chebotarev Rack.deleteAPI Rack.markGeoAPI Rack.natTransferWorks
  Panel.proved

private theorem matinee
    [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {s : Mixed.Spindle B.R}
    {d : Mixed.Flow B s} {N : Sky finiteKit B.R} {G : GLift N}
    {M : Sky.Screen B N (Physical.script T)}
    (valid : s.Valid B.pal Set.univ 1) (flow : d.Good T) (good : G.Good)
    {w} (screen : M.Valid Set.univ Physical.rate w)
    (joint : Marking.Joint (d.marking T ⊔ M.mark G Physical.stencil))
    (E) (inTower : ∃ n, E = T.K n) :
    Matinee M E w := by
  have : N.Blue := G.blue
  have := source E.Carrier
  have : Roll.Roller := Roll.roller (fun p _ => Fr.api p)
  have spun : Dub.Spun B s E := Dub.spun valid
  exact broadcast Beta.chambers (fun p => (Study.lineFacts _).admissible) flow screen joint
    (premises E screen) (Piecing.piece M screen E inTower)
    spun Dub.prove_store (Dub.loop (Dub.sweep_of_spun spun)) inferInstance

theorem HitAPI.proved : HitAPI := by
  constructor
  intro _ B _ T s d N G M valid flow good w _ screen joint E inTower
  exact (matinee valid flow good screen joint E inTower).feature

theorem late_show [Patent] : Rushes := by
  constructor
  intro _ B _ T s d N G M valid flow good w _ screen joint E inTower
  exact (matinee valid flow good screen joint E inTower).bonus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
