module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Approx.Retake
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.RealizationTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.PhysSlot
import OAI.NumberTheory.Langlands.PlaceTowerComp

/-!
# Picard sensor theorem from query and realization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
open EN Arith Real _root_.Filter _root_.Topology

open SensorSample

theorem readyPicard [HaveSun] [BX.Theory] [HaveSensorSamples] [GLift.CueAPI]
    [ReadingComparisonResults] [Base.HaveHome] [LimitSpecAPI]
    [GoodModelAPI] (q : QueryTheorem) :
    Picard := by
  intro F γ hγ
  obtain ⟨S⟩ := station hγ
  obtain ⟨K,k⟩ := q F
  obtain ⟨C,big,c⟩ := ((eventually_ge_atTop 1).and (S.approximate K)).exists
  refine ⟨C, big, fun B h => ?_⟩
  obtain ⟨_,p⟩ := BX.editions
  obtain ⟨τ⟩ : Nonempty PlaceTower := inferInstance
  obtain ⟨D,d⟩ := p B τ ⟨UFrame.omega, UFrame.omega_le_atTop⟩
  let N := D.physical.skyAt 1
  let G : GLift N := D.physical.liftAt 1
  have : G.Good := d.physical.liftAt 1
  have : N.Blue := G.blue
  have m := d.physical.screenAt 1
  obtain ⟨Q,r⟩ := k B N τ _ m
  have : Standard (sectorWorld F B N) := standard F m.rate_eq
  obtain ⟨_,t⟩ := S.balanced r
  obtain ⟨g,hg⟩ := (c G t).realize
  exact g.of_multiple _ hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
