module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TowerZeros
import OAI.NumberTheory.Langlands.BlochKato.TP.TowerBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.Explicit.Uniqueness
import OAI.NumberTheory.Langlands.ExplicitResidue

/-! Closure for tower spectral support in two modes. -/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open ArithmeticIntersections

public theorem towerZeros : TowerZeros := by
  have := Arith.haveGroupingKit
  have := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.haveWave
  have := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.artinLevelAPI
  have := Explicit.uniqueness
  have := EulerData.residueTheory
  exact {
    zeros := fun {_} _ T _ ρ hρ _ ht => TowerBridge.zeros T ρ hρ ht
    gap := fun {_} _ T _ ρ hρ => TowerBridge.gap T ρ hρ
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
