module

public import OAI.NumberTheory.Langlands.DiagonalStage
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Coinage

/-! # Vertical year recipe -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open LatticeModifications Supply Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}

structure Vessel (s : Stage σ S) [QLinear s.D.C] (g : Script) where
  gear : g.Record → Graded s.D.bench.N PIT.Grade
  rolesSeed : Set ℕ
  rolesTest : Set ℕ
  regionTest : s.D.S.Region
  stampAux : ℚ → s.D.bench.N

variable {s : Stage σ S} [QLinear s.D.C] {g : Script}

abbrev wires (s : Stage σ S) [QLinear s.D.C] : TFun K s.D.bench.N :=
  s.root.seq s.D.R.stored.into

abbrev Vessel.year [Wires.ExtensionKit.{0, 0}]
    (v : Vessel s g) (seed : S.Region) (t : {x : ℝ // 0 < x}) : Year K g where
  bench := s.D.bench
  gear := v.gear
  rolesSeed := v.rolesSeed
  rolesTest := v.rolesTest
  regionSeed := s.U.cls fun _ => seed
  regionTest := v.regionTest
  stampAux := v.stampAux
  lamp := s.D.armor.lamp t
  wires := wires s

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
