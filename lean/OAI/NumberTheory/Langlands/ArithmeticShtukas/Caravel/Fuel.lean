module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Alarm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan.Engine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Confluence.Quartz

/-! # The battery is good to go -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open Filter Topology Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}

variable {C : Ac.{0}} [Abel C] [Measured C] {H : AF K C} {ac : Active H}
  [Brew] {r : s.Repeat} {D : Stored S ac} {b : s.Floor H}


/-- Ground equipment and validity of the days. -/
structure Fuel (q : Budget) (j : x.Battery)
    (r : s.Repeat) (D : Stored S ac) (b : s.Floor H) : Prop where
  seed : S.Bank x.seed
  quorum : Quorum s.D.S x.n
  floor : b.Laws D
  splits : Splits C
  laws (m) : (j m).Laws (q.depth (x.width m))
  horizontal (m) : (j m).Horizontal b
  extracts (m) : (j m).Extracts r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
