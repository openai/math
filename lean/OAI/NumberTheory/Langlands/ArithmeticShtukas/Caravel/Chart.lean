module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan
public import OAI.NumberTheory.Langlands.Lee
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-! # Charted crossings of the year shifts -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory

open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]

/-- Fixed carrier and course. -/
structure Chart (x : Plan s) where
  m : x.Records
  p : Course

namespace Chart
variable {x : Plan s} (z : Chart x)

abbrev base := z.p.pier x.base x.y z.m
abbrev slow := z.p.pier x.slow x.tide.slow z.m.slow
abbrev late := z.p.pier x.late x.tide.late z.m.late
abbrev fast := z.p.pier x.late x.tide.late z.m.fast
abbrev horizon := z.p.pier x.horizon x.y z.m
abbrev port (d) := z.p.pier (x.port d) x.y z.m
abbrev row (i : x.tide.Rows) := z.port (x.width i.2.1)

abbrev depot := bareDepot K z.p.c

variable (h : x.Helm)

abbrev thin : z.base.C ⟶ z.slow.C := z.depot.emit h.thin z.p.F z.m z.m.slow

abbrev replay : z.slow.C ⟶ z.late.C := z.depot.emit h.replay z.p.F z.m.slow z.m.late

abbrev drop : z.base.C ⟶ z.horizon.C := z.depot.emit h.drop z.p.F z.m z.m

abbrev intern : z.horizon.C ⟶ z.late.C := z.depot.emit h.intern z.p.F z.m z.m.late

abbrev blade : z.base.C ⟶ z.late.C := z.depot.emit h.blade z.p.F z.m z.m.late

structure Cohort : Prop where
  thin : h.thin.Air x.baseKey x.slowKey z.p.schedule z.p.F z.m z.m.slow 1
  replay : h.replay.Air x.slowKey x.lateKey z.p.schedule z.p.F z.m.slow z.m.late 1
  drop : h.drop.Air x.baseKey x.horizonKey z.p.schedule z.p.F z.m z.m 1
  intern : h.intern.Air x.horizonKey x.lateKey z.p.schedule z.p.F z.m z.m.late 1
  blade : h.blade.Air x.baseKey x.lateKey z.p.schedule z.p.F z.m z.m.late 1

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
