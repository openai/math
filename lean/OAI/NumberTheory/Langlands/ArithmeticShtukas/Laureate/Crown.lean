module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Guild
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Lyre
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.VenueDiagram

/-!
# Crown record
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

/-- Probe raised venue. Explicit form of `Venue.raise` to ease definitional reductions. -/
abbrev turret (d : σ → ℕ) : Venue DyeIndex where
  A := Probe.cat ℚ d (Db x.W.C)
  O := Probe.cat ℚ d (Db y.W.C)
  η := (Vat.η g).post _
  C := Probe.cat ℚ d (Db p.Z.C)
  P := Probe.cat ℚ d (Db y.W.C)
  j := (Vat.plain p).post _
  d := (Db y.W.C).eta.post _
  u i := (Vat.bell p i).post _
  bond i := Brand.high _ (Vat.buckle p i).choose

structure Crown (r : Derby z w F L) (d : σ → ℕ) where
  cup : Cup r
  lyre : Lyre p cup
  γ : Lift cup.venue (turret p d)

namespace Crown

variable {p} (c : Crown p r d)

abbrev pass (f : Leg r.pier (turret p d).toPier) := c.γ.withLeg f

structure Shines : Prop where
  clear : c.cup.Clear
  tuned : c.lyre.Tuned

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
