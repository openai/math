module

public import OAI.NumberTheory.Langlands.AR.Series.SeriesBase

/-!
# Target: ultralimits of passive towers

Vary the ladders over J with fixed place set, weights, panel seed Ω and law.
The limit rows are admissible sequences in the sense of `AR.Series.Admit`.
Window units remain fixed; length and degree units are rescaled by k.

For propagation purposes we produce a trace at each row of rung 0, with maps
on subobjects at the row itself given explicitly (`base_gen`, `base_win`).
It also covers the passively extended row.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

variable {I J Ω : Type} {n : I → ℝ}

/-- Input for a limit of passive ladders. -/
structure LadderSeries {I : Type} (n : I → ℝ) (Ω J : Type) where
  U : UFrame J
  k : J → ℝ
  pos : ∀ i, 0 < k i
  Z : J → Ladder n Ω
  L : Panel.Law Ω
  nonpos : ∀ i, (Z i).Nonpos L

namespace LadderSeries

variable (d : LadderSeries n Ω J)

abbrev level (t : ℕ) : Series n J :=
  ⟨d.U, d.k, d.pos, fun i => (d.Z i).R t⟩

variable [Serre.Available.{0}] [d.U.CI]

structure Cap where
  cap t : (d.level t).Cap
  clock t : (cap t).ar.Stationary
  step t : Passive Ω (cap t).ar (cap (t+1)).ar

variable {d}

@[instance_reducible]
def Cap.ladder (c : d.Cap) : Ladder n Ω :=
  ⟨fun t => (c.cap t).ar, c.clock, c.step⟩

variable (d)

/-- Output with the desired laws. -/
structure Output where
  cap : d.Cap
  good : cap.ladder.Good d.L
  trace (X : (d.level 0).rows.cat) : TraceLadder d.U d.k d.Z
    (fun i => (d.level 0).eval i X) cap.ladder X
  base_gen X x :
    (trace X).base.gen x = (d.level 0).genPlan.sub ((d.level 0).gen X) x
  base_win X v a b x :
    (trace X).base.win v a b x =
      ((d.level 0).locPlan v).sub ((d.level 0).win v X a b) x

variable {d}

abbrev Output.ladder (o : d.Output) := o.cap.ladder

end LadderSeries

class UltraAPI : Prop where
  exists_output {I J Ω : Type} {n : I → ℝ} [Serre.Available.{0}] (d : LadderSeries n Ω J)
    [d.U.CI] : Nonempty d.Output

opaque LadderSeries.ultra [Serre.Available.{0}] [UltraAPI] (d : LadderSeries n Ω J) [d.U.CI] : d.Output :=
  (UltraAPI.exists_output d).some

end OAI.NumberTheory.Langlands.AR
