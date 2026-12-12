module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Basic
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scales
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepChoice
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.Speed

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard
variable [M : World]

abbrev rig : Temp := ☆ScaleCap
abbrev Sheet (a : ★ Arena) := ★(LocalScale a)

namespace Roll
open Vec

variable {a : ★ Arena} {t : Temp}

@[implicit_reducible] def H (x y : Roll a t .unit) : ★ ℝ := ☆(Vec.gauge.H x y)
@[implicit_reducible] def X (x y : Roll a t .unit) : ★ ℝ := ☆(Vec.gauge.X x y)
@[implicit_reducible] def Y (x y : Roll a t .unit) : ★ ℝ := ☆(Vec.gauge.Y x y)
@[implicit_reducible] def GridParameters (x : Roll a t .unit) (r : ★ ℝ) : Prop := ☆(DilationSpeedBound x r)
@[implicit_reducible] def Speed {i : Ix} (x : Roll a t i) (r : ★ ℝ) : Prop := ☆(OrbitBound x r)

end Roll

@[implicit_reducible] def Roll.copies {a : ★ Arena} {t : Temp}
    (i : Ix) (x : Roll a t .unit) : Roll a t i :=
  ☆(StateSpace.cfamily (fun _ : i.α => x))

@[implicit_reducible] def Band.podium (K : Band) (a : ★ Arena) (t : Temp) (i : Ix) :
    (K.wire i).Register a := ☆(HodgeBounds.podium a t (i.α × Bool) K 0)

@[implicit_reducible] def cell {a : ★ Arena} (W : Sheet a) (p q : ★ ℤ) : Roll a rig .unit :=
  ☆(W (p,q))

variable [Arith M]
def cellAt {a : ★ Arena} (W : Sheet a) (i : ℤ × ℤ) := cell W i.1 i.2

variable [BandRules M]

/-- Pre-grid: raw costs, lattice unproved. -/
structure GridFrame (k : ★ ℝ) (a : ★ Arena) (c : ℕ) extends PadCalculus k a rig where
  W : Sheet a
  node : ℤ × ℤ → toPadCalculus.Orb Unit
  sound (i) : toPadCalculus.Sound (cellAt W i) (node i)
  stepH (p q : ℤ) : Tiny (k * (cellAt W (p,q)).H (cellAt W (p+1,q-1)) / sLog k)
  dials (i) : (cellAt W i).GridParameters 50
  rightX (p q : ℤ) : Limited ((cellAt W (p,q)).X (cellAt W (p+1,q)))
  lowX {i j : ℤ × ℤ} : i ≤ j → j.1 + j.2 ≤ 1 → Limited ((cellAt W j).X (cellAt W i))
  speed {i : Ix} [Finite i.E] (x : Files a rig i) :
    (∀ v, ∃ j, cellAt W j = x v) → x.stack.Speed (sExp (c * k))

end OAI.AlgebraicGeometry.ZilberPink.Grid
