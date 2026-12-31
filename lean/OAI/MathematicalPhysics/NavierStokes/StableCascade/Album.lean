module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketWritingSolver

/-!
# Writing levels

Paper IV GM.h5. We can fix the two raw release levels before the
program is chosen, even before setting pulses. They are total
scale formulas. `strength` is the corresponding launch strength
of the preparation device (`VorticityPreparation.LayerGeneration.TierBudgets.strength`).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.MemoryGeometry.Root

variable (x : Root)

/-- Strength in placement units. See `Seal.Linked.strength`. -/
def strength (b : Station) : ℝ :=
  let R := x.power (@Expo.cellExp x.p)
  let r := R ^ (-1.5 : ℝ) * x.Eo ^ (-0.2 : ℝ)
  let h := x.h R
  let a := R ^ (-30 : ℝ)
  let D := (x.Eo ^ (-1e-10 : ℝ)) ^ (1e-5 : ℝ)
  let q := (a * D * r ^ 2)⁻¹
  match b with
  | .ord => a * h ^ 2
  | .spec => q ^ 2 * r / (h ^ (-1.5 : ℝ)) / (x.V ^ (0.22 : ℝ)) ^ 2

def level (b : Station) : ℝ :=
  x.strength b * x.mesh b ^ 3 / (x.E b ^ (-3.05 : ℝ) * x.h (x.E b) ^ 5) *
    x.E b ^ (0.0001 : ℝ)

variable [x.Tuned]

theorem strength_min (b : Station) : x.V ^ (-2 : ℝ) ≤ x.strength b := by
  cases b <;> unfold strength <;> weave

end StableCascade.MemoryGeometry.Root

/-!
## Pinning the final writer

The score here is fixed before the writing program/specification,
as required: its controls contribute to setting up even the
initially prescribed pulses.
-/

namespace StableCascade.WakeConstruction

open MemoryGeometry Analysis.AsymptoticField PacketWriting

class Album [Width] where
  writer (i : ℕ) : Solver (Width.table i)

abbrev Album.score [Width] [Album] (i : ℕ) := (writer i).score

abbrev gallery {d : Dim} (T : Studio d) := tower T T.x.level

structure Mounted {d : Dim} (T : Studio d) (S : Solver d) : Prop where
  solves : Solves T T.x.level S
  ok : (gallery T).OK T.mainCaps
  apart : (gallery T).Apart

class Album.Paid [Scale] [Params] [Width] [Rental] [Roster] [Fleet] [Album] : Prop where
  mounts : Ev i, Mounted (Studio.current i) (writer i)

theorem levels (x : Root) [x.Tuned] : Levels x x.level where
  lo b := by cases b <;> unfold Root.level Root.strength <;> weave
  hi b := by cases b <;> unfold Root.level Root.strength <;> weave
  spec := by unfold Root.level Root.strength; weave

theorem mount : WStep (Root.TunedTable PacketWriting.Granted) (Album : Album.Paid) := by
  filter_upwards
  intros
  have (i : ℕ) : Nonempty (Solver (Width.table i)) :=
    ⟨⟨⟨0, 0, 0⟩, fun _ _ => false, fun _ => ⟨0, 0⟩⟩⟩
  have choices : Ev i, ∃ S, Mounted (Studio.current i) S := by
    filter_upwards [Root.TunedTable.tuned, Granted.award] with i ti hi
    have win := hi _ (levels (Root.system i))
    obtain ⟨S, hS⟩ := win.solver
    exact ⟨S, hS, win.ok, win.apart⟩
  obtain ⟨S, h⟩ := holds_exists_dep.mp choices
  let a : Album := ⟨S⟩
  exact ⟨a, ⟨h⟩⟩

end StableCascade.WakeConstruction

end

end OAI.MathematicalPhysics.NavierStokes
