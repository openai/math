module

public import OAI.MathematicalPhysics.NewtonianGravity.Center
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Symp

/-- Relative pairs and one more pair. -/
abbrev Port (d : ℕ) := Center d × Pair

/-- Additionally includes attitude. -/
abbrev FullPort := Center 3 × Port 3

export OAI.MathematicalPhysics.NewtonianGravity (centerForm centerForm_two centerForm_three)

def portForm (d : ℕ) : Bil (Port d) := prodForm (centerForm d) (canon ℝ)

def fullPortForm : Bil FullPort := prodForm (centerForm 3) (portForm 3)

lemma isSymp_portForm (d) : IsSymp (portForm d) :=
  (isSymp_centerForm d).prodForm (isSymp_canon ℝ)

lemma isSymp_fullPortForm : IsSymp fullPortForm :=
  (isSymp_centerForm 3).prodForm (isSymp_portForm 3)

lemma finrank_port {d} (hd : 1 ≤ d) : Module.finrank ℝ (Port d) = 2 * d := by
  simp [Port, finrank_center, Pair]
  omega

lemma finrank_fullPort : Module.finrank ℝ FullPort = 10 := by
  rw [Module.finrank_prod, finrank_center, finrank_port (by decide)]

end OAI.MathematicalPhysics.NewtonianGravity.Two
