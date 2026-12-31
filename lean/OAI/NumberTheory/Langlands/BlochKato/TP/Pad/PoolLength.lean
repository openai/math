module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Stage.Pool
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Normalize
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Stage.Ribbon
import OAI.NumberTheory.Langlands.BlochKato.TP.MeasuredOps

/-!
# Length and negative-width vanishing
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths} {l : Script P} {n : ℕ}

namespace Stage
variable (X : Stage A l n) (K : Kit A w)
variable {I : Band} {s d c : Cost P} {ε δ : ℝ} {x : X.R}

theorem pool_mass (hi : I.Pos) :
    ENNReal.ofReal (w.mult n) * X.E.size (X.pool K I s d ε) =
      ENNReal.ofReal (I.integral (K.rate n s d ε)) := by
  unfold Kit.rate
  rw [Band.integral_const_mul, ENNReal.ofReal_mul (w.mult_pos _).le, pool_eq,
    ← X.ribbon_mass hi, Point.dime, ENNReal.ofReal_toReal]
  exact (X.B.ribbon_tidy X.E hi _ _).finite

theorem pool_negative {i : Axis}
    (h : ∀ r ∈ I.range, K.width s d ε r i < 0) (hi : i ∈ display n) :
    X.pool K I s d ε = ⊥ := by
  obtain ⟨j, rfl⟩ := (mem_display i).mp hi
  rw [pool_eq]
  exact X.ribbon_negative (i := j) fun r hr => by rw [K.width_def]; exact h r hr

end Stage

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
theorem Kit.exists_negative (K : Kit A w) {s d : Cost P} {I : Band} {i : Axis}
    (h : ∀ r ∈ I.range, A.breadth w s d i r < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ I.range, K.width s d ε r i < 0 :=
  negative_slack (by unfold Chart.breadth; fun_prop) h _

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
