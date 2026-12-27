module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Endgame.Discrepancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Results

/-!
# The discrepancy vanishes

Absolute conclusion via relative theorem and Lie descent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5

open _root_.CategoryTheory CategoryTheory Set Filter Real MeasureTheory InnerProductSpace
open Common P3.Potential P4 Relative P6.Interpolation
open scoped TensorProduct Topology
open Behavior


local notation "Ω" => AlgebraicClosure ℚ

theorem δ_eq_zero (B : Basin) : B.δ = 0 :=
  funext (B.δ_zero (fun _ => B.degree_zero _))

theorem discrepancy_iff_zero (δ : AV Ω → ℝ) :
    Endgame.Discrepancy δ ↔ δ = 0 := by
  rw [Endgame.discrepancy_iff Basin.chosen, δ_eq_zero]

theorem absolute_comparison_via_rel
    {K : Type} [Field K] [NumberField K] [Places K] (A : AV K) :
    Arriving A.euler.L (1/2) A.rank A.B ∧
    (ZeroFree A.euler.L → HasLead A.euler.L A.rank A.B) := by
  let i : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  simpa [δ_eq_zero] using Endgame.leading_geometric Basin.chosen A i.toRingHom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
