module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Block-copies of normalized metrics in E -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.ETracks

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false

open Filter Set
open scoped Matrix.Norms.Elementwise Topology ContDiff

sb_fix_matrix

open EField IField

variable [Run] [BaseStation] [IField] [EField] [ETracks]

/-- Regularity in normalized scale. -/
public theorem regN [ITracks] :
    ∀ᶠ n in atTop, ContDiff ℝ (order Run.r) (e n) ∧ ∀ p, Sliced (e n p) := by
  filter_upwards [ETracks.reg, ITracks.drift] with n hn hc
  let a (p : V 4) := Real.exp (2 * stamp (c n) (-p 0))
  have pos (p) : 0 < a p := Real.exp_pos _
  refine ⟨?_, fun p => (sliced_smul_iff (pos p)).mp (hn.2 p)⟩
  have stamp_cd : ContDiff ℝ ∞ (stamp (c n)) := contDiff_id.neg.add hc.2
  have cd : ContDiff ℝ ∞ a :=
    (contDiff_const.mul (stamp_cd.comp (contDiff_apply ℝ ℝ _).neg)).exp
  have eq : e n = fun p => (a p)⁻¹ • EField.phys n p :=
    funext fun p => (inv_smul_smul₀ (pos p).ne' _).symm
  rw [eq]
  exact ((cd.inv fun p => (pos p).ne').of_le (by exact WithTop.coe_le_coe.mpr le_top)).smul hn.1

open Stride Graph

/-- Block copies of one normalized metric converge locally in deep E. -/
public theorem tends_stride [Stride] (n : ℕ) (p : V 4) :
    TendsCAt (order Run.r) atTop
      (fun j => Bichar.shift (HJ.seam T j) (e n)) BaseStation.e p := by
  have sub : Tendsto (fun j : ℕ => (n, -((j : ℤ) * reps))) atTop deep := by
    apply tendsto_deeper_of_snd
    change Tendsto (fun j : ℕ => -((j : ℤ) * reps)) atTop atBot
    have h : Tendsto (fun j : ℕ => (j : ℤ) * reps) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_mul_of_one_le_right (Int.natCast_nonneg _)
        (by exact_mod_cast pos)) tendsto_natCast_atTop_atTop
    exact tendsto_neg_atTop_atBot.comp h
  have eq : (fun j => Bichar.shift (HJ.seam T j) (e n)) =
      fun (j : ℕ) z => e n (tx (((-((j : ℤ) * reps) : ℤ) : ℝ) * BaseStation.P) 0 + z) := by
    funext j z
    simp [Bichar.shift, HJ.seam, T, mul_assoc, add_comm]
  rw [eq]
  exact (ETracks.tends p).reindex sub

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.ETracks
