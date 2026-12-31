module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastDegreeAPIHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPISign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsSlice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoRoughSum

/-!
# Smooth calculus for the seam cutter

The reflection-symmetrized cutter still has smooth-symbol
bounds, with only faint price even globally (by sparsity).
This lets us commute it with the phase just as for an
ordinary isotropic cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix

open Ultra RM Micro Years
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable [BaseAPI] [SymbolAPI] [RoughAPI]

namespace Action.MirrorAction

variable [HPeriod]
variable {I : Type} [Fintype I] [DecidableEq I] [Swap I]
variable {R : Reflection → COp I I} {d : ℕ} {M : Reflection → S3 → Matrix I I ℂ}

omit [SymbolAPI] in
theorem smooth_factor (g : MirrorAction d M R) (b : Budget) :
    Smooth b 1 0 (R .wall ⊚ mirrorOp) := by
  refine ((g.coef .wall).smooth_matrixOp.mono_budget b.base_le).congr (.of_forall ?_)
  intro _
  rw [g.factor, flipOp_wall, colFin_mirrorOp.mul_assoc, mirrorOp_mul_self, MatOp.mul_one]

theorem smooth_wall (g : MirrorAction d M R) {T : Hy (COp I I)} {b A m}
    (h : Smooth b A m T) :
    Smooth b A m (R .wall ⊚ T ⊚ R .wall) := by
  have f := g.smooth_factor b
  have e := (f.mul (SymbolAPI.mirror (SymbolAPI.principal_extract h)).smooth).mul f.dag
  simp only [zero_add, add_zero, one_mul, mul_one] at e
  refine e.congr (.of_forall ?_)
  intro _
  rw [(g.rowFin _).mul_assoc,
    ← rowFin_mirrorOp.mul_assoc, mirrorOp_mul_self, MatOp.one_mul, MatOp.dag_mul,
    g.dag, dag_mirrorOp, (g.rowFin _).mul_assoc, ← (g.colFin _).mul_assoc, colFin_mirrorOp.mul_assoc,
    mirrorOp_mul_self, MatOp.mul_one]

end Action.MirrorAction

namespace Leak
open Action

variable [Request] [Design] [Scene] [Pace] [Span]

theorem smooth_comb_of_base [MirrorOK] (u : Slide)
    (h : Smooth faint 1 0 (combBase u)) :
    Smooth faint 1 0 (comb u) :=
  ((h.add (MirrorOK.wave.smooth_wall h)).smul (1 / 2)).adjust
    ((Budget.Bound.const _).mul_left .rfl) le_rfl

variable [GalaxyAPI] [SpectralAPI]

omit [BaseAPI] [SymbolAPI] in
theorem smooth_comb_term (u : Slide) (i : HPane) :
    Smooth faint 1 0 (film (I := WaveIx) i ⊚ (1 - hicut (seam u (mark i))) ⊚ film i) := by
  have f := smooth_film (I := WaveIx) faint i
  simpa only [zero_add, one_mul] using f.mul ((Smooth.one.sub
    ((principal_hicut (.of_forall (seam_pos u (mark i)))).smooth.mono_budget faint.base_le)).mul f)

variable [Sparse]

omit [BaseAPI] [SymbolAPI] in
theorem smooth_combBase (u : Slide) : Smooth faint 1 0 (combBase u) := by
  unfold combBase
  apply Smooth.hsum_card
  · simpa only [Finset.card_univ, Pane, Fintype.card_fin] using paneCount_faint
  · exact fun i _ => smooth_comb_term u i

theorem smooth_comb [MirrorOK] (u : Slide) : Smooth faint 1 0 (comb u) :=
  smooth_comb_of_base u (smooth_combBase u)

end Leak

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
