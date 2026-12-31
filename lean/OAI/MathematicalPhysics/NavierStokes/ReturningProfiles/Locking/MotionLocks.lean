module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameStatement
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Comparing instantaneous frames

Accuracy is measured in the first frame's local units.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open scoped Analysis.VectorCalculus.FastVector

/-- Closeness across all components of a pair of instantaneous frames.
Used in particular to compare two placements of a slot within the
respective static charts of a matched epoch. -/
public structure Locks (f g : Frame) (s : ℝ) : Prop where
  len : |f.l - g.l| ≤ s * f.l
  rot : ‖f.R - g.R‖ ≤ s
  center : ‖f.c - g.c‖ ≤ s * f.l
  boost : ‖f.u - g.u‖ ≤ s / f.l

public theorem Locks.weaken {f g : Frame} {s t : ℝ} (h : Locks f g s) (hst : s ≤ t) :
    Locks f g t where
  len := h.len.trans (mul_le_mul_of_nonneg_right hst f.pos.le)
  rot := h.rot.trans hst
  center := h.center.trans (mul_le_mul_of_nonneg_right hst f.pos.le)
  boost := h.boost.trans (div_le_div_of_nonneg_right hst f.pos.le)

public lemma norm_transp_diff (A B : R3 →L[ℝ] R3) : ‖transp A - transp B‖ = ‖A - B‖ := by
  rw [show transp A - transp B = transp (A - B) from ((transpCLM ℝ).map_sub A B).symm,
    norm_transp]

/-! ## Moving a pullback

How the pull under a frame (no boost) changes under
a frame perturbation. Use additional derivative control
along a segment. No smallness required. -/

namespace Locks

variable {F G : Frame} {σ r s B : ℝ} {x : R3} {k : ℕ}

public theorem linear_gap (h : Locks F G σ) : ‖F.l • F.R - G.l • G.R‖ ≤ 2 * σ * F.l := by
  rw [← sub_add_sub_cancel _ (F.l • G.R), ← smul_sub, ← sub_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul_of_nonneg F.pos.le, norm_smul, G.rot.op_norm, Real.norm_eq_abs]
  pay [h.len, h.rot, F.pos]

public theorem space_jet_gap (h : Locks F G σ) (hr : 0 ≤ r) :
    JetBoundAt k 1 r (F.space - G.space) x (8 * σ * F.l * (1 + ‖x‖ + r)) := by
  let L := F.l • F.R - G.l • G.R
  rw [show F.space - G.space = fun x => (F.c - G.c) + L x from
    funext fun x => add_sub_add_comm _ _ _ _]
  exact ((JetBoundAt.const _).add (JetBoundAt.clm L)).weaken (by
    pay [show ‖L‖ ≤ _ from h.linear_gap, hr, F.pos, h.rot, h.center])

public theorem space_gap (h : Locks F G σ) (x) :
    ‖F.space x - G.space x‖ ≤ 8 * σ * F.l * (1 + ‖x‖) := by
  simpa only [Pi.sub_apply, add_zero] using (h.space_jet_gap (k := 0) (x := x) (r := 0) le_rfl).norm_le

lemma small_space (hr : 0 ≤ r) (hF : F.l * r ≤ s) : jetSeminorm k 1 r F.space x ≤ s := by
  rw [show F.space = fun x => (F.l • F.R) x + F.c from funext fun _ => add_comm _ _,
    jetSeminorm_add_const (ContinuousLinearMap.contDiff _).contDiffAt]
  refine (jetSeminorm_clm _).trans ?_
  rw [max_eq_right hr, norm_smul_of_nonneg F.pos.le, F.rot.op_norm, mul_one, mul_comm]
  exact hF

public theorem jet_pull_sub {v : R3 → R3} (h : Locks F G σ)
    (hr : 0 ≤ r) (hs : 0 < s) (hF : F.l * r ≤ s) (hG : G.l * r ≤ s)
    (j : JetBoundOn (k + 1) 1 s v (segment ℝ (G.space x) (F.space x)) B) :
    JetBoundAt k 1 r (F.pull v - G.pull v) x
      (16 * (k + 1) * σ * F.l * B * (1 + F.l / s * (1 + ‖x‖ + r))) := by
  have jG := (j _ (left_mem_segment ..)).order (Nat.le_succ k)
  have near := jG.comp' G.smooth_space.contDiffAt (small_space hr hG)
  have gap := j.comp_sub hs G.smooth_space.contDiffAt F.smooth_space.contDiffAt
    (small_space hr hG) (small_space hr hF) (h.space_jet_gap hr).le
  rw [max_self, Real.rpow_one] at gap
  let L := F.l • transp F.R
  let M := G.l • transp G.R
  have nL : ‖L‖ = F.l := by
    unfold L
    rw [norm_smul_of_nonneg F.pos.le, norm_transp, F.rot.op_norm, mul_one]
  have d : ‖L - M‖ ≤ 2 * σ * F.l := by
    unfold L M
    rw [← transp_smul, ← transp_smul, norm_transp_diff]
    exact h.linear_gap
  rw [show F.pull v - G.pull v = fun x =>
    L (v (F.space x) - v (G.space x)) + (L-M) (v (G.space x)) by
      funext y; rw [map_sub, sub_apply, sub_add_sub_cancel]; rfl]
  exact ((gap.map L).add (near.map (L-M))).weaken (by
    pay [hr, hs, d, nL, jG.nonneg, F.pos, h.rot, Nat.cast_nonneg (α := ℝ) k])

end Locks

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
