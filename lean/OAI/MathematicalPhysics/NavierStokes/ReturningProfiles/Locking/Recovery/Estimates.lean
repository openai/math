module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.MotionLocks
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalRecovery.Radial
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.RealDiffRules.DifferenceEstimates

/-! # Spatial estimates for comparing two epoch panels

A two-point price (paying for normalized discrepancies **and** for the field
before differencing). Motion-of-evaluation and frame bills.
-/

open OAI.Analysis.AsymptoticField
open SeparatedParameters OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Recovery

open scoped Analysis.VectorCalculus.FastVector

open StableCascade.PhysicalRecovery
open Analysis.AsymptoticField.Tropical.Trop (Trigger)

attribute [local trop_rule] radial_pos

@[local trop_rule]
lemma length_pos (f : Frame) : Trigger f.l (0 < f.l) := f.pos

/-- Paired value estimate with gap budget `σ`. -/
structure Price (σ : ℝ) (x y : R3) (M : ℝ) : Prop where
  gap : 0 ≤ σ
  first : ‖x‖ ≤ M
  diff : ‖x - y‖ ≤ σ * M

namespace Price

variable {σ M N : ℝ} {x y x' y' : R3}

lemma second (h : Price σ x y M) : ‖y‖ ≤ M + σ * M := by
  refine (norm_le_norm_sub_add y x).trans ?_
  rw [norm_sub_rev, add_comm]
  exact add_le_add h.first h.diff

lemma payTo (h : Price σ x y M) (hle : M ≤ N) : Price σ x y N :=
  ⟨h.gap, h.first.trans hle, h.diff.trans (mul_le_mul_of_nonneg_left hle h.gap)⟩

lemma zero (h : 0 ≤ σ) : Price σ 0 0 0 :=
  ⟨h, by simp, by simp⟩

lemma add (h : Price σ x y M) (k : Price σ x' y' N) :
    Price σ (x + x') (y + y') (M + N) := by
  refine ⟨h.gap, norm_add_le_of_le h.first k.first, ?_⟩
  rw [add_sub_add_comm, mul_add]
  exact norm_add_le_of_le h.diff k.diff

lemma neg (h : Price σ x y M) : Price σ (-x) (-y) M :=
  ⟨h.gap, by rw [norm_neg]; exact h.first, by rw [neg_sub_neg, norm_sub_rev]; exact h.diff⟩

lemma sub (h : Price σ x y M) (k : Price σ x' y' N) :
    Price σ (x - x') (y - y') (M + N) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma sum {s : Finset ℕ} {X Y : ℕ → R3} (hσ : 0 ≤ σ) (h : ∀ j ∈ s, Price σ (X j) (Y j) M) :
    Price σ (∑ j ∈ s, X j) (∑ j ∈ s, Y j) (s.card * M) := by
  refine ⟨hσ, ?_, ?_⟩
  · exact (norm_sum_le_of_le _ (fun j hj => (h j hj).first)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  rw [← Finset.sum_sub_distrib, mul_left_comm]
  exact (norm_sum_le_of_le _ (fun j hj => (h j hj).diff)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul])

end Price

/-! ## Frame estimates

Convert paired bounds between local (age) frames and static (epoch)
charts, including motion of evaluation points. As usual no boost for a
*piece* of the velocity, or for an error.

We use `x : R3` in age coordinates, `X : R3` in the epoch. Thus
`X = f.space x`, where `f` is the placement. Primed or second variables
will generally be for the second history. We only pay radial weights in
the first chart.
-/

open StableCascade.PhysicalCascade Analysis.AsymptoticField.Tropical

variable [Scale] [p : Params]

/-- Smaller budget on frame gaps than on displacement of sample points. -/
structure FramePair (i : ℕ) (σ : ℝ) (f g : Frame) : Prop where
  nonneg : 0 ≤ σ
  le : σ ≤ 1
  locks : Locks f g (σ / high 951.05 i)

namespace FramePair

variable {i : ℕ} [sep : Separated p] [Funded i]
variable {σ : ℝ} {f g : Frame} (h : FramePair i σ f g)
variable {X X' x : R3} {M : ℝ}

include h

lemma scale : f.l ≤ 2 * g.l := by
  have small : |f.l - g.l| ≤ f.l / 2 := h.locks.len.trans (by bank [h.le])
  linarith only [(abs_le.mp small).2]

open scoped Analysis.AsymptoticField.RealDiffRules

lemma place_error (x : R3) :
    ‖f.space x - g.space x‖ ≤ σ / high 951 i * (f.l * d x) := by
  unfold d
  exact (h.locks.space_gap x).trans (by bank [h.nonneg])

lemma from_epoch (X X' : R3) :
    dist (f.symm.space X) (g.symm.space X') ≤
      8 * (σ / high 951 i * d (f.symm.space X) + dist X X' / f.l) := by
  have e := g.dist_space (f.symm.space X) (g.symm.space X')
  have b := h.place_error (f.symm.space X)
  rw [Frame.space_space_symm] at b e
  rw [← dist_eq_norm, dist_comm] at b
  bank [dist_triangle (g.space (f.symm.space X)) X X', b, e, h.scale, h.nonneg]

variable {u v : R3 → R3}

lemma send (q : Price σ (u (f.symm.space X)) (v (g.symm.space X')) M) :
    Price σ (f.symm.pull u X) (g.symm.pull v X') (high 951.12 i * M / f.l) := by
  rw [Frame.pull, Frame.pull, Frame.l_symm, Frame.l_symm, Frame.R_symm,
    Frame.R_symm, transp_transp, transp_transp]
  refine ⟨h.nonneg, ?_, ?_⟩
  · bank [f.rot.op_norm, q.first]
  · bank [f.rot.op_norm, g.rot.op_norm, q.first, q.second, q.diff, h.nonneg, h.le,
      h.locks.len, h.locks.rot, h.scale]

lemma send_twice (q : Price σ (u (f.symm.space X)) (v (g.symm.space X')) M) :
    Price σ (f.symm.vort u X) (g.symm.vort v X') (high 951.15 i * M / f.l ^ 2) := by
  rw [Frame.vort, Frame.vort, sq, sq g.symm.l, mul_smul, mul_smul g.symm.l]
  change Price σ (f.l⁻¹ • f.symm.pull _ _) (g.l⁻¹ • g.symm.pull _ _) _
  have t := h.send q
  refine ⟨h.nonneg, ?_, ?_⟩
  · bank [t.first, q.first]
  · bank [t.second, t.diff, q.first, h.nonneg, h.le, h.locks.len, h.scale]

variable {y : R3}

lemma receive (q : Price σ (u (f.space x)) (v (g.space y)) M) :
    Price σ (f.pull u x) (g.pull v y) (high 951.12 i * M * f.l) := by
  have r : ‖transp f.R - transp g.R‖ ≤ σ / high 951.05 i := by
    rw [norm_transp_diff]
    exact h.locks.rot
  rw [Frame.pull, Frame.pull]
  refine ⟨h.nonneg, ?_, ?_⟩
  · bank [f.rot.transpose.op_norm, q.first]
  · bank [f.rot.transpose.op_norm, g.rot.transpose.op_norm, q.first, q.second, q.diff,
      h.nonneg, h.le, h.locks.len, r]

lemma receive_twice (q : Price σ (u (f.space x)) (v (g.space y)) M) :
    Price σ (f.vort u x) (g.vort v y) (high 951.15 i * M * f.l ^ 2) := by
  rw [Frame.vort, Frame.vort, sq, sq g.l, mul_smul, mul_smul g.l]
  change Price σ (f.l • f.pull _ _) (g.l • g.pull _ _) _
  have t := h.receive q
  refine ⟨h.nonneg, ?_, ?_⟩
  · bank [t.first, q.first]
  · bank [t.second, t.diff, q.first, h.nonneg, h.le, h.locks.len]

end FramePair
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Recovery
