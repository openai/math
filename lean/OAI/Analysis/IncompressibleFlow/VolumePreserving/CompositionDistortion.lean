module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
public import OAI.Analysis.VectorCalculus.ScopedInstances
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.Analysis.NormEstimates.Triangle
import OAI.Analysis.Calculus.JetBounds.Derivative
import OAI.Analysis.Calculus.JetBounds.Basic

/-! # Distortion estimates for composition of motions

In particular `Warp.trans` composes bounds exactly multiplicatively.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

namespace VolumePreserving.Motion

open Set Metric
open scoped ContDiff FastVector

section

/-- Warp bounds globally with unit rates (at a single time). -/
def Tame (F : Motion) (t P : ℝ) : Prop :=
  ∀ x, F.Warp t x P 1 1

variable {F G : Motion} {t P l n : ℝ} {x y : R3}

theorem D_congr {s : ℝ} (he : F t = G s) : F.D t = G.D s := congrArg (fderiv ℝ) he

theorem B_congr {s : ℝ} (he : F t = G s) : F.B t = G.B s := by
  funext x; rw [← inverse_D, D_congr he, inverse_D]

theorem Distortion.congr {s : ℝ} (h : F.Distortion t x P l n) (he : F t = G s) :
    G.Distortion s x P l n where
  jetNorm_D k := D_congr he ▸ h.jetNorm_D k
  jetNorm_B k := B_congr he ▸ h.jetNorm_B k

theorem Distortion.move (h : F.Distortion t x P l n) (hp : 0 < P * l)
    {Q l' n' : ℝ} (hl : P * l ≤ Q * l') (hn : P * n ≤ Q * n')
    (hs : closedBall y (Q * l')⁻¹ ⊆ closedBall x (P * l)⁻¹) :
    F.Distortion t y Q l' n' := by
  have hr := inv_anti₀ hp hl
  exact ⟨fun k => (((h.jetNorm_D k).weaken hl).shrink hr).subset hs,
    fun k => (((h.jetNorm_B k).weaken hn).shrink hr).subset hs⟩

namespace Warp
variable (h : F.Warp t x P l n)
include h

theorem symm : F.symm.Warp t (F t x) P n l :=
  ⟨h.one_le, h.one_le_n, h.one_le_l, h.bwd, by simpa using h.fwd⟩

theorem pos : 0 < P := one_pos.trans_le h.one_le
theorem pos_l : 0 < l := one_pos.trans_le h.one_le_l
theorem pos_n : 0 < n := one_pos.trans_le h.one_le_n
theorem one_le_mul : 1 ≤ P * l := one_le_mul_of_one_le_of_one_le h.one_le h.one_le_l
theorem pos_mul : 0 < P * l := one_pos.trans_le h.one_le_mul
theorem center : x ∈ closedBall x (P * l)⁻¹ :=
  mem_closedBall_self (inv_pos.mpr h.pos_mul).le

theorem congr {s : ℝ} (he : F t = G s) : G.Warp s x P l n :=
  ⟨h.one_le, h.one_le_l, h.one_le_n, h.fwd.congr he,
    he ▸ h.bwd.congr (symm_eq_of_eq he)⟩

theorem weaken {Q l' n' : ℝ} (hp : 1 ≤ Q) (hl : 1 ≤ l') (hn : 1 ≤ n')
    (hl' : P * l ≤ Q * l') (hn' : P * n ≤ Q * n') : F.Warp t x Q l' n' :=
  ⟨hp, hl, hn,
    h.fwd.move h.pos_mul hl' hn' (closedBall_subset_closedBall (inv_anti₀ h.pos_mul hl')),
    h.bwd.move h.symm.pos_mul hn' hl'
      (closedBall_subset_closedBall (inv_anti₀ h.symm.pos_mul hn'))⟩

theorem mono {Q : ℝ} (hp : P ≤ Q) : F.Warp t x Q l n :=
  h.weaken (h.one_le.trans hp) h.one_le_l h.one_le_n
    (mul_le_mul_of_nonneg_right hp h.pos_l.le)
    (mul_le_mul_of_nonneg_right hp h.pos_n.le)

theorem jetNorm_D (k : ℕ) : JetBoundAt k 2 (P * l)⁻¹ (F.D t) x (P * l) :=
  h.fwd.jetNorm_D k x h.center

theorem jetNorm_B (k : ℕ) : JetBoundAt k 2 (P * l)⁻¹ (F.B t) x (P * n) :=
  h.fwd.jetNorm_B k x h.center

theorem norm_D : ‖F.D t x‖ ≤ P * l := (h.jetNorm_D 0).norm_le
theorem norm_B : ‖F.B t x‖ ≤ P * n := (h.jetNorm_B 0).norm_le

theorem fderiv_B : ‖fderiv ℝ (F.B t) x‖ ≤ (P * n) * (P * l) := by
  simpa [div_eq_mul_inv] using (h.jetNorm_B 1).fderiv_le (inv_pos.mpr h.pos_mul) le_rfl

theorem jetSeminorm_le (hy : y ∈ closedBall x (P * l)⁻¹) (k : ℕ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ (P * l)⁻¹) :
    jetSeminorm k 2 r (F t) y ≤ r * (P * l) := by
  refine (jetSeminorm_mono (Nat.le_succ k) le_rfl le_rfl).trans (jetSeminorm_le_fderiv.trans ?_)
  rw [max_eq_right hr]
  exact mul_le_mul_of_nonneg_left ((h.fwd.jetNorm_D k y hy).shrink hr').le hr

theorem dist_le (hy : y ∈ closedBall x (P * l)⁻¹) :
    dist (F t y) (F t x) ≤ (P * l) * dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le (fun y _ => F.diff t y)
    (fun y hy => (h.fwd.jetNorm_D 0 y hy).norm_le) h.center hy

theorem min_dist_le (y : R3) :
    min (dist (F t y) (F t x)) 1 ≤ (P * l) * dist y x := by
  rcases le_total (dist y x) (P * l)⁻¹ with a|a
  · exact min_le_of_left_le (h.dist_le a)
  · exact min_le_of_right_le ((inv_le_iff_one_le_mul₀' h.pos_mul).mp a)

theorem min_dist_le_back (y : R3) :
    min (dist y x) 1 ≤ (P * n) * dist (F t y) (F t x) := by
  simpa using h.symm.min_dist_le (F t y)

variable {Q l' n' : ℝ}

private theorem trans_aux (g : G.Warp t (F t x) Q l' n') :
    (F.trans G).Distortion t x (P * Q) (l * l') (n * n') := by
  suffices H : ∀ k, ∀ y ∈ closedBall x (P * Q * (l * l'))⁻¹,
      JetBoundAt k 2 (P * Q * (l * l'))⁻¹ ((F.trans G).D t) y (P * Q * (l * l')) ∧
      JetBoundAt k 2 (P * Q * (l * l'))⁻¹ ((F.trans G).B t) y (P * Q * (n * n'))
    from ⟨fun k y hy => (H k y hy).1, fun k y hy => (H k y hy).2⟩
  rw [mul_mul_mul_comm P Q l l', mul_mul_mul_comm P Q n n']
  intro k y hy
  have hr := inv_anti₀ h.pos_mul (le_mul_of_one_le_right h.pos_mul.le g.one_le_mul)
  have hr0 := inv_pos.mpr (mul_pos h.pos_mul g.pos_mul)
  have he : (P * l * (Q * l'))⁻¹ * (P * l) = (Q * l')⁻¹ := by
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ h.pos_mul.ne', mul_one]
  have hy' := closedBall_subset_closedBall hr hy
  have hz : F t y ∈ closedBall (F t x) (Q * l')⁻¹ := by
    apply (h.dist_le hy').trans
    rw [mul_comm, ← he]
    exact mul_le_mul_of_nonneg_right hy h.pos_mul.le
  have hs := F.finiteAt t k y
  have hj := (h.jetSeminorm_le hy' k hr0.le hr).trans he.le
  constructor
  · rw [funext (D_trans F G t)]
    refine (((g.fwd.jetNorm_D k _ hz).comp' hs hj).mul
      ((h.fwd.jetNorm_D k _ hy').shrink hr)).weaken ?_
    exact (mul_comm ..).le
  · rw [funext (B_trans F G t)]
    exact ((h.fwd.jetNorm_B k _ hy').shrink hr).mul ((g.fwd.jetNorm_B k _ hz).comp' hs hj)

/-- Composition with no loss. -/
theorem trans (g : G.Warp t (F t x) Q l' n') :
    (F.trans G).Warp t x (P * Q) (l * l') (n * n') where
  one_le := one_le_mul_of_one_le_of_one_le h.one_le g.one_le
  one_le_l := one_le_mul_of_one_le_of_one_le h.one_le_l g.one_le_l
  one_le_n := one_le_mul_of_one_le_of_one_le h.one_le_n g.one_le_n
  fwd := trans_aux h g
  bwd := by
    rw [symm_trans, trans_apply, mul_comm P, mul_comm n, mul_comm l]
    apply trans_aux g.symm
    rw [symm_apply_apply]
    exact h.symm

private theorem dilate_aux (hQ : 1 ≤ Q) {c : ℝ} (hc : c ≠ 0) (hb : |c⁻¹| ≤ Q) :
    (F.dilate c).Distortion t (c • x) (P * Q) l n := by
  have hp := one_pos.trans_le hQ
  have hr := inv_pos.mpr (mul_pos (mul_pos h.pos hp) h.pos_l)
  have he : ‖c⁻¹‖ * (P * Q * l)⁻¹ ≤ (P * l)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right hb hr.le).trans ?_
    rw [mul_comm P Q, mul_assoc, mul_inv, mul_inv_cancel_left₀ hp.ne']
  have hz : MapsTo (fun y => c⁻¹ • y) (closedBall (c • x) (P * Q * l)⁻¹)
      (closedBall x (P * l)⁻¹) := by
    intro y hy
    rw [mem_closedBall, ← inv_smul_smul₀ hc x, dist_smul₀]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans he
  let L := c⁻¹ • ContinuousLinearMap.id ℝ R3
  have hL : ‖L‖ * (P * Q * l)⁻¹ ≤ (P * l)⁻¹ := by simpa [L, norm_smul] using he
  have hPQ := le_mul_of_one_le_right h.pos.le hQ
  constructor
  · intro k y hy
    rw [show (F.dilate c).D t = _ from funext (fun x => F.D_dilate t x hc)]
    exact ((h.fwd.jetNorm_D k _ (hz hy)).precomp L hL).weaken
      (mul_le_mul_of_nonneg_right hPQ h.pos_l.le)
  · intro k y hy
    rw [show (F.dilate c).B t = _ from funext (fun x => F.B_dilate t x hc)]
    exact ((h.fwd.jetNorm_B k _ (hz hy)).precomp L hL).weaken
      (mul_le_mul_of_nonneg_right hPQ h.pos_n.le)

theorem dilate (hQ : 1 ≤ Q) {c : ℝ} (hc : c ≠ 0) (hb : |c⁻¹| ≤ Q) :
    (F.dilate c).Warp t (c • x) (P * Q) l n where
  one_le := one_le_mul_of_one_le_of_one_le h.one_le hQ
  one_le_l := h.one_le_l
  one_le_n := h.one_le_n
  fwd := dilate_aux h hQ hc hb
  bwd := by
    rw [symm_dilate, F.dilate_apply hc, inv_smul_smul₀ hc]
    exact dilate_aux h.symm hQ hc hb

end Warp

namespace Tame

variable {Q : ℝ}
variable (h : F.Tame t P)
include h

theorem one_le : 1 ≤ P := (h 0).one_le
theorem pos : 0 < P := (h 0).pos

theorem symm : F.symm.Tame t P := by
  intro x; simpa using (h (F.symm t x)).symm

theorem congr {s : ℝ} (he : F t = G s) : G.Tame s P := fun x => (h x).congr he

theorem mono (hp : P ≤ Q) : F.Tame t Q := fun x => (h x).mono hp

theorem trans (g : G.Tame t Q) : (F.trans G).Tame t (P * Q) := by
  intro x; simpa using (h x).trans (g _)

theorem jetNorm_D (k : ℕ) (x : R3) : JetBoundAt k 2 P⁻¹
    (F.D t) x P := by simpa using (h x).jetNorm_D k

theorem jetNorm_B (k : ℕ) (x : R3) : JetBoundAt k 2 P⁻¹
    (F.B t) x P := by simpa using (h x).jetNorm_B k

theorem norm_D (x : R3) : ‖F.D t x‖ ≤ P := (h.jetNorm_D 0 x).norm_le
theorem norm_B (x : R3) : ‖F.B t x‖ ≤ P := (h.jetNorm_B 0 x).norm_le

theorem dist_le (x y : R3) : dist (F t x) (F t y) ≤ P * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => F.diff t x)
    (fun x _ => h.norm_D x) (mem_univ _) (mem_univ _)

theorem dist_le_back (x y : R3) : dist x y ≤ P * dist (F t x) (F t y) := by
  simpa using h.symm.dist_le (F t x) (F t y)

theorem D_lip (x y : R3) :
    ‖F.D t x - F.D t y‖ ≤ P ^ 2 * dist x y := by
  have g : JetBoundOn 1 2 P⁻¹ (F.D t) univ P := fun x _ => h.jetNorm_D 1 x
  simpa [dist_eq_norm, sq] using g.norm_sub_le (inv_pos.mpr h.pos) le_rfl convex_univ
    (mem_univ x) (mem_univ y)

theorem D_sub (x y : R3) :
    ‖F.D t x - F.D t y‖ ≤ 2 * P ^ 2 * min (dist x y) 1 := by
  rcases le_total (dist x y) 1 with g|g
  · rw [min_eq_left g, mul_assoc]
    exact (h.D_lip x y).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [min_eq_right g, mul_one]
    have hp : P ≤ P ^ 2 := le_self_pow₀ h.one_le (by decide)
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((h.norm_D x).trans hp) ((h.norm_D y).trans hp))

end Tame

/-- Global forward and inverse jets of `D` imply tame distortion. -/
private theorem distortion_of_D {Q : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (h : ∀ k y, JetBoundAt k 2 P⁻¹ (F.D t) y Q)
    (g : ∀ k y, JetBoundAt k 2 P⁻¹ (F.symm.D t) y Q) :
    F.Distortion t x (P * Q) 1 1 := by
  have hp := one_pos.trans_le hP
  have hq := one_pos.trans_le hQ
  have hle := le_mul_of_one_le_left hq.le hP
  have hr := inv_anti₀ hp (le_mul_of_one_le_right hp.le hQ)
  constructor
  · simp only [mul_one]; exact fun k y _ => ((h k y).shrink hr).weaken hle
  · simp only [mul_one]
    intro k y _
    have hs := F.finiteAt t k y
    refine ((g k _).comp' hs ?_).weaken hle
    refine (jetSeminorm_mono (Nat.le_succ k) le_rfl le_rfl).trans (jetSeminorm_le_fderiv.trans ?_)
    refine (mul_le_mul_of_nonneg_left ((h k y).shrink hr).le (le_max_left ..)).trans ?_
    rw [max_eq_right (inv_pos.mpr (mul_pos hp hq)).le, mul_inv, mul_assoc,
      inv_mul_cancel₀ hq.ne', mul_one]

theorem tame_of_D {Q : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (h : ∀ k y, JetBoundAt k 2 P⁻¹ (F.D t) y Q)
    (g : ∀ k y, JetBoundAt k 2 P⁻¹ (F.symm.D t) y Q) :
    F.Tame t (P * Q) :=
  fun _ => ⟨one_le_mul_of_one_le_of_one_le hP hQ, le_rfl, le_rfl,
    distortion_of_D hP hQ h g, distortion_of_D hP hQ g h⟩

theorem tame_refl (t : ℝ) : refl.Tame t 1 := by
  have h (k : ℕ) (y) : JetBoundAt k 2 (1 : ℝ)⁻¹ (refl.D t) y 1 := by
    rw [funext (D_refl t)]
    exact (JetBoundAt.const _).weaken ContinuousLinearMap.norm_id_le
  simpa using tame_of_D le_rfl le_rfl h h

theorem Bound.spatial (h : F.Bound P) (t : ℝ) (k : ℕ) (x : R3) :
    JetBoundAt k 2 P⁻¹ (fun y => F t y - y) x P :=
  (h.jetNorm k (t, x)).slice_right

private theorem Bound.center (h : F.Bound P) (t : ℝ) (k : ℕ) (x : R3) :
    JetBoundAt k 2 P⁻¹ (fun y => F t y - F t x) x (2 * P) := by
  have hs := (contDiff_infty.mp F.smooth_track k).contDiffAt (x := (t, x))
  have g : JetBoundAt k 2 P⁻¹ (fun y => F.track y - F.track (t, x)) (t, x) (2 * P) :=
    ⟨hs.sub contDiffAt_const, (jetNorm_center hs).trans_le (h.track_jetNorm ..)⟩
  exact g.slice_right.snd

theorem Bound.spatial_jetSeminorm (h : F.Bound P) (t : ℝ) (k : ℕ) (x : R3) :
    jetSeminorm k 2 P⁻¹ (F t) x ≤ 2 * P := by
  rw [← jetNorm_center (F.finiteAt t k _)]
  exact (h.center ..).le

theorem Bound.jetNorm_D (h : F.Bound P) (t : ℝ) (k : ℕ) (x : R3) :
    JetBoundAt k 2 (4 * P)⁻¹ (F.D t) x (8 * P ^ 2) := by
  have w := (h.center t (k + 1) x).fderiv_quarter (inv_pos.mpr h.pos)
  rw [show fderiv ℝ (fun y => F t y - F t x) = F.D t from
    funext fun _ => fderiv_sub_const _] at w
  rw [div_inv_eq_mul] at w
  convert w using 1 <;> ring

theorem Bound.tame (h : F.Bound P) (t : ℝ) : F.Tame t (32 * P ^ 3) := by
  rw [show 32 * P ^ 3 = (4 * P) * (8 * P ^ 2) by ring]
  exact tame_of_D (one_le_mul_of_one_le_of_one_le (by norm_num) h.one_le)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.one_le))
    (h.jetNorm_D t) (h.symm.jetNorm_D t)

/-! ## Comparison of two trajectories -/

variable {Q : ℝ}

theorem Cone.congr {s : ℝ} (h : F.Cone t x y P l) (he : F t = G s) :
    G.Cone s x y P l := by
  unfold Cone; rw [← he, ← D_congr he]; exact h

theorem Cone.weaken {l' : ℝ} (h : F.Cone t x y P l) (hle : P * l ≤ Q * l') :
    F.Cone t x y Q l' := by
  intro v; exact (h v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle (by positivity)) dist_nonneg)

theorem Cone.mono (h : F.Cone t x y P l) (hl : 0 ≤ l) (hp : P ≤ Q) :
    F.Cone t x y Q l := h.weaken (mul_le_mul_of_nonneg_right hp hl)

theorem Tame.cone (h : F.Tame t P) (x y : R3) :
    F.Cone t x y (P ^ 3) 1 := by
  intro v
  have hD : ‖F.D t x - F.D t y‖ ≤ P ^ 3 * dist (F t x) (F t y) := by
    refine (h.D_lip x y).trans ?_
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.dist_le_back x y) (sq_nonneg _)
  rw [mul_one, mul_assoc]
  exact comp_bound (le_max_left ..) hD

theorem Cone.dilate (h : F.Cone t x y P l) (hp : 0 ≤ P * l)
    {c : ℝ} (hc : c ≠ 0) (hb : |c⁻¹| ≤ Q) :
    (F.dilate c).Cone t (c • x) (c • y) (P * Q) l := by
  intro v
  simp only [F.D_dilate _ _ hc, F.dilate_apply hc, inv_smul_smul₀ hc, dist_smul₀]
  refine (h v).trans ?_
  have he : 1 ≤ Q * ‖c‖ :=
    (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hc)).mp (by simpa using hb)
  rw [mul_right_comm P, ← mul_assoc _ (P * l), mul_assoc _ Q, ← mul_assoc Q]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left dist_nonneg he) (by positivity)

/-- Two-step telescoping estimate, with prefixes at `x` and suffixes at `y`. -/
theorem cone_split (F G : Motion) (t : ℝ) (x y : R3) (v : R3 →L[ℝ] ℝ) :
    ‖v.comp ((F.trans G).D t x - (F.trans G).D t y)‖ ≤
      ‖v.comp (G.D t (F t x) - G.D t (F t y))‖ * ‖F.D t x‖ +
      ‖(v.comp (G.D t (F t y))).comp (F.D t x - F.D t y)‖ := by
  rw [D_trans, D_trans, ← sub_add_sub_cancel _ (G.D t (F t y) * F.D t x), ← sub_mul,
    ← mul_sub, v.comp_add]
  exact (norm_add_le ..).trans
    (add_le_add ((v.comp (G.D t (F t x) - G.D t (F t y))).opNorm_comp_le (F.D t x)) le_rfl)

/-- Stability under a final tame motion. -/
theorem Cone.post (c : F.Cone t x y P l) (h : F.Warp t x P l n) (g : G.Tame t Q) :
    (F.trans G).Cone t x y (P * (Q ^ 3 + Q ^ 2)) l := by
  intro v
  set A := max ‖v‖ ‖v.comp ((F.trans G).D t y)‖
  have hv : ‖v‖ ≤ A := le_max_left ..
  have ha : 0 ≤ A := (norm_nonneg v).trans hv
  have hq := g.pos
  let w := v.comp (G.D t (F t y))
  have hw : max ‖w‖ ‖w.comp (F.D t y)‖ ≤ A * Q := by
    refine max_le (comp_bound hv (g.norm_D _))
      (le_trans ?_ (le_mul_of_one_le_right ha g.one_le))
    unfold A; rw [D_trans]; exact le_max_right ..
  set d := dist ((F.trans G) t x) ((F.trans G) t y)
  have hd : dist (F t x) (F t y) ≤ Q * d := g.dist_le_back ..
  have hp := h.pos_mul
  refine (cone_split ..).trans ?_
  calc
    _ ≤ (A * (Q ^ 2 * (Q * d))) * (P * l) + A * Q * (P * l) * (Q * d) := by
      apply add_le_add
      · refine mul_le_mul
          (comp_bound hv ((g.D_lip _ _).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))))
          h.norm_D (norm_nonneg _) (by unfold d; positivity)
      · exact (c w).trans (mul_le_mul (mul_le_mul_of_nonneg_right hw hp.le) hd
          dist_nonneg (by positivity))
    _ = _ := by ring

/-- Stability under an initial tame motion. We assume that the backward rate at
the active point does not exceed the forward rate at the test point. -/
theorem Cone.pre (c : G.Cone t (F t x) (F t y) P l) (h : F.Tame t Q)
    {l' : ℝ} (g : G.Warp t (F t y) P l' n) (hle : n ≤ l) :
    (F.trans G).Cone t x y (P * (Q ^ 2 + 2 * Q ^ 4)) l := by
  intro v
  set A := max ‖v‖ ‖v.comp ((F.trans G).D t y)‖
  have hv : ‖v‖ ≤ A := le_max_left ..
  have ha : 0 ≤ A := (norm_nonneg v).trans hv
  have hq := h.pos
  have hp := g.pos
  have hl := g.pos_n.trans_le hle
  let w := v.comp (G.D t (F t y))
  have hw : ‖w‖ ≤ A * Q := by
    have e : G.D t (F t y) = (F.trans G).D t y * F.B t y := by
      rw [D_trans, mul_assoc, D_mul_B, mul_one]
    unfold w
    rw [e]
    change ‖(v.comp ((F.trans G).D t y)).comp (F.B t y)‖ ≤ _
    exact comp_bound (le_max_right ..) (h.norm_B y)
  set d := dist ((F.trans G) t x) ((F.trans G) t y)
  have hd0 : 0 ≤ d := dist_nonneg
  have hd : min (dist x y) 1 ≤ Q * P * l * d := by
    refine (((h y).trans g).min_dist_le_back x).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hd0
  refine (cone_split ..).trans ?_
  calc
    _ ≤ A * Q * (P * l) * d * Q + A * Q * (2 * Q ^ 2 * (Q * P * l * d)) := by
      apply add_le_add
      · have hz : max ‖v‖ ‖w‖ ≤ A * Q :=
          max_le (hv.trans (le_mul_of_one_le_right ha h.one_le)) hw
        refine mul_le_mul ((c v).trans ?_) (h.norm_D x) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity)) hd0
      · exact comp_bound hw ((h.D_sub x y).trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    _ = _ := by ring

end

/-! ## Additional transformations -/

theorem dilate_trans (F G : Motion) {c : ℝ} (hc : c ≠ 0) :
    (F.trans G).dilate c = (F.dilate c).trans (G.dilate c) :=
  ext fun _ _ => by simp only [trans_apply, dilate_apply _ hc, inv_smul_smul₀ hc]

theorem dilate_dilate (F : Motion) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (F.dilate a).dilate b = F.dilate (b * a) :=
  ext fun _ _ => by rw [dilate_apply _ hb, dilate_apply _ ha, dilate_apply _ (mul_ne_zero hb ha),
    mul_inv_rev, smul_smul, smul_smul]

theorem dilate_one (F : Motion) : F.dilate 1 = F :=
  ext fun _ _ => by simp [dilate_apply _ one_ne_zero]

theorem refl_dilate (a : ℝ) : refl.dilate a = refl := by
  by_cases ha : a = 0
  · rw [dilate, dite_eq_left ha]
  exact ext fun _ _ => by simp [dilate_apply _ ha, smul_inv_smul₀ ha]

variable (F G : Motion) (O P : R3 ≃ₗᵢ[ℝ] R3)

theorem trans_conjOrtho :
    (F.trans G).conjOrtho O = (F.conjOrtho O).trans (G.conjOrtho O) :=
  Motion.ext fun _ _ => by simp [conjOrtho_apply]

theorem refl_conjOrtho : refl.conjOrtho O = refl :=
  Motion.ext fun _ _ => O.apply_symm_apply _

theorem conjOrtho_conjOrtho :
    (F.conjOrtho O).conjOrtho P = F.conjOrtho (O.trans P) := rfl

variable {F} {r c : ℝ}

theorem SupportedIn.conjOrtho_closedBall (h : F.SupportedIn (closedBall 0 r)) :
    (F.conjOrtho O).SupportedIn (closedBall 0 r) :=
  (h.conjOrtho O).mono (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)

theorem SupportedIn.dilate_closedBall (h : F.SupportedIn (closedBall 0 r)) (hc : 0 ≤ c) :
    (F.dilate c).SupportedIn (closedBall 0 (c * r)) := by
  apply (h.dilate c).mono
  rintro _ ⟨x, hx, rfl⟩
  simpa [norm_smul, abs_of_nonneg hc] using mul_le_mul_of_nonneg_left hx hc

variable {t Q l n : ℝ} {x : R3}

private theorem orthoJet {k : ℕ} {A : ℝ} {f : R3 → Mat 3 3}
    (h : JetBoundOn k 2 r f (closedBall x r) A) :
    JetBoundOn k 2 r (fun y => O.toLinearIsometry.toContinuousLinearMap ∘L
      f (O.symm y) ∘L O.symm.toLinearIsometry.toContinuousLinearMap)
      (closedBall (O x) r) A := by
  intro y hy
  let L := O.symm.toLinearIsometry.toContinuousLinearMap
  let N := O.toLinearIsometry.toContinuousLinearMap
  have hL : ‖L‖ = 1 := LinearIsometry.norm_toContinuousLinearMap _
  have hN : ‖N‖ = 1 := LinearIsometry.norm_toContinuousLinearMap _
  have hm : O.symm y ∈ closedBall x r := by
    rwa [mem_closedBall, ← O.isometry.dist_eq, O.apply_symm_apply]
  have g := (JetBoundAt.const N).clm_comp (((h _ hm).precomp L
    (show ‖L‖*r ≤ r by rw [hL, one_mul])).clm_comp (JetBoundAt.const L))
  rw [hL, hN, mul_one, one_mul] at g
  exact g

theorem Distortion.conjOrtho (h : F.Distortion t x Q l n) :
    (F.conjOrtho O).Distortion t (O x) Q l n := by
  have d (G : Motion) : (G.conjOrtho O).D t =
      fun y => O.toLinearIsometry.toContinuousLinearMap ∘L
        G.D t (O.symm y) ∘L O.symm.toLinearIsometry.toContinuousLinearMap :=
    funext (fderiv_conjugation G O.toContinuousLinearEquiv t)
  constructor
  · intro k; rw [d]; exact orthoJet O (h.jetNorm_D k)
  · intro k
    unfold B
    simp only [symm_conjOrtho, d, conjOrtho_apply, O.symm_apply_apply]
    exact orthoJet O (h.jetNorm_B k)

theorem Warp.conjOrtho (h : F.Warp t x Q l n) :
    (F.conjOrtho O).Warp t (O x) Q l n :=
  ⟨h.one_le, h.one_le_l, h.one_le_n, h.fwd.conjOrtho O, by
    rw [symm_conjOrtho, conjOrtho_apply, O.symm_apply_apply]
    exact h.bwd.conjOrtho O⟩

theorem Tame.conjOrtho (h : F.Tame t Q) : (F.conjOrtho O).Tame t Q := by
  intro y
  simpa using (h (O.symm y)).conjOrtho O

private theorem tame_bound_aux {A : ℝ} (h : F.Tame t Q)
    (hr : 0 ≤ r) (hs : F.SupportedIn (closedBall 0 r))
    (hq : Q ≤ A) (ha : 2 * r + 2 ≤ A) (k : ℕ) (p : ℝ × R3) :
    JetBoundAt k 2 (1 / A) (F.freeze t).disp p A := by
  let x := p.2
  have hx : ‖F t x - x‖ ≤ 2 * r := by
    by_cases hm : x ∈ closedBall 0 r
    · have h' := hs.mapsTo t hm
      simp only [mem_closedBall, dist_zero_right] at hm h'
      rw [two_mul]
      exact (norm_sub_le ..).trans (add_le_add h' hm)
    rw [hs t x hm, sub_self, norm_zero]
    positivity
  have hd := F.finiteAt t k x
  have hj : JetBoundAt k 2 Q⁻¹ (fun y => F t y - y) x A := by
    refine ⟨hd.sub contDiffAt_id, ?_⟩
    rw [jetNorm_eq]
    refine le_trans (add_le_add hx ((jetSeminorm_sub hd contDiffAt_id).trans ?_)) ha
    refine le_trans (add_le_add ?_ (jetSeminorm_id.trans (max_le zero_le_one
      (inv_le_one_of_one_le₀ h.one_le)))) (show (1 : ℝ) + 1 ≤ 2 by norm_num)
    refine ((h x).jetSeminorm_le (h x).center k (inv_nonneg.mpr h.pos.le)
      (by rw [mul_one])).trans ?_
    rw [mul_one, inv_mul_cancel₀ h.pos.ne']
  refine hj.precomp (z := p) (ContinuousLinearMap.snd ℝ ℝ R3) ?_
  have hp := h.pos.trans_le hq
  refine le_trans (mul_le_of_le_one_left (by positivity) ?_) ?_
  · exact ContinuousLinearMap.norm_snd_le ℝ ℝ R3
  · rw [← one_div]; exact one_div_le_one_div_of_le h.pos hq

theorem Tame.bound {A : ℝ} (h : F.Tame t Q)
    (hr : 0 ≤ r) (hs : F.SupportedIn (closedBall 0 r))
    (hq : Q ≤ A) (ha : 2 * r + 2 ≤ A) :
    (F.freeze t).Bound A :=
  ⟨h.one_le.trans hq, tame_bound_aux h hr hs hq ha, tame_bound_aux h.symm hr hs.symm hq ha⟩

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
