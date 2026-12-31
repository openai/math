module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.FrameAlg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Local geometry of the frame flow

Matrix rates, field smoothness, parallel transport,
and a launch rotation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

variable {s : Set ℝ}

section
variable {m n p : ℕ}

def column (j : Fin n) : Mat m n →L[ℝ] V m :=
  ContinuousLinearMap.pi fun i => entryL i j

namespace Rate

lemma pi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f v : ℝ → ι → E}
    (h : ∀ i, Rate s (fun t => f t i) (fun t => v t i)) : Rate s f v :=
  fun t ht => hasDerivWithinAt_pi.mpr fun i => h i t ht

variable {A dA : ℝ → Mat m n}

lemma col (h : Rate s A dA) (j) :
    Rate s (fun t => (A t).col j) (fun t => (dA t).col j) :=
  h.clm (column j)

lemma matrix (h : ∀ i j, Rate s (fun t => A t i j) (fun t => dA t i j)) :
    Rate s A dA :=
  pi (f := fun t i j => A t i j) (v := fun t i j => dA t i j) fun i => pi (h i)

lemma of_cols (h : ∀ j, Rate s (fun t => (A t).col j) (fun t => (dA t).col j)) :
    Rate s A dA :=
  matrix fun i j => (h j).apply i

lemma transpose (h : Rate s A dA) :
    Rate s (fun t => (A t)ᵀ) (fun t => (dA t)ᵀ) :=
  h.clm transposeL

lemma mm {B dB : ℝ → Mat n p} (h : Rate s A dA) (k : Rate s B dB) :
    Rate s (fun t => A t * B t) (fun t => dA t * B t + A t * dB t) :=
  h.bi k matrixMulB

lemma mv_const (h : Rate s A dA) (v : V n) :
    Rate s (fun t => A t *ᵥ v) (fun t => dA t *ᵥ v) :=
  h.clm ((mulVecB (m := Fin m) (n := Fin n)).flip v)

end Rate
end

variable {a : G}
open SmoothBranching.Coord

/-! ## Smoothness -/

section
variable {F : Mat 4 4} {z : State}

lemma lapse_cd (h : F 0 0 ≠ 0) : ContDiffAt ℝ ∞ lapse F :=
  (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := F) |>.matrix_elem 0 0).inv h

lemma rep_cd (h : F 0 0 ≠ 0) : ContDiffAt ℝ ∞ rep F := by
  have k (i j) : ContDiffAt ℝ ∞ (fun G => G i j) F := (entryL i j).contDiff.contDiffAt
  exact contDiffAt_matrix.mpr fun i j =>
    (k i (idx j)).sub (((k 0 (idx j)).mul (lapse_cd h)).mul (k i 0))

lemma proj_cd (h : F.det ≠ 0) : ContDiffAt ℝ ∞ proj F :=
  contDiffAt_matrix.mpr fun i j => (contDiffAt_matrix_inv h).matrix_elem (idx i) j

lemma vec_cd (j) : ContDiffAt ℝ ∞ (fun z => z.2.col j) z :=
  (column j).contDiff.contDiffAt.comp z contDiffAt_snd

lemma tidal_cd (ha : IsMetricAt ∞ a z.1) : ContDiffAt ℝ ∞ (tidal a) z :=
  contDiffAt_matrix.mpr fun i j =>
    ha.riemannApply_contDiffAt (f := Prod.fst)
      (by rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, ← add_assoc]; simp) contDiffAt_fst
      (vec_cd (idx i)) (vec_cd 0) (vec_cd (idx j)) (vec_cd 0)

lemma spray_cd (ha : IsMetricAt ∞ a z.1) : ContDiffAt ℝ ∞ (spray a) z := by
  unfold spray
  refine (vec_cd 0).prodMk (contDiffAt_matrix.mpr fun i j => ?_)
  have h := ha.christApply_contDiffAt (f := Prod.fst) (by simp) contDiffAt_fst
      (vec_cd (z := z) 0) (vec_cd j)
  exact (contDiffAt_pi.mp h i).neg

lemma force_cont (ha : IsMetricAt ∞ a z.1) {S : State → Screen}
    (h : ContDiffAt ℝ 1 S z) : ContinuousAt (force a S) z := by
  have df : ContinuousAt (fderiv ℝ S) z := h.continuousAt_fderiv (by decide)
  exact ((tidal_cd ha).continuousAt.sub (df.clm_apply (spray_cd ha).continuousAt)).add
    (h.matrix_mul h).continuousAt

lemma lap_cd (h : z.2 0 0 ≠ 0) : ContDiffAt ℝ ∞ (fun z => lapse z.2) z :=
  (lapse_cd h).comp z contDiffAt_snd

lemma field_cd (ha : IsMetricAt ∞ a z.1) (h : z.2 0 0 ≠ 0) :
    ContDiffAt ℝ ∞ (field a) z :=
  (lap_cd h).smul (spray_cd ha)

end

/-! ## Coordinate rays -/

def speed (b : State) : X := lapse b.2 • tangent b

lemma field_fst (a b) : (field a b).1 = speed b := rfl

lemma field_frame (a b i) :
    (field a b).2.col i = -christApply a b.1 (speed b) (b.2.col i) := by
  rw [speed, christApply_smul_left, ← smul_neg]
  rfl

variable {z : ℝ → State}

lemma level_rate (h : Rate s z (field a ∘ z)) (hn : ∀ t ∈ s, (z t).2 0 0 ≠ 0) :
    Rate s (fun t => (z t).1 0) (fun _ => 1) :=
  (h.fst.apply 0).eq fun t ht => inv_mul_cancel₀ (hn t ht)

/-- A coordinate solution staying in the regular domain. -/
structure Flight (a : G) (s : Set ℝ) (z : ℝ → State) : Prop where
  ode : Rate s z (field a ∘ z)
  metric : ∀ t ∈ s, IsMetricAt ∞ a (z t).1
  ne : ∀ t ∈ s, (z t).2 0 0 ≠ 0

/-- Covariant differentiation along a ray. -/
def CovRate (a : G) (s : Set ℝ) (z : ℝ → State) (w v : ℝ → X) : Prop :=
  Rate s w (fun t => v t - christApply a (z t).1 (speed (z t)) (w t))

namespace Flight

lemma smooth (h : Flight a s z) : ∀ t ∈ s, ContDiffAt ℝ ∞ (field a) (z t) :=
  fun _ ht => field_cd (h.metric _ ht) (h.ne _ ht)

lemma tide_cont (h : Flight a s z) : ContinuousOn (tidal a ∘ z) s :=
  fun _ ht => (tidal_cd (h.metric _ ht)).continuousAt.comp_continuousWithinAt
    (h.ode.cont _ ht)

lemma lap_cont (h : Flight a s z) : ContinuousOn (fun t => lapse (z t).2) s :=
  fun _ ht => (lap_cd (h.ne _ ht)).continuousAt.comp_continuousWithinAt
    (h.ode.cont _ ht)

lemma g₂ (h : Flight a s z) : ∀ t ∈ s, IsMetricAt 2 a (z t).1 :=
  fun _ ht => (h.metric _ ht).of_le (by decide)

lemma g₁ (h : Flight a s z) : ∀ t ∈ s, IsMetricAt 1 a (z t).1 :=
  fun _ ht => (h.metric _ ht).of_le (by decide)

lemma vel (h : Flight a s z) : Rate s (fun t => (z t).1) (fun t => speed (z t)) :=
  h.ode.fst

lemma frame (h : Flight a s z) (i) :
    Rate s (fun t => (z t).2.col i)
      (fun t => -christApply a (z t).1 (speed (z t)) ((z t).2.col i)) :=
  (h.ode.snd.col i).eq fun _ _ => field_frame ..

lemma parallel (h : Flight a s z) (i) :
    CovRate a s z (fun t => (z t).2.col i) (fun _ => 0) :=
  (h.frame i).eq fun _ _ => (zero_sub _).symm

variable [CurvatureAPI]

lemma pair (h : Flight a s z) {w v} (hw : CovRate a s z w v) (i) :
    Rate s (fun t => bil (a (z t).1) ((z t).2.col i) (w t))
      (fun t => bil (a (z t).1) ((z t).2.col i) (v t)) := by
  intro t ht
  have hg := h.g₁ t ht
  have d := (hg.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivWithinAt t (h.vel t ht)
  refine (d.bil (h.frame i t ht) (hw t ht)).congr_deriv ?_
  dsimp only [Function.comp_apply]
  rw [hg.bil_fderiv, bil_neg_left, bil_sub_right]
  exact (show ∀ x y z : ℝ, x + y + -x + (z - y) = z by intros; abel) _ _ _

lemma valid (h : Flight a s z) (hs : Convex ℝ s) {t₀} (ht₀ : t₀ ∈ s)
    (h₀ : Valid a (z t₀)) : ∀ t ∈ s, Valid a (z t) := by
  intro t ht
  refine Eq.trans ?_ h₀
  ext i j
  rw [pull_apply, pull_apply]
  exact ((h.pair (h.parallel j) i).eq fun _ _ => bil_zero_right ..).stationary hs ht₀ ht

end Flight

/-! ## Null rotation for launch variations -/

def indicator4 (i j : Fin 4) : ℝ := if i = j then 1 else 0

/-- Null rotation fixing the second null vector. -/
def turn (i : Fin 2) (w : ℝ) (F : Mat 4 4) : Mat 4 4 :=
  Matrix.of fun k j =>
    F k j + (w * indicator4 0 j) * F k (idx i) -
      (w * w / 2 * indicator4 0 j + w * indicator4 (idx i) j) * F k 1

private lemma turn_col (i w F j) :
    (turn i w F).col j =
      F.col j + (w * indicator4 0 j) • F.col (idx i) -
      (w * w / 2 * indicator4 0 j + w * indicator4 (idx i) j) • F.col 1 := rfl

private lemma turn_null (i w F) :
    (turn i w F).col 0 = F.col 0 + w • axis F i - (w * w / 2) • F.col 1 := by
  rw [turn_col, indicator4, ite_eq_left rfl, indicator4, ite_eq_right (idx_zero i),
    mul_one, mul_one, mul_zero, add_zero]; rfl

private lemma turn_axis (i w F) :
    axis (turn i w F) i = axis F i - w • F.col 1 := by
  change (turn i w F).col (idx i) = _
  rw [turn_col, indicator4, ite_eq_right (idx_zero i).symm, indicator4, ite_eq_left rfl,
    mul_zero, zero_smul, add_zero, mul_zero, mul_one, zero_add]; rfl

lemma turn_zero (i F) : turn i 0 F = F := by
  ext
  simp only [turn, Matrix.of_apply, zero_mul, zero_div, add_zero, sub_zero]

private lemma exchange (j k : Fin 4) : dual j = k ↔ dual k = j :=
  ⟨fun e => e ▸ dual_dual j, fun e => e ▸ dual_dual k⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma IsFrame.turned {g F} (h : IsFrame g F) (i w) : IsFrame g (turn i w F) := by
  ext j k
  rw [pull_apply, gram_apply, turn_col, turn_col]
  simp only [bil_sub_left, bil_add_left, bil_smul_left]
  simp only [bil_sub_right, bil_add_right, bil_smul_right, h.pair,
    exchange j (idx i), exchange j 1, dual_idx, dual_one,
    ↓reduceIte, ite_eq_right (idx_one i), ite_eq_right (idx_zero i).symm,
    ite_eq_right zero_ne_one, mul_one, mul_zero, add_zero, sub_zero, indicator4]
  have alg (x oj ok ij ik : ℝ) :
      x + w * ok * ij - (w * w / 2 * ok + w * ik) * oj + w * oj * (ik + w * ok) -
        (w * w / 2 * oj + w * ij) * ok = x := by ring
  exact alg ..

lemma turn_cd (i) : ContDiff ℝ ∞ (fun p : ℝ × Mat 4 4 => turn i p.1 p.2) := by
  have m : ContDiff ℝ ∞ (fun p : ℝ × Mat 4 4 => p.2) := contDiff_snd
  have w : ContDiff ℝ ∞ (fun p : ℝ × Mat 4 4 => p.1) := contDiff_fst
  exact contDiff_matrix.mpr fun k j =>
    ((m.matrix_elem k j).add
      ((w.mul (contDiff_const (c := indicator4 0 j))).mul (m.matrix_elem k (idx i)))).sub
      (((((w.mul w).div_const 2).mul (contDiff_const (c := indicator4 0 j))).add
        (w.mul (contDiff_const (c := indicator4 (idx i) j)))).mul (m.matrix_elem k 1))

lemma turn_tangent (i w F) :
    HasDerivAt (fun v => (turn i v F).col 0) (axis (turn i w F) i) w := by
  rw [turn_axis]
  simp only [turn_null]
  have u := hasDerivAt_id' w
  have v : HasDerivAt (fun t => t * t / 2) w w :=
    ((u.mul u).div_const 2).congr_deriv (by ring)
  have q : HasDerivAt (fun t => t • axis F i) (axis F i) w :=
    (u.smul_const _).congr_deriv (one_smul ..)
  exact HasDerivAt.sub (q.const_add (F.col 0)) (v.smul_const (F.col 1))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
