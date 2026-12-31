module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor

/-!
# Taylor estimates on segments

A jet bound through order k gives a jet bound at a nearby point for
the lower derivatives with a gain when the starting jet vanishes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

public section

open Set
open scoped FastInstances FastInstances.Normed

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma jnorm_flat_segment {k j : ℕ} {x y : X} {f : X → E} {C : ℝ}
    (flat : ∀ i < k, iteratedFDeriv ℝ i f x = 0)
    (h : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ k f z ∧ jnorm k f z ≤ C)
    (near : ‖y-x‖ ≤ 1) (le : j ≤ k) :
    jnorm j f y ≤ C * ‖y-x‖ ^ (k-j) := by
  let g : X → E := fun v => f (x+v)
  have e (i : ℕ) (v : X) : iteratedFDeriv ℝ i g v = iteratedFDeriv ℝ i f (x+v) :=
    iteratedFDeriv_comp_add_left ..
  have f0 (i : ℕ) (hi : i < k) : iteratedFDeriv ℝ i g 0 = 0 := by
    rw [e, add_zero]; exact flat i hi
  have hg (t : ℝ) (ht : t ∈ Icc 0 1) :=
    h (x + t • (y-x)) (by rw [segment_eq_image']; exact ⟨t,ht,rfl⟩)
  have gb (t : ℝ) (ht : t ∈ Icc 0 1) : ‖iteratedFDeriv ℝ k g (t • (y-x))‖ ≤ C := by
    rw [e]
    exact (iteratedFDeriv_le_jnorm le_rfl).trans (hg t ht).2
  have c : 0 ≤ C := (jnorm_nonneg ..).trans (h x (left_mem_segment ..)).2
  refine jnorm_le_iff.mpr fun i hi => ?_
  have a := Taylor.norm_iterated_le_flat (f := g)
    (fun t ht => (hg t ht).1.comp _ (contDiffAt_const.add contDiffAt_id)) gb f0 (hi.trans le)
  rw [e, add_sub_cancel] at a
  refine a.trans ((div_le_self (by positivity) ?_).trans ?_)
  · exact_mod_cast Nat.factorial_pos _
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg _) near (Nat.sub_le_sub_left hi k)) c

lemma flat_of_jnorm {k : ℕ} {x : X} {f : X → E}
    (h : jnorm k f x = 0) (i : ℕ) (le : i ≤ k) :
    iteratedFDeriv ℝ i f x = 0 :=
  norm_le_zero_iff.mp ((iteratedFDeriv_le_jnorm le).trans_eq h)

variable {b : Budget} {k j : Hy ℕ} {x y : Hy X} {A : Hy ℝ} {f : Hy (X → E)}

lemma jetAt_flat_segment
    (flat : Ev (∀ i < k, iteratedFDeriv ℝ i f x = 0))
    (h : ∀ z : Hy X, Ev (z ∈ segment ℝ x y) → JetAt b k A f z)
    (near : Ev (‖y-x‖ ≤ 1)) (le : Ev (j ≤ k)) :
    JetAt b j (A * ‖y-x‖ ^ (k-j)) f y := by
  obtain ⟨C, lim, pos, g⟩ := jetAt_uniform b (· ∈ segment ℝ x y)
    (fun _ => k) (fun _ => A) (fun _ => f) id h
  refine ⟨((h y (.of_forall (right_mem_segment ..))).of_le le).cd,
    C, b.bound_one.mp lim, pos, ?_⟩
  filter_upwards [flat,g,near,le] with _ f0 bound near le
  rw [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), ← mul_assoc,
      abs_of_nonneg (jnorm_nonneg ..)]
  exact jnorm_flat_segment f0 bound near le

open Metric

/-- First-order Taylor remainder from jets through order two.
Compare also the ball version in `Exec.FD`. -/
lemma square_segment
    (h : ∀ z : Hy X, Ev (z ∈ segment ℝ x y) → JetAt b 2 1 f z) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≲[b] ‖y-x‖ ^ 2 := by
  obtain ⟨C, lim, pos, g⟩ := jetAt_uniform b (· ∈ segment ℝ x y)
    (fun _ => 2) (fun _ => 1) (fun _ => f) id h
  refine ⟨C, b.bound_one.mp lim, pos, ?_⟩
  simp only [abs_one, mul_one, id] at g
  filter_upwards [pos, g] with _ p g
  rw [abs_norm, abs_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  have cv : Convex ℝ (segment ℝ x y) := convex_segment x y
  have hx := left_mem_segment ℝ x y
  refine cv.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (g z hz).1.differentiableAt (by norm_num)) (fun z hz => ?_) hx
      (right_mem_segment ..)
  have d := cv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f) (C := C)
    (fun z hz => ((g z hz).1.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (fun z hz => (fderiv_le_jnorm le_rfl).trans (jnorm_fderiv_le.trans (g z hz).2)) hx hz
  refine d.trans (mul_le_mul_of_nonneg_left ?_ p.le)
  rw [← dist_eq_norm, ← mem_closedBall]
  exact (convex_closedBall ..).segment_subset
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_eq_norm]) hz

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
