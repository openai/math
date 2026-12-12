module

public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Ordinary point solution of a linear system by Picard iteration
-/

public section

namespace OAI.Analysis.ODE.Linear

open Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {A : ℂ → E →L[ℂ] E} {z : ℂ} {r : ℝ}

private lemma sequence (h : DifferentiableOn ℂ A (ball z r)) (v : E) :
    ∃ f : ℕ → ℂ → E, f 0 = (fun _ => v) ∧
      (∀ n, f (n+1) z = 0) ∧
      (∀ n, ∀ x ∈ ball z r, HasDerivAt (f (n+1)) (A x (f n x)) x) := by
  let H := {f : ℂ → E // DifferentiableOn ℂ f (ball z r)}
  have step (f : H) : ∃ g : H, g.val z = 0 ∧
      ∀ x ∈ ball z r, HasDerivAt g.val (A x (f.val x)) x := by
    obtain ⟨g,hg,k⟩ := (h.clm_apply f.property).isExactOn_ball.with_val_at z 0
    exact ⟨⟨g, fun x hx => (k x hx).differentiableAt.differentiableWithinAt⟩, hg, k⟩
  choose s hs ks using step
  let seq : ℕ → H := Nat.rec ⟨fun _ => v, differentiableOn_const _⟩ (fun _ => s)
  exact ⟨fun n => (seq n).val, rfl, fun n => hs (seq n), fun n => ks (seq n)⟩

lemma on_ball (hr : 0 < r) (h : DifferentiableOn ℂ A (ball z r))
    (M : ℝ) (hM : 0 ≤ M) (hs : M * r < 1)
    (b : ∀ x ∈ ball z r, ‖A x‖ ≤ M)
    (v : E) :
    ∃ g : ℂ → E, g z = v ∧ ∀ x ∈ ball z r, HasDerivAt g (A x (g x)) x := by
  obtain ⟨f,f₀,fz,hf⟩ := sequence h v
  let u (n : ℕ) := (M * r)^n * ‖v‖
  have bound {n} (h : ∀ x ∈ ball z r, ‖f n x‖ ≤ u n)
      (x) (hx : x ∈ ball z r) :
      ‖A x (f n x)‖ ≤ M * u n :=
    (A x).le_opNorm _ |>.trans (mul_le_mul (b x hx) (h x hx) (norm_nonneg _) hM)
  have bf (n) (x) (hx : x ∈ ball z r) : ‖f n x‖ ≤ u n := by
    induction n generalizing x with
    | zero => simp [f₀,u]
    | succ n ih =>
      have l := (convex_ball z r).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hf n x hx).hasDerivWithinAt)
        (bound ih) (mem_ball_self hr) hx
      rw [fz, sub_zero] at l
      refine l.trans ?_
      rw [show u (n+1) = M * u n * r by unfold u; ring, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (mem_ball.mp hx).le (by unfold u; positivity)
  have hu : Summable u := (summable_geometric_of_lt_one (by positivity) hs).mul_right _
  refine ⟨fun x => v + ∑' n, f (n+1) x, by simp [fz], fun x hx => ?_⟩
  have d := hasDerivAt_tsum_of_isPreconnected (hu.mul_left M)
    isOpen_ball (convex_ball z r).isPreconnected
    hf (fun n => bound (bf n)) (mem_ball_self hr) (by simp [fz]) hx
  have s := hu.of_norm_bounded (fun n => bf n x hx)
  rw [← (A x).map_tsum s, s.tsum_eq_zero_add, f₀] at d
  exact d.const_add v

theorem exists_ball (h : AnalyticAt ℂ A z) (S : Set ℂ) (hS : S ∈ 𝓝 z) :
    ∃ r > 0, ball z r ⊆ S ∧ ∀ v : E, ∃ g : ℂ → E, g z = v ∧
      ∀ x ∈ ball z r, HasDerivAt g (A x (g x)) x := by
  obtain ⟨M,hM⟩ := exists_gt ‖A z‖
  have pos : 0 < M := lt_of_le_of_lt (norm_nonneg _) hM
  obtain ⟨r₀,hr₀,k⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hS
    (h.eventually_analyticAt.and (h.continuousAt.norm.eventually (gt_mem_nhds hM))))
  obtain ⟨r,hr,lt⟩ := exists_between (lt_min hr₀ (inv_pos.mpr pos))
  obtain ⟨lt,lt'⟩ := lt_min_iff.mp lt
  refine ⟨r,hr,fun _ hx => (k (ball_subset_ball lt.le hx)).1,
    on_ball hr (fun x hx =>
      (k (ball_subset_ball lt.le hx)).2.1.differentiableAt.differentiableWithinAt)
      M pos.le ?_ (fun x hx => (k (ball_subset_ball lt.le hx)).2.2.le)⟩
  rwa [lt_inv_comm₀ hr pos, ← one_div, lt_div_iff₀ hr] at lt'

theorem matrix {n : Type*} [Fintype n]
    (C : n → n → ℂ → ℂ) (h : ∀ i j, AnalyticAt ℂ (C i j) z) (S : Set ℂ) (hS : S ∈ 𝓝 z) :
    ∃ r > 0, ball z r ⊆ S ∧ ∀ v : n → ℂ, ∃ g : n → ℂ → ℂ, (∀ i, g i z = v i) ∧
      ∀ i, ∀ x ∈ ball z r, HasDerivAt (g i) (-(∑ j, C i j x * g j x)) x := by
  classical
  let T (i j : n) : (n → ℂ) →L[ℂ] (n → ℂ) :=
    (ContinuousLinearMap.single ℂ _ i).comp (ContinuousLinearMap.proj j)
  let A (x) := -(∑ j, ∑ i, C i j x • T i j)
  have hA : AnalyticAt ℂ A z :=
    (Finset.analyticAt_fun_sum _ fun j _ =>
      Finset.analyticAt_fun_sum _ fun i _ => (h i j).smul analyticAt_const).neg
  obtain ⟨r,hr,s,sol⟩ := exists_ball hA S hS
  refine ⟨r,hr,s,fun v => ?_⟩
  obtain ⟨f,hf,k⟩ := sol v
  refine ⟨fun i x => f x i, congrFun hf, fun i x hx => ?_⟩
  refine ((ContinuousLinearMap.proj (R := ℂ) i).hasFDerivAt.comp_hasDerivAt x (k x hx)).congr_deriv ?_
  simp [A,T,Finset.sum_apply,Pi.single_apply]

end OAI.Analysis.ODE.Linear
