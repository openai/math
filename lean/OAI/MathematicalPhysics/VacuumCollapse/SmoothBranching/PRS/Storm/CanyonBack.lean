module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.CanyonIn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Time reversal preserves canyon geometry -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {K : ℝ} {R : V 4 → ℝ} {a₀ a : V 4 → Mat 4 4} {B ε δ : ℝ}

@[expose] def rev0 (x : V 4) : V 4 := tx (-x 0) (sp x)

theorem rev0_eq : rev0 = revT 0 := by funext x; rw [rev0, revT, zero_sub]

theorem rev0_twice (x : V 4) : rev0 (rev0 x) = x := by simp [rev0]

theorem contDiff_rev0 {n : ℕ∞ω} : ContDiff ℝ n rev0 := rev0_eq ▸ contDiff_revT 0

theorem good_flipA {A : Mat 4 4} (h : GoodA A) : GoodA (flipA A) := by
  refine ⟨?_, by simp [flipA, h.2, revSign]⟩
  have e : flipA A = pull A (Matrix.diagonal revSign) := by
    ext i j
    simp [pull, flipA, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [e]
  refine h.1.pull ?_
  rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro i _
  unfold revSign
  split <;> simp

private theorem norm_rev {E : Type*} [SeminormedAddCommGroup E]
    {u v : Fin 4 → E} (h : ∀ i, ‖u i‖ = ‖v i‖) : ‖u‖ = ‖v‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).le.trans (norm_le_pi_norm v i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (h i).ge.trans (norm_le_pi_norm u i))

theorem norm_rev0_sub (y x : V 4) : ‖rev0 y - rev0 x‖ = ‖y - x‖ := by
  apply norm_rev
  intro i
  cases i using Fin.cases
  · rw [Pi.sub_apply, Pi.sub_apply, rev0, rev0]
    rw [tx_zero, tx_zero, neg_sub_neg, norm_sub_rev]
  · simp [rev0]
    rfl

theorem ReachAt.rev {x : V 4} (h : ReachAt K R a B δ (rev0 x)) :
    ReachAt K (R ∘ rev0) (flipA ∘ a ∘ rev0) B δ x := by
  rcases h with h | ⟨z, g, hy⟩
  · exact .inl fun y gy => h _ ((norm_rev0_sub y x).trans_lt gy)
  refine .inr ⟨fun t => z (-t), fun t gt => ?_, fun y gy => ?_⟩
  · obtain ⟨cd, le⟩ := g (-t) (by rwa [rev0, tx_zero, neg_sub_neg, abs_sub_comm])
    refine ⟨cd.comp _ contDiffAt_id.neg, ?_⟩
    rw [deriv_comp_neg]
    simp [rev0, flipA, revSign]
    rw [← norm_neg, neg_add, neg_neg]
    simpa only [Pi.neg_def, neg_neg] using le
  · simpa [rev0] using hy _ ((norm_rev0_sub y x).trans_lt gy)

theorem Reach.rev (h : Reach K R a B δ) :
    Reach K (R ∘ rev0) (flipA ∘ a ∘ rev0) B δ :=
  ⟨h.one, fun _ => h.pos _, fun _ => h.bound _, fun _ => (h.patches _).rev⟩

theorem abs_revSign (i : Fin 4) : |revSign i| = 1 := by
  unfold revSign
  split <;> simp

theorem norm_flipA_sub (A B : Mat 4 4) :
    ‖flipA A - flipA B‖ = ‖A - B‖ := by
  change ‖fun i j => revSign i * revSign j * A i j - revSign i * revSign j * B i j‖ =
    ‖fun i j => A i j - B i j‖
  exact norm_rev fun i => norm_rev fun j => by simp only [← mul_sub, Real.norm_eq_abs, abs_mul,
    abs_revSign, one_mul]

private def flipG (m : Fin 4 → Mat 4 4) (i : Fin 4) :=
  revSign i • flipA (m i)

private theorem norm_flipG_sub (p q : Fin 4 → Mat 4 4) :
    ‖flipG p - flipG q‖ = ‖p - q‖ := norm_rev fun i => by
  rw [Pi.sub_apply, Pi.sub_apply, flipG, flipG, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_revSign, one_mul, norm_flipA_sub]

private abbrev back (a : V 4 → Mat 4 4) := flipA ∘ a ∘ rev0

private theorem twice : back (back a) = a := by
  funext x
  change flipA (flipA (a (rev0 (rev0 x)))) = _
  rw [rev0_twice]
  ext i j
  simp only [flipA, Matrix.of_apply, ← mul_assoc]
  rw [mul_right_comm (revSign i), revSign_mul, one_mul, revSign_mul, one_mul]

private theorem diff {x : V 4} (h : DifferentiableAt ℝ a (rev0 x)) :
    DifferentiableAt ℝ (back a) x :=
  (contDiff_flipA.differentiable (n := 1) (by decide) _).comp _
    (h.comp _ (contDiff_rev0.differentiable (n := 1) (by decide) _))

private theorem rev_grad (x : V 4) : grad (back a) x = flipG (grad a (rev0 x)) := by
  by_cases h : DifferentiableAt ℝ a (rev0 x)
  · let b : Ground (Mat 4 4) := fun t y => a (tx t y)
    have e : b.uncurry = a := by funext z; simp [b, Ground.uncurry]
    have d : DifferentiableAt ℝ b.uncurry (tx (-x 0) (sp x)) := e.symm ▸ h
    funext i
    have p := pd_flipA d i
    rw [tx_sp, e] at p
    exact p
  · have hn : ¬ DifferentiableAt ℝ (back a) x :=
      fun hd => h (twice (a := a) ▸ diff (by rwa [rev0_twice]))
    funext i
    ext j k
    simp [flipG, grad, pd, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt hn, flipA]

theorem Steep.rev (h : Steep K R a₀ a B ε δ) :
    Steep K (R ∘ rev0) (flipA ∘ a₀ ∘ rev0) (flipA ∘ a ∘ rev0) B ε δ := by
  change Steep _ _ (back a₀) (back a) _ _ _
  constructor
  · obtain ⟨A, hA, cd, hg, b⟩ := h.frames
    refine ⟨back A, hA.rev, contDiff_flipA.comp (cd.comp contDiff_rev0),
      fun _ => good_flipA (hg _), fun x => ?_⟩
    change max ‖back A x - back a₀ x‖ ‖SmoothBranching.grad (back A) x - SmoothBranching.grad (back a₀) x‖ ≤ _ ∧ _
    rw [rev_grad, rev_grad, norm_flipG_sub]
    simp only [back, Function.comp_apply, norm_flipA_sub]
    exact b (rev0 x)
  · obtain ⟨m, hm⟩ := h.grad
    refine ⟨fun x => flipG (m (rev0 x)), fun x => ?_⟩
    rw [rev_grad, rev_grad, norm_flipG_sub, norm_flipG_sub]
    exact hm (rev0 x)

theorem Steeply.rev {n : ℕ} {K : Hy ℝ} {R : Hy (V 4 → ℝ)}
    {a₀ a : Hy (V 4 → Mat 4 4)} (h : Steeply n K R a₀ a) :
    Steeply n K (R ∘ rev0) (flipA ∘ a₀ ∘ rev0) (flipA ∘ a ∘ rev0) := by
  obtain ⟨_, _, _, hb, he, hd, g⟩ := steeply_iff.mp h
  exact steeply_iff.mpr ⟨_, _, _, hb, he, hd, g.mono fun f => f.rev⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
