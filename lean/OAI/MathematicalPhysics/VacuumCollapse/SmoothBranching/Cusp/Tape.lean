module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWeylRotate

/-!
# Cusp tapes: folding and size

See Hc4.1. We play page j at reference time j P. As the cusp
is linear in the tape, it is convenient to budget even aperiodic
tapes of substantial growth (and decay).

Repetition uses finite folding. The n consecutive pages become
one, by dilation and a TT matrix weight. Work here entirely with
the primitives; in particular we can fold built-in tape without
losing any vanishing moments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Frame Weyl
open scoped Matrix Matrix.Norms.Elementwise FastInstances Weyl.Fast

/-- Tape budget (growth parameter in natural time, not cycle or depth time). -/
def tape (θ : Turf) (P η R : ℝ) : Gauge (ℤ → Page) :=
  ⟨fun p c => ∀ j, Page.ink (θ.S ^ 4) R (p j) (c * Real.exp (η * |j * P|))⟩

/-- Rebase a page at time t+Δ as a page at time t. -/
def star (θ : Turf) (r : Rates) (Δ : ℝ) : Page →ₗ[ℝ] Page :=
  Real.exp (-(θ.L * (Δ * r.κ))) •
    ((dilate (Δ • r.speed)).comp (mat (r.msg (-Δ)))).toLinearMap

def fold (θ : Turf) (r : Rates) (P : ℝ) (n : ℕ) :
    (ℤ → Page) →ₗ[ℝ] (ℤ → Page) where
  toFun p i := ∑ j ∈ Finset.range n, star θ r (j * P) (p (n * i + j))
  map_add' _ _ := funext fun _ => by simp [Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by simp [Finset.smul_sum]

def repeatPage (θ : Turf) (r : Rates) (P : ℝ) (n : ℕ) :
    Page →ₗ[ℝ] Page :=
  ∑ j ∈ Finset.range n, star θ r (j * P)

variable {θ : Turf} {P η η' R R' c : ℝ} {p : ℤ → Page}

theorem tape_iff : tape θ P η R p c ↔
    ∀ j, Page.In R (p j) ∧ size (θ.S ^ 4) (p j) ≤ c * Real.exp (η * |j * P|) :=
  .rfl

theorem tape_valid (θ : Turf) (P η R : ℝ) : (tape θ P η R).Valid where
  nonneg _ _ h := by simpa using (Page.ink_valid _ _).nonneg (h 0)
  mono _ _ _ h e j := (Page.ink_valid _ _).mono (h j) (by gcongr)
  zero j := by rw [zero_mul]; exact (Page.ink_valid _ _).zero
  add _ _ _ _ h h' j := by rw [add_mul]; exact (Page.ink_valid _ _).add (h j) (h' j)
  smul a _ _ h j := by rw [mul_assoc]; exact (Page.ink_valid _ _).smul _ (h j)
  closed _ _ h j := by
    apply (Page.ink_valid _ _).closed
    intro d hd
    simpa [ne_of_gt (Real.exp_pos _)] using h _ ((lt_div_iff₀ (Real.exp_pos _)).mpr hd) j

theorem tape_mono (h : tape θ P η R p c) (hR : 0 < R) (he : R ≤ R') (hη : η ≤ η') :
    tape θ P η' R' p c := by
  have hc := (tape_valid ..).nonneg h
  intro j
  exact ⟨(h j).1.mono hR he, (h j).2.trans (by gcongr)⟩

theorem tape_const {p : Page} (h : Page.In R p) (hη : 0 ≤ η) :
    tape θ P η R (fun _ => p) (size (θ.S ^ 4) p) :=
  fun _ => ⟨h, le_mul_of_one_le_right (size_nonneg ..)
    (Real.one_le_exp (mul_nonneg hη (abs_nonneg _)))⟩

theorem tape_shift (h : tape θ P η R p c) (i : ℤ) :
    tape θ P η R (fun j => p (j + i)) (c * Real.exp (|η| * |i * P|)) := by
  have hc := (tape_valid ..).nonneg h
  intro j
  refine ⟨(h _).1, (h _).2.trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  rw [← sub_le_iff_le_add, ← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  simp [add_mul]

section
variable (θ) (r : Rates) (P) (n : ℕ)

theorem fold_apply (p : ℤ → Page) (i) :
    fold θ r P n p i =
      ∑ j ∈ Finset.range n, star θ r (j * P) (p (n * i + j)) := rfl

theorem repeatPage_apply (p) : repeatPage θ r P n p =
      ∑ j ∈ Finset.range n, star θ r (j * P) p := by
  simp [repeatPage, LinearMap.sum_apply]

theorem fold_const (p : Page) :
    fold θ r P n (fun _ => p) = fun _ => repeatPage θ r P n p := by
  funext i
  rw [repeatPage_apply]
  rfl

theorem star_def (Δ p) :
    star θ r Δ p =
      Real.exp (-(θ.L * (Δ * r.κ))) • dilate (Δ • r.speed) (mat (r.msg (-Δ)) p) := rfl

theorem dv_star (Δ p) :
    Dv θ.L (star θ r Δ p) =
      dilate (Δ • r.speed) (mat (r.msg (-Δ)) (Dv θ.L p)) := by
  rw [star_def, map_smul, Dv_dilate, ← mul_smul, ← Real.exp_add]
  simp
  congr 1
  exact Dp_post ..

theorem star_dv (Δ p N) :
    star θ r Δ (Dv N p) =
      Dv N (Real.exp (-(N * (Δ * r.κ))) • star θ r Δ p) := by
  rw [star_def, star_def, map_smul, map_smul, Dv_dilate, smul_comm _ (Real.exp (-(θ.L * _))),
    ← mul_smul (Real.exp (-(N * _))), ← Real.exp_add]
  simp
  congr 1
  exact (Dp_post ..).symm

private theorem abs_dilation_le (a x : V 3) (i : Fin 3) :
    |dilation a x i| ≤ Real.exp ‖a‖ * |x i| := by
  rw [dilation_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  exact (le_abs_self _).trans (norm_le_pi_norm a i)

private theorem ann_scale (a x : V 3) (hx : dilation a x ∈ Page.ann R) :
    x ∈ Page.ann (Real.exp ‖a‖ * R) := by
  have h (b y : V 3) :
      ‖fun i : Fin 2 => dilation b y i.succ‖ ≤ Real.exp ‖b‖ * ‖fun i : Fin 2 => y i.succ‖ := by
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    exact (abs_dilation_le _ _ _).trans (mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun i : Fin 2 => y i.succ) i) (Real.exp_pos _).le)
  constructor
  · rw [mul_inv, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hx.1.trans (h _ _)
  · specialize h (-a) (dilation a x)
    rw [← dilation_symm, ContinuousLinearEquiv.symm_apply_apply, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le)

theorem star_in (Δ : ℝ) {p : Page} (hp : Page.In R p) :
    Page.In (Real.exp ‖Δ • r.speed‖ * R) (star θ r Δ p) := by
  intro x hx
  apply ann_scale
  apply hp
  intro h
  exact hx (by simp [star_def, h])

theorem star_built (Δ : ℝ) {p : Page} (hp : Page.Built θ p) :
    Page.Built θ (star θ r Δ p) := by
  obtain ⟨R, hR, p, hp, rfl⟩ := hp
  unfold Page.long
  rw [star_dv]
  refine ⟨Real.exp ‖Δ • r.speed‖ * R, by positivity, _, ?_, rfl⟩
  intro x hx
  have h := hp (show dilation (Δ • r.speed) x ∈ Function.support p from
    fun he => hx (by simp [star_def, he]))
  refine ⟨ann_scale _ _ h.1, ?_⟩
  have a := abs_dilation_le (-(Δ • r.speed)) (dilation (Δ • r.speed) x) 0
  rw [← dilation_symm, ContinuousLinearEquiv.symm_apply_apply, norm_neg] at a
  exact a.trans (mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le)

theorem fold_in (hR : 0 < R) :
    ∃ S, 0 < S ∧ ∀ p : ℤ → Page, (∀ i, Page.In R (p i)) →
      ∀ i, Page.In S (fold θ r P n p i) := by
  let f (j : ℕ) := Real.exp ‖(j * P) • r.speed‖ * R
  have hp j : 0 < f j := mul_pos (Real.exp_pos _) hR
  have hn : 0 ≤ ∑ j ∈ Finset.range n, f j := Finset.sum_nonneg fun j _ => (hp j).le
  refine ⟨(∑ j ∈ Finset.range n, f j) + 1, by positivity, fun p h i => ?_⟩
  rw [fold_apply]
  apply Page.in_sum
  intro j hj
  exact (star_in _ _ _ (h _)).mono (hp j)
    ((Finset.single_le_sum (f := f) (fun j _ => (hp j).le) hj).trans (le_add_of_nonneg_right zero_le_one))

theorem fold_built (p : ℤ → Page) (h : ∀ i, Page.Built θ (p i)) (i) :
    Page.Built θ (fold θ r P n p i) := by
  rw [fold_apply]
  exact Page.built_sum fun _ _ => star_built _ _ _ (h _)

theorem repeatPage_built {p : Page} (hp : Page.Built θ p) :
    Page.Built θ (repeatPage θ r P n p) := by
  rw [repeatPage_apply]
  exact Page.built_sum fun _ _ => star_built _ _ _ hp

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cusp
