module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Elementary width manipulations

These require no matrix associativity or analytic properties of
the alphabet. Coverage includes rescaling either the vector or the
operators, comparison of widths with different scales, and elementary
linear closure properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

open Ultra Micro

variable {I : Type} {α β : Type*}

/-! ## Words and scaling -/

section

private theorem run_smul (c : ℂ) (T : COp I I) :
    (c • T).run = c • T.run := by
  rw [MatOp.run_eq, MatOp.run_eq]; exact liftK.map_smul c T.get

private theorem prod_smul (c d : ℂ) (T S : COp I I) :
    c • T ⊚ (d • S) = (c * d) • (T ⊚ S) := by
  apply MatOp.ext
  intro i j
  rw [MatOp.mul_get, run_smul]
  change c * (T (d • S.col j)) i = (c * d) * (T ⊚ S).get i j
  rw [MatOp.mul_get, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Change individual generators by scalar factors. -/
theorem wordsOp_scale {D E : α → COp I I} (c : α → ℂ) (l : List α)
    (h : ∀ a ∈ l, E a = c a • D a) :
    wordsOp (l.map E) = (l.map c).prod • wordsOp (l.map D) := by
  induction l with
  | nil => exact (one_smul ℂ _).symm
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, wordsOp_cons, wordsOp_cons,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a List.mem_cons_self, prod_smul]
    rfl

theorem wordsOp_rescale (D : α → COp I I) (c : ℂ) (l : List α) :
    wordsOp (l.map (fun a => c • D a)) = c ^ l.length • wordsOp (l.map D) := by
  rw [wordsOp_scale (fun _ => c) _ (fun _ _ => rfl)]
  rw [List.map_const', List.prod_replicate]

theorem wordsOp_rescale_apply (D : α → COp I I) (c : ℂ) (l : List α) (x : CField I) :
    wordsOp (l.map (fun a => c • D a)) x = c ^ l.length • (wordsOp (l.map D) x) := by
  rw [wordsOp_rescale, run_smul]
  rfl

end

/-! ## Linear closure -/

namespace Width

variable {b : Budget} {A B : Hy ℝ}
  {D E : Hy (α → COp I I)} {x y : Hy (CField I)}

theorem ball (hx : Width b A D x) : OBall b 1 x A := by
  simpa only [List.map_nil, wordsOp_nil, MatOp.one_ap] using hx []

theorem congr (hx : Width b A D x) (h : Ev (x = y)) : Width b A D y :=
  fun l => (hx l).congr (h.mono fun e => congrArg _ e)

theorem mono {b' : Budget} (hx : Width b A D x) (h : b ≤ b') : Width b' A D x :=
  fun l => (hx l).mono h

theorem trans (hx : Width b A D x) (h : A ≲[b] B) : Width b B D x :=
  fun l => (hx l).trans h

theorem zero : Width b A D 0 := by
  intro l
  simp only [map_zero]
  exact .zero

theorem add (hx : Width b A D x) (hy : Width b A D y) : Width b A D (x + y) :=
  fun l => by simp only [map_add]; exact (hx l).add (hy l)

theorem neg (hx : Width b A D x) : Width b A D (-x) :=
  fun l => by simp only [map_neg]; exact (hx l).neg

theorem sub (hx : Width b A D x) (hy : Width b A D y) : Width b A D (x - y) :=
  fun l => by simp only [map_sub]; exact (hx l).sub (hy l)

theorem sum {f : Hy (β → CField I)} {s : Finset β}
    (h : ∀ i ∈ s, Width b A D (f i)) :
    Width b A D (∑ i ∈ s, f i) :=
  fun l => by
    simp only [map_sum]
    exact RBall.sum fun i hi => h i hi l

theorem smul (hx : Width b A D x) {c : Hy ℂ} (hc : ‖c‖ ≲[b] B) :
    Width b (B * A) D (c • x) :=
  fun l => by simp only [map_smul]; exact (hx l).smul hc

/-! ## Alphabet changes -/

theorem reindex (hx : Width b A D x) (f : β → α) :
    Width b A (fun a => D (f a)) x :=
  fun l => by simpa only [List.map_map, Function.comp_def] using hx (l.map f)

/-- Pass to generators given by scalar multiples, provided these
factors are controlled. -/
theorem scale (hx : Width b A D x) (c : Hy (α → ℂ))
    (hc : ∀ a, ‖c a‖ ≲[b] 1) (h : ∀ a, Ev (E a = c a • D a)) :
    Width b A E x := by
  have aux (l : List α) :
      (‖(l.map c).prod‖ ≲[b] 1) ∧ Ev (∀ a ∈ l, E a = c a • D a) := by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, norm_one]
      exact ⟨.rfl, .of_forall (fun _ ha => by cases ha)⟩
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul]
      refine ⟨(hc a).mul_left ih.1, ?_⟩
      filter_upwards [h a, ih.2] with i ha hl
      exact List.forall_mem_cons.mpr ⟨ha, hl⟩
  intro l
  have hr := (hx l).smul (aux l).1
  simp only [one_mul] at hr
  refine hr.congr ?_
  filter_upwards [(aux l).2] with i h
  rw [wordsOp_scale _ l h, run_smul]
  rfl

theorem congr_family (hx : Width b A D x) (h : ∀ a, Ev (D a = E a)) :
    Width b A E x :=
  hx.scale (fun _ => 1) (fun _ => .const _) fun a =>
    (h a).mono fun he => he.symm.trans (one_smul ℂ _).symm

/-! ## Unscaled estimates -/

variable {r s : Hy ℝ}

/-- Cost per letter in a word. -/
theorem word (hx : Width b A (fun a => (r : ℂ)⁻¹ • D a) x)
    (hr : Ev (r ≠ 0)) (l : List α) :
    OBall b 1 (wordsOp (l.map D) x) (r ^ l.length * A) := by
  have hb : ‖(r : ℂ) ^ l.length‖ ≲[b] r ^ l.length := by
    simp only [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs]
    exact Budget.Bound.rfl.abs
  refine ((hx l).smul hb).congr ?_
  filter_upwards [hr] with i hi
  rw [wordsOp_rescale_apply, smul_smul, ← mul_pow, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr hi), one_pow, one_smul]

/-- Unscaled estimates suffice, with a cost per letter. -/
theorem of_word
    (h : ∀ l : List α, OBall b 1 (wordsOp (l.map D) x) (r ^ l.length * A)) :
    Width b A (fun a => (r : ℂ)⁻¹ • D a) x := by
  intro l
  have hb : ‖(r : ℂ)⁻¹ ^ l.length‖ ≲[b] (r ^ l.length)⁻¹ := by
    simp only [inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs]
    exact Budget.Bound.rfl.abs
  simp only [wordsOp_rescale_apply]
  refine ((h l).smul hb).trans (.of_abs_le (.of_forall ?_))
  intro i
  rcases eq_or_ne (r ^ l.length) 0 with he | he
  · rw [he, zero_mul, mul_zero, abs_zero]
    exact abs_nonneg _
  · rw [inv_mul_cancel_left₀ he]

theorem widen (hx : Width b A (fun a => (r : ℂ)⁻¹ • D a) x)
    (hr : Ev (r ≠ 0)) (h : r ≲[b] s) :
    Width b A (fun a => (s : ℂ)⁻¹ • D a) x :=
  of_word fun l => (hx.word hr l).trans ((h.pow _).mul .rfl)

end Width

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
