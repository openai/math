module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Averaging estimates

Budget bounds on norms of sums and integrals. These lift elementary
mean-value inequalities: if the bound fails, a bad point can be chosen.
See also `Budget.uniform`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget

set_option autoImplicit false

public section
noncomputable section

variable {b : Budget} {a : Hy ℝ}

/-! ## Sums -/

section

variable {α : Hy (Type*)} {E : Hy (Type*)}
  [∀ [UIdx], Nonempty α] [∀ [UIdx], SeminormedAddCommGroup E]
  {s : [UIdx] → Finset α} {f : [UIdx] → α → E}

/-- Bound a sum (variant for families of types). -/
theorem Bound.norm_sum' (h : ∀ x : Family α, Ev (x ∈ s) → s.card * ‖f x‖ ≲[b] a) :
    ‖∑ i ∈ s, f i‖ ≲[b] a := by
  by_cases he : Ev (s = ∅)
  · refine Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [he] with _ h
    rw [h, Finset.sum_empty, norm_zero]
  obtain ⟨x,hx⟩ := ev_exists'.mp ((ev_not.mpr he).mono fun hs =>
    s.exists_max_image (fun x => ‖f x‖) (Finset.nonempty_iff_ne_empty.mpr hs))
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (h x hx.left)
  filter_upwards [hx] with _ hx
  rw [← nsmul_eq_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ hx.2)

end

variable {α E : Type*}

section

variable [SeminormedAddCommGroup E] {s : Hy (Finset α)} {f : Hy (α → E)}

theorem Bound.norm_sum (h : ∀ x : Hy α, Ev (x ∈ s) → s.card * ‖f x‖ ≲[b] a) :
    ‖∑ i ∈ s, f i‖ ≲[b] a := by
  cases isEmpty_or_nonempty α
  · have : Ev (s = ∅) := .of_forall (Subsingleton.elim ..)
    refine Bound.trans (.of_ev_eq ?_) .zero
    filter_upwards [this] with _ h
    rw [h, Finset.sum_empty, norm_zero]
  · exact Bound.norm_sum' h

theorem Bound.norm_sum_of_card (hs : ↑s.card ≲[b] 1)
    (h : ∀ x : Hy α, Ev (x ∈ s) → ‖f x‖ ≲[b] a) :
    ‖∑ i ∈ s, f i‖ ≲[b] a :=
  Bound.norm_sum fun x hx => hs.mul_left (h x hx)

end

/-! ## Integrals -/

open MeasureTheory

variable [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma testPoint {μ : Measure α} {s : Set α} {f : α → E} (hs : μ s < ⊤)
    (hn : ‖∫ x in s, f x ∂μ‖ ≠ 0) :
    ∃ x ∈ s, ‖∫ x in s, f x ∂μ‖ ≤ 2 * (μ.real s * ‖f x‖) := by
  have hp : 0 < μ.real s := ENNReal.toReal_pos (fun h =>
    hn (by rw [Measure.restrict_eq_zero.mpr h, integral_zero_measure, norm_zero])) hs.ne
  by_contra! h
  have bound : ∀ x ∈ s, ‖f x‖ ≤ ‖∫ x in s, f x ∂μ‖ / 2 / μ.real s :=
    fun x hx => (le_div_iff₀' hp).mpr ((le_div_iff₀' zero_lt_two).mpr (h x hx).le)
  exact (half_lt_self ((norm_nonneg _).lt_of_ne hn.symm)).not_ge <|
    (norm_setIntegral_le_of_norm_le_const hs bound).trans_eq (div_mul_cancel₀ _ hp.ne')

variable {μ : Hy (Measure α)} {s : Hy (Set α)} {f : Hy (α → E)}

theorem Bound.norm_setIntegral (hs : Ev (μ s < ⊤))
    (h : ∀ x : Hy α, Ev (x ∈ s) → μ.real s * ‖f x‖ ≲[b] a) :
    ‖∫ x in s, f x ∂μ‖ ≲[b] a := by
  by_cases hz : Ev (‖∫ x in s, f x ∂μ‖ = 0)
  · exact Bound.trans (.of_ev_eq hz) .zero
  obtain ⟨x,hx⟩ := ev_exists.mp ((hs.and (ev_not.mpr hz)).mono fun p => testPoint p.1 p.2)
  exact Bound.trans (.of_le (.of_forall (norm_nonneg _)) hx.right)
    (Bound.mul_left (.const _) (h x hx.left))

theorem Bound.norm_intervalIntegral {u v : Hy ℝ} {f : Hy (ℝ → E)}
    (h : ∀ x : Hy ℝ, Ev (x ∈ Set.uIoc u v) → |v-u| * ‖f x‖ ≲[b] a) :
    ‖∫ x in u..v, f x‖ ≲[b] a := by
  simp only [intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  refine Bound.norm_setIntegral (.of_forall measure_Ioc_lt_top) (fun x hx => ?_)
  simpa only [measureReal_def, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
    using h x hx

theorem Bound.norm_integral (hs : Ev (μ s < ⊤))
    (he : Ev (∀ x ∉ s, f x = 0))
    (h : ∀ x : Hy α, Ev (x ∈ s) → μ.real s * ‖f x‖ ≲[b] a) :
    ‖∫ x, f x ∂μ‖ ≲[b] a :=
  Bound.trans (.of_ev_eq (he.mono fun he =>
    congrArg _ (setIntegral_eq_integral_of_forall_compl_eq_zero he).symm))
    (Bound.norm_setIntegral hs h)

/-- Bound using an integrable majorant. -/
theorem Bound.norm_integral_weight {g : Hy (α → ℝ)}
    (hg : Ev (Integrable g μ))
    (h : ∀ x : Hy α, ‖f x‖ ≲[b] g x * a) :
    ‖∫ x, f x ∂μ‖ ≲[b] (∫ x, |g x| ∂μ) * a := by
  cases isEmpty_or_nonempty α
  · refine Bound.trans (.of_ev_eq (.of_forall ?_)) .zero
    intro
    rw [show f = fun _ => 0 from funext isEmptyElim, integral_zero, norm_zero]
  obtain ⟨C,hC,hp,he⟩ := b.uniform (fun _ => True) (fun x => ‖f x‖) (fun x => g x * a)
    (fun x _ => h x)
  refine ⟨C,hC,hp,?_⟩
  filter_upwards [hg,he] with _ hg he
  rw [abs_of_nonneg (norm_nonneg _), abs_mul,
    abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _)),
    ← integral_mul_const, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hg.abs.mul_const _).const_mul _)
    (Filter.Eventually.of_forall fun x => ?_)
  simpa only [abs_mul, abs_of_nonneg (norm_nonneg _)] using he x trivial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
