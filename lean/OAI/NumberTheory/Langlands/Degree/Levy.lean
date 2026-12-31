module

public import OAI.Optimization.Langlands.Fee
public import OAI.NumberTheory.Langlands.Degree.Smooth
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Fees via Lipschitz regularization of degree. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Degree

open Optimization.Langlands

open Filter Topology
open Real (exp)

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L] (D : Degree L)

def levy (t : ℝ) (x : L) : ℝ :=
  -D.smooth ⟨exp t, Real.exp_nonneg _⟩ x / exp t

lemma neg_exp_mul_levy (t : ℝ) (x : L) :
    -exp t * D.levy t x = D.smooth ⟨exp t, Real.exp_nonneg _⟩ x := by
  rw [levy, neg_div, neg_mul_neg, mul_div_cancel₀ _ (Real.exp_ne_zero t)]

lemma le_levy_iff {t a : ℝ} {x : L} :
    a ≤ D.levy t x ↔ ∀ y, D y ≤ ↑(exp t * (rdist x y - a)) := by
  erw [levy, le_div_iff₀ (Real.exp_pos _), ← neg_le_neg_iff, neg_neg, smooth_le_iff]
  apply forall_congr'
  intro y
  rw [mul_sub, mul_comm a, sub_eq_add_neg, add_comm]
  rfl

lemma levy_lt_iff {t a : ℝ} {x : L} :
    D.levy t x < a ↔ ∃ y, ↑(exp t * (rdist x y - a)) < D y := by
  rw [← not_le, le_levy_iff]; simp only [not_forall, not_le]

lemma le_levy (t : ℝ) (x y : L) :
    D y ≤ ↑(exp t * (rdist x y - D.levy t x)) :=
  D.le_levy_iff.mp le_rfl y

lemma le_neg_levy (t : ℝ) (x : L) : D x ≤ ↑(-(exp t * D.levy t x)) := by
  simpa only [rdist_self, zero_sub, mul_neg] using D.le_levy t x x

lemma tendsto_neg_levy (x : L) :
    Tendsto (fun t : ℝ ↦ (↑(-(exp t * D.levy t x)) : EReal)) atTop (𝓝 (D x)) := by
  have he : Tendsto (fun t ↦ (⟨exp t, Real.exp_nonneg _⟩ : NNReal)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (b:ℝ)))
  simpa only [Function.comp_def, ← neg_mul, D.neg_exp_mul_levy] using! (D.tendsto_smooth x).comp he

lemma temper_levy (x : L) : Monotone (fun t ↦ exp t * D.levy t x) := by
  intro s t h
  change exp s * D.levy s x ≤ exp t * D.levy t x
  rw [← neg_le_neg_iff, ← neg_mul, ← neg_mul, D.neg_exp_mul_levy, D.neg_exp_mul_levy]
  exact D.smooth_anti x (show exp s ≤ exp t from Real.exp_le_exp_of_le h)

lemma levy_lip (t : ℝ) (x y : L) : D.levy t x ≤ D.levy t y + rdist x y := by
  rw [← sub_le_iff_le_add, le_levy_iff]
  intro z
  exact le_trans (D.le_levy t x z) (EReal.coe_le_coe_iff.mpr
    (mul_le_mul_of_nonneg_left (by linarith [rdist_triangle x y z]) (Real.exp_nonneg _)))

lemma levy_nonneg (h : ∀ x, D x ≤ 0) (t : ℝ) (x : L) : 0 ≤ D.levy t x :=
  div_nonneg (neg_nonneg.mpr (D.smooth_nonpos h _ x)) (Real.exp_nonneg _)

lemma anti_levy (h : ∀ x, D x ≤ 0) (x : L) : Antitone (fun t ↦ D.levy t x) := by
  intro s t ht
  apply D.le_levy_iff.mpr
  intro y
  rcases le_total 0 (rdist x y - D.levy t x) with hy | hy
  · exact (h y).trans (by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact mul_nonneg (Real.exp_nonneg _) hy)
  · exact (D.le_levy t x y).trans (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonpos_right (Real.exp_le_exp_of_le ht) hy))

lemma decay_levy (h : ∀ x, D x ≤ 0) (x : L)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ y, D y ≠ ⊥ ∧ rdist x y < ε) :
    Tendsto (fun t ↦ D.levy t x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha ↦ .of_forall fun t ↦ ha.trans_le (D.levy_nonneg h t x)
  · intro ε hε
    obtain ⟨y, hy, hy'⟩ := hd ε hε
    filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_gt_atTop
      (-(D y).toReal / (ε - rdist x y)))] with t ht
    apply D.levy_lt_iff.mpr
    refine ⟨y, ?_⟩
    rw [← EReal.coe_toReal (D.ne_top _) hy, EReal.coe_lt_coe_iff]
    linarith [(div_lt_iff₀ (sub_pos.mpr hy')).mp ht]

lemma zero_levy (h : ∀ x, D x ≤ 0)
    (t : ℝ) {x : L} (hx : D x = 0) : D.levy t x = 0 := by
  erw [levy, D.smooth_eq_zero_of_eq_zero h _ hx, neg_zero, zero_div]

lemma levy_zero_iff (h : ∀ x, D x ≤ 0) (t : ℝ) (x : L) :
    D.levy t x = 0 ↔ D x = 0 := by
  refine ⟨fun h0 ↦ le_antisymm (h x) (ge_of_tendsto (D.tendsto_neg_levy x) ?_), D.zero_levy h t⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    ((D.anti_levy h x hs).trans h0.le))

/-- The degree-cost fee at log-price t. -/
def fee (h : ∀ x, D x ≤ 0) (ht : D ⊤ = 0) (t : ℝ) : Fee L where
  toFun := D.levy t
  nonneg := D.levy_nonneg h t
  submod := by
    intro x y
    unfold levy
    rw [← add_div, ← add_div, ← neg_add, ← neg_add]
    exact div_le_div_of_nonneg_right (neg_le_neg (D.supermodular_smooth ..))
      (Real.exp_nonneg _)
  lip := D.levy_lip t
  bot := D.zero_levy h t D.bot
  top := D.zero_levy h t ht

lemma levy_contract {M : Type*} [Lattice M] [BoundedOrder M] [Ranked M]
    (E : Degree M) (f : L → M) (hd : ∀ x, D x ≤ E (f x))
    (hf : ∀ x y, rdist (f x) (f y) ≤ rdist x y) (t) (x) :
    E.levy t (f x) ≤ D.levy t x :=
  D.le_levy_iff.mpr fun y ↦ (hd y).trans ((E.le_levy t (f x) (f y)).trans
    (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (sub_le_sub (hf x y) le_rfl)
      (Real.exp_nonneg _))))

lemma tendsto_neg_levy_shift (x : L) (s : ℝ) :
    Tendsto (fun t ↦ (↑(-(exp t * D.levy (t-s) x)) : EReal))
      atTop (𝓝 (↑(exp s) * D x)) := by
  have h := (D.tendsto_neg_levy x).comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)
  refine (EReal.Tendsto.const_mul h (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).congr' (.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, id, ← sub_eq_add_neg, ← EReal.coe_mul,
    mul_neg, ← mul_assoc, ← Real.exp_add, add_sub_cancel]

lemma witness_of_levy_lt (h : ∀ x, D x ≤ 0) {t ε : ℝ} {x : L} (hε : D.levy t x < ε) :
    ∃ y, rdist x y < ε ∧ ↑(-(exp t * ε)) < D y := by
  obtain ⟨y, hy⟩ := D.levy_lt_iff.mp hε
  refine ⟨y, ?_, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hy⟩
  · have hn := hy.trans_le (h y)
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hn
    by_contra! he
    exact hn.not_ge (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr he))
  · rw [mul_sub]
    linarith [mul_nonneg (Real.exp_nonneg t) (rdist_nonneg x y)]

lemma levy_le_of_le {x y : L} {a b : ℝ} (hxy : rdist x y ≤ a)
    (hy : ↑(-b) ≤ D y) (t : ℝ) :
    D.levy t x ≤ a + b / exp t := by
  have h := EReal.coe_le_coe_iff.mp (hy.trans (D.le_levy t x y))
  rw [← sub_le_iff_le_add', le_div_iff₀ (Real.exp_pos _)]
  linarith [mul_le_mul_of_nonneg_left hxy (Real.exp_nonneg t)]

end OAI.NumberTheory.Langlands.Degree
