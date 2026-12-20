module

public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Tools on `WithTop ℝ`

Use `WithTop.continuous_coe` etc., `WithTop.add_le_add_iff_left`, etc.
We provide multiplication by finite scalars, translation,
strict bound inference and a continuous addition instance.

Scalars are cast then multiply; note `c * ⊤ = ⊤` even for negative (nonzero)
scalars, so that `mul_add` still works while `add_mul` needs sign conditions.
In applications (costs), we aim to use nonnegative scalars when multiplying a
potentially infinite cost.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.WT

open WithTop Filter
open scoped Topology

variable {x y : WithTop ℝ} {r a b : ℝ}

lemma exists_lower (x : WithTop ℝ) : ∃ a : ℝ, (a : WithTop ℝ) < x := by
  obtain ⟨c, hc⟩ := exists_lt x
  lift c to ℝ using hc.ne_top
  exact ⟨_, hc⟩

lemma between (h : x < y) : ∃ a : ℝ, x < a ∧ (a : WithTop ℝ) < y := by
  obtain ⟨c, hc, hy⟩ := exists_between h
  lift c to ℝ using hy.ne_top
  exact ⟨_, hc, hy⟩

lemma lower (h : ∀ a : ℝ, (a : WithTop ℝ) < x → (a : WithTop ℝ) ≤ y) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hy.not_ge (h a hx)

lemma upper (h : ∀ a : ℝ, y < (a : WithTop ℝ) → x ≤ a) : x ≤ y := by
  by_contra! bad
  obtain ⟨a, hy, hx⟩ := between bad
  exact hx.not_ge (h a hy)

/-- Translation by a finite real. -/
lemma add_cancel (x : WithTop ℝ) (a : ℝ) : x + a + ↑(-a : ℝ) = x := by
  rw [add_assoc, ← coe_add, add_neg_cancel, coe_zero, add_zero]

lemma add_cancel' (x : WithTop ℝ) (a : ℝ) : x + ↑(-a : ℝ) + a = x := by
  rw [add_assoc, ← coe_add, neg_add_cancel, coe_zero, add_zero]

def translate (a : ℝ) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := x + a
  invFun x := x + ↑(-a : ℝ)
  left_inv x := add_cancel x a
  right_inv x := add_cancel' x a
  map_rel_iff' := WithTop.add_le_add_iff_right coe_ne_top

lemma slide_le : x + a ≤ y ↔ x ≤ y + ↑(-a : ℝ) :=
  (translate a).le_symm_apply.symm

lemma le_slide : x ≤ y + a ↔ x + ↑(-a : ℝ) ≤ y :=
  (translate a).symm_apply_le.symm

lemma slide_lt : x + a < y ↔ x < y + ↑(-a : ℝ) :=
  (translate a).lt_symm_apply.symm

lemma lt_slide : x < y + a ↔ x + ↑(-a : ℝ) < y :=
  (translate a).symm_apply_lt.symm

lemma lower_add {z : WithTop ℝ} (h : ∀ a b : ℝ, (a : WithTop ℝ) < x →
    (b : WithTop ℝ) < y → ↑(a + b : ℝ) ≤ z) : x + y ≤ z := by
  have h' (a : ℝ) (ha : (a : WithTop ℝ) < x) : y + a ≤ z := slide_le.mpr (lower fun b hb =>
    slide_le.mp (by rw [add_comm, ← coe_add]; exact h a b ha hb))
  cases y with
  | top =>
    obtain ⟨a, ha⟩ := exists_lower x
    simpa using h' a ha
  | coe y =>
    exact slide_le.mpr (lower fun a ha => slide_le.mp (by rw [add_comm]; exact h' a ha))

lemma split {z : WithTop ℝ} (h : z < x + y) :
    ∃ a b : ℝ, (a : WithTop ℝ) < x ∧ (b : WithTop ℝ) < y ∧ z < ↑(a + b : ℝ) := by
  by_contra! bad
  exact h.not_ge (lower_add bad)

section
variable {α : Type*} {l : Filter α} {f g : α → WithTop ℝ}

lemma _root_.Filter.Tendsto.wt {f : α → ℝ} (hf : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i : WithTop ℝ)) l (𝓝 a) :=
  (WithTop.continuous_coe.tendsto a).comp hf

lemma lift_tendsto (hf : Tendsto f l (𝓝 a)) :
    ∃ F : α → ℝ, Tendsto F l (𝓝 a) ∧ (fun i => (F i : WithTop ℝ)) =ᶠ[l] f :=
  ⟨_, (tendsto_untopD 0 coe_ne_top).comp hf, by
    filter_upwards [hf.eventually_lt_const (coe_lt_top _)] with i hi
    change ↑(untopD 0 (f i)) = f i
    generalize f i = z at *
    lift z to ℝ using hi.ne
    rfl⟩

lemma tendsto_add (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => f i + g i) l (𝓝 (x + y)) := by
  rcases eq_or_ne (x + y) ⊤ with h | h
  · rw [h, tendsto_nhds_top_iff]
    intro r
    obtain ⟨a, b, ha, hb, hr⟩ := split (show (r : WithTop ℝ) < x + y by rw [h]; exact coe_lt_top _)
    filter_upwards [hf.eventually_const_lt ha, hg.eventually_const_lt hb] with i hi hj
    exact hr.trans_le (add_le_add hi.le hj.le)
  lift x to ℝ using (WithTop.add_ne_top.mp h).1
  lift y to ℝ using (WithTop.add_ne_top.mp h).2
  obtain ⟨F, hF, eF⟩ := lift_tendsto hf
  obtain ⟨G, hG, eG⟩ := lift_tendsto hg
  exact (hF.add hG).wt.congr' (eF.add eG)
end

instance : ContinuousAdd (WithTop ℝ) where
  continuous_add := continuous_iff_continuousAt.mpr fun _ =>
    WT.tendsto_add continuousAt_fst continuousAt_snd

/-! ## Multiplication by scalars -/

lemma mul_add (c : ℝ) (x y : WithTop ℝ) :
    ↑c * (x + y) = ↑c * x + ↑c * y := by
  rcases eq_or_ne (c : WithTop ℝ) 0 with h | h
  · simp [h]
  cases x <;> cases y
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · simp [WithTop.mul_top h]
  · rw [← coe_add, ← coe_mul, _root_.mul_add, coe_add, coe_mul, coe_mul]

def scaleHom (c : ℝ) : WithTop ℝ →+ WithTop ℝ where
  toFun x := ↑c * x
  map_zero' := mul_zero _
  map_add' := mul_add c

lemma mul_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → WithTop ℝ) :
    ↑c * ∑ i ∈ s, f i = ∑ i ∈ s, ↑c * f i :=
  map_sum (scaleHom c) f s

lemma mul_strict (h : 0 < r) : StrictMono (fun x : WithTop ℝ => ↑r * x) :=
  WithTop.mul_right_strictMono (coe_pos.mpr h) coe_ne_top

lemma mul_le (h : 0 ≤ r) (hxy : x ≤ y) : ↑r * x ≤ ↑r * y := by
  rcases h.eq_or_lt with h | h
  · simp [← h]
  · exact (mul_strict h).monotone hxy

lemma mul_nonneg (h : 0 ≤ r) (hx : 0 ≤ x) : 0 ≤ ↑r * x :=
  (mul_zero (r : WithTop ℝ)).symm.le.trans (mul_le h hx)

lemma mul_le_iff (h : 0 < r) : ↑r * x ≤ ↑r * y ↔ x ≤ y := (mul_strict h).le_iff_le

lemma inv_mul_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑(r⁻¹ : ℝ) * (↑r * x) = x := by
  rw [← mul_assoc, ← coe_mul, inv_mul_cancel₀ h, coe_one, one_mul]

lemma mul_inv_cancel (h : r ≠ 0) (x : WithTop ℝ) : ↑r * (↑(r⁻¹ : ℝ) * x) = x := by
  rw [← mul_assoc, ← coe_mul, mul_inv_cancel₀ h, coe_one, one_mul]

def scale (r : ℝ) (h : 0 < r) : WithTop ℝ ≃o WithTop ℝ where
  toFun x := ↑r * x
  invFun y := ((r⁻¹ : ℝ) : WithTop ℝ) * y
  left_inv := inv_mul_cancel h.ne'
  right_inv := mul_inv_cancel h.ne'
  map_rel_iff' := mul_le_iff h

lemma continuous_scale (h : 0 ≤ r) : Continuous (fun x : WithTop ℝ => ↑r * x) := by
  rcases h.eq_or_lt with h | h
  · simpa [← h] using (continuous_const (y := (0 : WithTop ℝ)))
  · exact (scale _ h).continuous

lemma _root_.LowerSemicontinuous.wtMul {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} (hf : LowerSemicontinuous f) (h : 0 ≤ r) :
    LowerSemicontinuous (fun x => ↑r * f x) :=
  (continuous_scale h).comp_lowerSemicontinuous hf (fun _ _ => mul_le h)

lemma _root_.Filter.Tendsto.wtMul {X : Type*} {l : Filter X}
    {f : X → WithTop ℝ} (hf : Tendsto f l (𝓝 x)) (h : 0 ≤ r) :
    Tendsto (fun i => ↑r * f i) l (𝓝 (↑r * x)) :=
  ((continuous_scale h).tendsto _).comp hf

/-- Right scalar monotonicity on nonnegative reals. -/
lemma mul_le_right (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ≤ b) : ↑a * x ≤ ↑b * x := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  cases x with
  | top => rw [WithTop.mul_top (coe_pos.mpr (ha.trans_lt h)).ne']; exact le_top
  | coe x =>
    rw [← coe_mul, ← coe_mul, coe_le_coe]
    exact mul_le_mul_of_nonneg_right h.le (coe_nonneg.mp hx)

lemma add_mul (ha : 0 ≤ a) (hb : 0 ≤ b) (x : WithTop ℝ) :
    ↑(a + b : ℝ) * x = ↑a * x + ↑b * x := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  cases x with
  | top =>
    rw [WithTop.mul_top (coe_pos.mpr (add_pos_of_pos_of_nonneg h hb)).ne',
      WithTop.mul_top (coe_pos.mpr h).ne', WithTop.top_add]
  | coe x => rw [← coe_mul, _root_.add_mul, coe_add, coe_mul, coe_mul]

lemma cast_nat_mul (n : ℕ) (x : WithTop ℝ) : ↑(n : ℝ) * x = n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, WT.add_mul (by positivity) zero_le_one, ih,
      coe_one, one_mul, succ_nsmul]

end OAI.NumberTheory.HeckeWeil.AR.WT
