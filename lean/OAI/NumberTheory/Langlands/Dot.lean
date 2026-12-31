module

public import OAI.NumberTheory.Langlands.PagesBasic

/-!
# Scalar products on a page
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
open Finset

variable {Ω ι κ : Type}

namespace Page

variable [Fintype ι] (p : Page Ω ι)

theorem dot_comm (x y : ι → ℝ) : p.dot x y = p.dot y x :=
  sum_congr rfl fun _ _ => mul_right_comm ..

@[simp]
theorem dot_zero_right (x) : p.dot x 0 = 0 := by simp [dot]

@[simp]
theorem dot_zero_left (x) : p.dot 0 x = 0 := by simp [dot]

theorem dot_add_right (x y z) :
    p.dot x (y + z) = p.dot x y + p.dot x z := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_add_left (x y z) :
    p.dot (x + y) z = p.dot x z + p.dot y z := by
  simp [dot, mul_add, add_mul, sum_add_distrib]

theorem dot_sub_right (x y z) :
    p.dot x (y - z) = p.dot x y - p.dot x z := by
  simp [dot, mul_sub, sum_sub_distrib]

theorem dot_sub_left (x y z) :
    p.dot (x - y) z = p.dot x z - p.dot y z := by
  simp [dot, mul_sub, sub_mul, sum_sub_distrib]

theorem dot_smul_right (x) (a : ℝ) (y) :
    p.dot x (a • y) = a * p.dot x y := by
  simp [dot, mul_sum, mul_left_comm]

theorem dot_smul_left (a : ℝ) (x y) :
    p.dot (a • x) y = a * p.dot x y := by
  rw [dot_comm, dot_smul_right, p.dot_comm y x]

theorem dot_neg_right (x y) : p.dot x (-y) = -p.dot x y := by
  simp [dot]

theorem dot_neg_left (x y) : p.dot (-x) y = -p.dot x y := by
  simp [dot]

theorem dot_sum_right {α} (x) (s : Finset α) (f : α → ι → ℝ) :
    p.dot x (∑ a ∈ s, f a) = ∑ a ∈ s, p.dot x (f a) := by
  simp only [dot, Finset.sum_apply, mul_sum]
  rw [sum_comm]

theorem dot_sum_left {α} (s : Finset α) (f : α → ι → ℝ) (x) :
    p.dot (∑ a ∈ s, f a) x = ∑ a ∈ s, p.dot (f a) x := by
  rw [dot_comm, dot_sum_right]
  exact sum_congr rfl fun _ _ => dot_comm ..

variable [Finite Ω] [Nonempty Ω]

omit [Fintype ι] in
theorem weight_nonneg (i) : 0 ≤ p.weight i :=
  Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := p.Letter i)))

theorem dot_self_nonneg (x) : 0 ≤ p.dot x x := by
  apply sum_nonneg
  intro i _
  rw [mul_assoc]
  exact mul_nonneg (p.weight_nonneg i) (mul_self_nonneg _)

omit [Fintype ι] [Finite Ω] in
theorem count_part (s : Set ι) [Fintype s] :
    (p.part s).count = ∏ i : s, Nat.card (p.Letter i) := by
  rw [← Nat.card_pi]
  exact Partn.count_eq rfl (Prod.fst_surjective.comp (p.split s).surjective)

omit [Fintype ι] in
theorem mass_part (s : Set ι) [Fintype s] :
    (p.part s).mass = ∑ i : s, p.weight i := by
  rw [Partn.mass, count_part, Nat.cast_prod, Real.log_prod]
  · rfl
  intro i _
  exact_mod_cast (Nat.card_pos (α := p.Letter i)).ne'

theorem mass_part_indicator (s : Set ι) :
    (p.part s).mass = ∑ i, s.indicator p.weight i := by
  classical
  rw [mass_part, ← Finset.sum_subtype (s := {a | a ∈ s}) (by simp)]
  simp [Set.indicator, ← sum_filter]

theorem sum_weight : ∑ i, p.weight i = Real.log (Nat.card Ω) := by
  have := p.mass_part_indicator Set.univ
  simpa [Partn.mass] using this.symm

theorem dot_indicator (s t : Set ι) :
    p.dot (s.indicator 1) (t.indicator 1) = (p.part (s ∩ t)).mass := by
  rw [mass_part_indicator]
  apply sum_congr rfl
  intro i _
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

theorem dot_indicator_one (s : Set ι) :
    p.dot (s.indicator 1) 1 = (p.part s).mass := by
  simpa using p.dot_indicator s Set.univ

theorem dot_one_one :
    p.dot 1 1 = Real.log (Nat.card Ω) := by
  simp [dot, sum_weight]

omit [Finite Ω] [Nonempty Ω] [Fintype ι] in
theorem part_lt (x : ι → ℝ) (t) :
    p.part {i | t < x i} = (⨆ u, ⨆ _ : t < u, p.part {i | u ≤ x i}) := by
  ext
  simp only [same_part, Set.mem_ofPred_eq, Partn.same_iSup]
  exact ⟨fun h _ hu i hi => h i (hu.trans_le hi), fun h i hi => h _ hi i le_rfl⟩

theorem mass_part_eq (x : ι → ℝ) (t) :
    (p.part {i | x i = t}).mass =
    (p.point x |>.cut t).mass - (⨆ u, ⨆ _ : t < u, (p.point x).cut u).mass := by
  simp only [cut_point, ← part_lt, mass_part_indicator, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_trichotomy (x i) t with h | h | h
  · simp [h.ne, not_le.mpr h, not_lt.mpr h.le]
  · simp [h]
  · simp [h.ne', h.le, h]

theorem sum_eq (x : ι → ℝ) (f : ℝ → ℝ) (s : Finset ℝ) (h : ∀ i, x i ∈ s) :
    ∑ i, p.weight i * f (x i) = ∑ t ∈ s, (p.part {i | x i = t}).mass * f t := by
  simp only [mass_part_indicator, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [Set.indicator, ite_mul, h]

theorem sum_congr_of_point_eq [Fintype κ] (q : Page Ω κ) (x y) (f : ℝ → ℝ)
    (h : p.point x = q.point y) :
    ∑ i, p.weight i * f (x i) = ∑ j, q.weight j * f (y j) := by
  let s := univ.image x ∪ univ.image y
  rw [p.sum_eq x f s (by simp [s]), q.sum_eq y f s (by simp [s])]
  simp only [mass_part_eq, h]

theorem energy_point (x) :
    (p.point x).energy = p.dot x x := by
  have h : ∃ e : ℝ, ∀ (κ : Type) [Fintype κ] (q : Page Ω κ) y,
      p.point x = q.point y → e = q.dot y y := by
    refine ⟨p.dot x x, ?_⟩
    intro κ inst q y he
    simpa only [dot, mul_assoc] using p.sum_congr_of_point_eq q x y (fun t => t * t) he
  exact Classical.epsilon_spec h _ p x rfl

end Page

variable [Finite Ω] [Nonempty Ω]

theorem BookPoint.energy_nonneg (z : BookPoint Ω) : 0 ≤ z.energy := by
  obtain ⟨ι, h, p, x, rfl⟩ := z.exists_page
  rw [Page.energy_point]
  exact p.dot_self_nonneg _

@[simp] theorem BookPoint.energy_zero : (0 : BookPoint Ω).energy = 0 := by
  simpa using (Page.one Ω).energy_point 0

theorem BookPoint.energy_scale (z : BookPoint Ω) {a : ℝ} (ha : 0 ≤ a) :
    (z.scale a).energy = a ^ 2 * z.energy := by
  obtain ⟨ι, h, p, x, rfl⟩ := z.exists_page
  rw [← Page.point_smul _ _ ha]
  rw [Page.energy_point, Page.energy_point, Page.dot_smul_left, Page.dot_smul_right, sq, mul_assoc]

@[simp] theorem Reading.energy_point (r : Reading Ω) : r.point.energy = r.part.mass := by
  obtain ⟨ι, h, p, s, rfl⟩ := r.exists_page
  rw [← Page.point_indicator, Page.energy_point, Page.dot_indicator, Set.inter_self, Page.part_read]

theorem Reading.energy_negPoint (r : Reading Ω) :
    r.negPoint.energy = Real.log (Nat.card Ω) - r.part.mass := by
  obtain ⟨ι, h, p, s, rfl⟩ := r.exists_page
  rw [← Page.point_indicator_sub_one, Page.energy_point, Page.dot_sub_left, Page.dot_comm _ 1,
    Page.dot_sub_right, Page.dot_sub_left, Page.dot_indicator, Page.dot_indicator_one,
    Page.dot_one_one, Set.inter_self, Page.part_read]
  abel

end OAI.NumberTheory.Langlands
