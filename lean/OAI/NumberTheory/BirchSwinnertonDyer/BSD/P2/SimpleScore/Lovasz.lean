module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Add
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
Lovász numbers and the finite layer formula. No condition on D at bot/top.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
open Set Filter Topology MeasureTheory

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (f g : SimpleScore L) {a b : ℝ}
variable (D : L → ℝ) {s : Finset ℝ}

@[expose] def jump (a : ℝ) := D (f.level a) - D (f.strict a)

variable {f} in
theorem Grid.strict_eq (hs : f.Grid s) (hab : a < b) (h : ∀ c ∈ s, a < c → b ≤ c) :
    f.strict a = f.level b := by
  apply f.strict_eq
  filter_upwards [Ioc_mem_nhdsGT hab] with x hx
  exact hs hx.2 fun c hc hxc => h c hc (hx.1.trans_le hxc)

/-- Telescope the jumps over a finite grid. -/
private theorem telescope (hs : f.Grid s) (t : Finset ℝ) (a : ℝ)
    (ht : s.filter (a ≤ ·) = t) :
    D (f.level a) - D ⊥ = ∑ b ∈ t, f.jump D b := by
  induction t using Finset.induction_on_min generalizing a with
  | empty =>
    rcases hs.capture a with h | ⟨b,hb,hab,_⟩
    · simp [h]
    · exact False.elim (Finset.notMem_empty b (ht ▸ Finset.mem_filter.mpr ⟨hb,hab⟩))
  | @insert b t hb ih =>
    have hab := (Finset.mem_filter.mp (ht.symm ▸ Finset.mem_insert_self b t :
      b ∈ s.filter (a ≤ ·))).2
    have he : f.level a = f.level b := hs hab fun c hc hac =>
      (Finset.mem_insert.mp (ht ▸ Finset.mem_filter.mpr ⟨hc,hac⟩)).elim Eq.ge
        (fun h => (hb c h).le)
    obtain ⟨x,hx,hxb : b < x⟩ := ((eventually_right_of_grid s b).and self_mem_nhdsWithin).exists
    have hx' : s.filter (x ≤ ·) = t := by
      ext c
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hc,hxc⟩
        have hbc := hxb.trans_le hxc
        exact (Finset.mem_insert.mp (ht ▸ Finset.mem_filter.mpr
          ⟨hc, hab.trans hbc.le⟩)).resolve_left hbc.ne'
      · intro hc
        have hcs : c ∈ s := (Finset.mem_filter.mp (ht.symm ▸
          Finset.mem_insert_of_mem hc : c ∈ s.filter (a ≤ ·))).1
        exact ⟨hcs,hx c hcs (hb c hc)⟩
    rw [he, Finset.sum_insert (fun h => (hb b h).false), ← ih x hx', jump, hs.strict_eq hxb hx]
    ring

theorem sum_jump_ge (hs : f.Grid s) (a) :
    ∑ b ∈ s.filter (a ≤ ·), f.jump D b = D (f.level a) - D ⊥ :=
  (telescope f D hs _ a rfl).symm

theorem sum_jump (hs : f.Grid s) :
    ∑ b ∈ s, f.jump D b = D ⊤ - D ⊥ := by
  obtain ⟨a,ha,has⟩ := (f.eventually_level_top.and
    ((eventually_all_finset s).mpr fun b _ => eventually_le_atBot b)).exists
  simpa only [ha,Finset.filter_true_of_mem has] using f.sum_jump_ge D hs a

private def tick (b v : ℝ) (a : ℝ) := (if a ≤ b then v else 0) - (if a ≤ 0 then v else 0)

private theorem tick_integral (b v : ℝ) :
    Integrable (tick b v) ∧ ∫ a, tick b v a = b*v := by
  rcases le_total 0 b with hb | hb
  · have h : tick b v = (Ioc 0 b).indicator (fun _ => v) := by
      ext a; simp only [tick,indicator,mem_Ioc]; split_ifs <;> grind
    rw [h,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hb]
    exact ⟨(integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne),
      by simp⟩
  · have h : tick b v = (Ioc b 0).indicator (fun _ => -v) := by
      ext a; simp only [tick,indicator,mem_Ioc]; split_ifs <;> grind
    rw [h,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le hb]
    exact ⟨(integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne),
      by simp⟩

@[expose] def lovasz := ∫ a, D (f.level a) - D ((0 : SimpleScore L).level a)

private theorem tick_expansion (hs : f.Grid s) :
    (fun a => D (f.level a) - D ((0 : SimpleScore L).level a)) =
      fun a => ∑ b ∈ s, tick b (f.jump D b) a := by
  funext a
  simp only [tick,Finset.sum_sub_distrib,level_zero]
  rw [← Finset.sum_filter,f.sum_jump_ge D hs]
  by_cases h : a ≤ 0
  · simp_rw [_root_.ite_eq_left h]
    rw [f.sum_jump D hs]; ring
  · simp [h]

theorem integrable_lovasz :
    Integrable (fun a => D (f.level a) - D ((0 : SimpleScore L).level a)) := by
  rw [tick_expansion f D f.grid_grid]
  exact integrable_finsetSum _ fun _ _ => (tick_integral ..).1

theorem sum_weighted_jump (hs : f.Grid s) :
    ∑ a ∈ s, a * f.jump D a = f.lovasz D := by
  rw [lovasz,tick_expansion f D hs,
    integral_finsetSum _ (fun _ _ => (tick_integral ..).1)]
  exact Finset.sum_congr rfl fun _ _ => (tick_integral ..).2.symm

theorem integrable_level_sub :
    Integrable (fun a => D (f.level a) - D (g.level a)) := by
  exact ((f.integrable_lovasz D).sub (g.integrable_lovasz D)).congr (by simp [EventuallyEq])

theorem lovasz_sub_lovasz : f.lovasz D - g.lovasz D = ∫ a, D (f.level a) - D (g.level a) := by
  rw [lovasz,lovasz, ← integral_sub (f.integrable_lovasz D) (g.integrable_lovasz D)]
  simp

theorem integrable_level (hb : D ⊥ = 0) (ht : D ⊤ = 0) :
    Integrable (fun a => D (f.level a)) := by
  simpa [apply_ite D,hb,ht] using f.integrable_lovasz D

theorem lovasz_eq_integral (hb : D ⊥ = 0) (ht : D ⊤ = 0) :
    f.lovasz D = ∫ a, D (f.level a) := by simp [lovasz,apply_ite D,hb,ht]

@[simp] theorem lovasz_const (a) :
    (const a).lovasz D = a * (D ⊤ - D ⊥) := by
  rw [← sum_weighted_jump _ _ (grid_const a)]
  simp [jump]

@[simp] theorem lovasz_zero : (0 : SimpleScore L).lovasz D = 0 := by simp [zero_eq]

@[simp] theorem lovasz_ind (x) : (ind x).lovasz D = D x - D ⊥ := by
  rw [← sum_weighted_jump _ _ (grid_ind x)]
  norm_num [jump]

theorem lovasz_shift (c) :
    (f.shift c).lovasz D = f.lovasz D + c * (D ⊤ - D ⊥) := by
  rw [← sum_weighted_jump _ _ (f.grid_grid.shift c),
    Finset.sum_image (add_left_injective _).injOn,
    ← sum_weighted_jump _ _ f.grid_grid, ← f.sum_jump D f.grid_grid,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp [jump,add_mul]

theorem lovasz_scale (h : 0 ≤ a) :
    (f.scale a).lovasz D = a * f.lovasz D := by
  rcases h.eq_or_lt with rfl | h
  · simp
  rw [← sum_weighted_jump _ _ (f.grid_grid.scale h),
    Finset.sum_image (mul_left_injective₀ h.ne').injOn,
    ← sum_weighted_jump _ _ f.grid_grid,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [jump,level_scale _ h,strict_scale _ h,h.ne']; ring

theorem lovasz_op :
    f.op.lovasz (fun x => D (OrderDual.ofDual x)) = f.lovasz D := by
  rw [← sum_weighted_jump _ _ f.grid_grid.op, Finset.sum_image neg_injective.injOn,
    ← sum_weighted_jump _ _ f.grid_grid]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp [jump]; ring

theorem lovasz_add_fn (E : L → ℝ) :
    f.lovasz (fun x => D x + E x) = f.lovasz D + f.lovasz E := by
  simp only [← sum_weighted_jump _ _ f.grid_grid, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold jump; ring

theorem lovasz_mul_fn (c : ℝ) :
    f.lovasz (fun x => c * D x) = c * f.lovasz D := by
  simp only [← sum_weighted_jump _ _ f.grid_grid, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by unfold jump; ring

theorem lovasz_neg_fn : f.lovasz (fun x => -D x) = -f.lovasz D := by
  simpa using f.lovasz_mul_fn D (-1)

theorem lovasz_sub_fn (E : L → ℝ) :
    f.lovasz (fun x => D x - E x) = f.lovasz D - f.lovasz E := by
  simp [sub_eq_add_neg,lovasz_add_fn,lovasz_neg_fn]

@[simp] theorem lovasz_const_fn (c : ℝ) : f.lovasz (fun _ => c) = 0 := by simp [lovasz]

theorem lovasz_sum_fn {ι : Type*} (s : Finset ι) (D : ι → L → ℝ) :
    f.lovasz (fun x => ∑ i ∈ s, D i x) = ∑ i ∈ s, f.lovasz (D i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ h ih => simp [h,lovasz_add_fn,ih]

variable {K : Type*} [Lattice K] [BoundedOrder K]

theorem lovasz_congr {D : L → ℝ} {E : K → ℝ} {f : SimpleScore L} {g : SimpleScore K}
    (h : ∀ a, D (f.level a) = E (g.level a)) : f.lovasz D = g.lovasz E := by
  obtain ⟨a,hfa,hga⟩ := (f.eventually_level_bot.and g.eventually_level_bot).exists
  obtain ⟨b,hfb,hgb⟩ := (f.eventually_level_top.and g.eventually_level_top).exists
  have hb : D ⊥ = E ⊥ := by simpa only [hfa,hga] using h a
  have ht : D ⊤ = E ⊤ := by simpa only [hfb,hgb] using h b
  simp [lovasz,h,apply_ite D,apply_ite E,hb,ht]

theorem lovasz_le {D : L → ℝ} {E : K → ℝ} {f : SimpleScore L} {g : SimpleScore K}
    (hb : D ⊥ = E ⊥) (ht : D ⊤ = E ⊤) (h : ∀ a, D (f.level a) ≤ E (g.level a)) :
    f.lovasz D ≤ g.lovasz E :=
  integral_mono (f.integrable_lovasz D) (g.integrable_lovasz E) fun a =>
    sub_le_sub (h a) (by simp [apply_ite D,apply_ite E,hb,ht])

theorem lovasz_nonneg (hb : D ⊥ = 0) (ht : D ⊤ = 0) (h : ∀ a, 0 ≤ D (f.level a)) :
    0 ≤ f.lovasz D := by
  rw [lovasz_eq_integral _ _ hb ht]
  exact integral_nonneg h

theorem lovasz_pos (hb : D ⊥ = 0) (ht : D ⊤ = 0) (h : ∀ a, 0 ≤ D (f.level a))
    (ha : 0 < D (f.level a)) : 0 < f.lovasz D := by
  rw [lovasz_eq_integral _ _ hb ht,
    integral_pos_iff_support_of_nonneg h (integrable_level _ _ hb ht)]
  obtain ⟨b,hb',hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (f.left a)
  have hp : 0 < volume (Ioo b a) := by simpa using (show b < a from hb')
  exact hp.trans_le (measure_mono fun t ht =>
    show D (f.level t) ≠ 0 by rw [show f.level t = _ from hs ht]; exact ha.ne')

theorem level_top_of_const_le (hf : const a ≤ f) (hle : b ≤ a) : f.level b = ⊤ :=
  (const_le_iff ..).mp ((const_mono hle).trans hf)

theorem level_bot_of_le_const (hf : f ≤ const a) (hlt : a < b) : f.level b = ⊥ :=
  bot_unique ((hf b).trans (_root_.ite_eq_right hlt.not_ge).le)

theorem lovasz_sub_lovasz_eq_integral (h₁ : const a ≤ f) (h₂ : f ≤ const b)
    (h₃ : const a ≤ g) (h₄ : g ≤ const b) :
    f.lovasz D - g.lovasz D = ∫ t in Ioc a b, D (f.level t) - D (g.level t) := by
  rw [lovasz_sub_lovasz]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rcases le_or_gt t a with h|h
  · rw [level_top_of_const_le _ h₁ h,level_top_of_const_le _ h₃ h,sub_self]
  · have h' : b < t := not_le.mp fun hn => ht ⟨h,hn⟩
    rw [level_bot_of_le_const _ h₂ h',level_bot_of_le_const _ h₄ h',sub_self]

theorem lovasz_eq_integral_Ioc (hb : D ⊥ = 0) (ht : D ⊤ = 0)
    (h₁ : const a ≤ f) (h₂ : f ≤ const b) :
    f.lovasz D = ∫ t in Ioc a b, D (f.level t) := by
  simpa [apply_ite D,hb,ht] using
    lovasz_sub_lovasz_eq_integral f (const a) D h₁ h₂ le_rfl (h₁.trans h₂)

theorem lovasz_le_of_bound (hb : D ⊥ = 0) (ht : D ⊤ = 0) (hab : a ≤ b)
    (h₁ : const a ≤ f) (h₂ : f ≤ const b) {r} (h : ∀ t ∈ Ioc a b, D (f.level t) ≤ r) :
    f.lovasz D ≤ (b-a)*r := by
  rw [lovasz_eq_integral_Ioc _ _ hb ht h₁ h₂]
  apply le_trans (setIntegral_mono_on ((f.integrable_level D hb ht).integrableOn)
    (integrableOn_const (C := r) measure_Ioc_lt_top.ne) measurableSet_Ioc h)
  simp [← intervalIntegral.integral_of_le hab]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
