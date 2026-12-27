module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.LawCore

/-!
# Score laws

Corollaries of the two-score description. Finiteness of moments.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open MeasureTheory SharedCat Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

variable (f g : Score L)

private lemma map_rect {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → ℝ × ℝ} (hφ : Measurable φ) (a b : ℝ) :
    (μ.map φ).real (Ici a ×ˢ Ici b) = μ.real (φ ⁻¹' (Ici a ×ˢ Ici b)) := by
  rw [measureReal_def, Measure.map_apply hφ (measurableSet_Ici.prod measurableSet_Ici)]
  rfl
@[simp] theorem pair_swap : (f.pair g).map Prod.swap = g.pair f := by
  refine ext_real_rect fun a b => ?_
  rw [map_rect (by fun_prop), show Prod.swap ⁻¹' _ = Ici b ×ˢ Ici a by
    ext; exact and_comm, pair_rect, pair_rect, inf_comm]

@[simp] theorem pair_univ : (f.pair g).real univ = size (⊤ : L) := by
  rw [← f.law_univ, ← f.pair_fst g]
  rw [measureReal_def, measureReal_def, Measure.map_apply measurable_fst MeasurableSet.univ,
    preimage_univ]

theorem pair_self : f.pair f = f.law.map (fun x => (x, x)) := by
  refine ext_real_rect fun a b => ?_
  rw [map_rect (by fun_prop), pair_rect,
    show (fun x => (x, x)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) by ext; simp,
    law_Ici]
  rcases le_total a b with h | h
  · rw [max_eq_right h, inf_eq_right.mpr (f.antitone h)]
  · rw [max_eq_left h, inf_eq_left.mpr (f.antitone h)]

theorem pair_const (a) : f.pair (const a) = f.law.map (fun x => (x, a)) := by
  refine ext_real_rect fun x y => ?_
  rw [map_rect (by fun_prop), pair_rect, level_const]
  split
  · rename_i h
    rw [show (fun x => (x, a)) ⁻¹' _ = Ici x by ext; simp [h]]
    simp
  · rename_i h
    rw [show (fun x => (x, a)) ⁻¹' _ = ∅ by ext; simp [h]]
    simp

theorem law_const (a) :
    (const a : Score L).law = ENNReal.ofReal (size (⊤ : L)) • Measure.dirac a := by
  have : IsFiniteMeasure (ENNReal.ofReal (size (⊤ : L)) • Measure.dirac a) :=
    ⟨by simp⟩
  refine ext_real_Ici fun x => ?_
  by_cases h : x ≤ a
  · rw [law_Ici]
    simp [measureReal_def, h, size_nonneg]
  · rw [law_Ici]
    simp [measureReal_def, h]

theorem law_op : f.op.law = f.law.map (fun x => -x) := by
  rw [← pair_fst _ f.op, pair_op, ← f.pair_fst f,
    Measure.map_map, Measure.map_map]
  · rfl
  all_goals fun_prop

theorem pair_shift (a) :
    (f.shift a).pair g = (f.pair g).map (fun z => (z.1 + a, z.2)) := by
  refine ext_real_rect fun x y => ?_
  rw [map_rect (by fun_prop), pair_rect, level_shift,
    show (fun z => (z.1 + a, z.2)) ⁻¹' _ = Ici (x-a) ×ˢ Ici y by ext; simp [Prod.le_def],
    pair_rect]

theorem law_shift (a) : (f.shift a).law = f.law.map (fun x => x + a) := by
  rw [← add_const, law_add, pair_const, Measure.map_map]
  · rfl
  all_goals fun_prop

theorem pair_scale {a} (ha : 0 ≤ a) :
    (f.scale a).pair g = (f.pair g).map (fun z => (a * z.1, z.2)) := by
  rcases ha.eq_or_lt with rfl | h
  · simp only [scale_zero, zero_mul]
    rw [zero_eq, ← pair_swap, pair_const, ← pair_snd f, Measure.map_map, Measure.map_map]
    · rfl
    all_goals fun_prop
  refine ext_real_rect fun x y => ?_
  rw [map_rect (by fun_prop), pair_rect, level_scale _ h,
    show (fun z => (a * z.1, z.2)) ⁻¹' _ = Ici (x/a) ×ˢ Ici y by
      ext; simp [Prod.le_def, div_le_iff₀' h],
    pair_rect]

theorem law_scale {a} (ha : 0 ≤ a) : (f.scale a).law = f.law.map (fun x => a * x) := by
  rw [← pair_fst _ f, pair_scale _ _ ha, ← f.pair_fst f, Measure.map_map, Measure.map_map]
  · rfl
  all_goals fun_prop

theorem law_inf_const (a) :
    (f ⊓ const a).law = f.law.map (fun x => min x a) := by
  rw [law_inf, pair_const, Measure.map_map]
  · rfl
  all_goals fun_prop

theorem law_sup_const (a) :
    (f ⊔ const a).law = f.law.map (fun x => max x a) := by
  rw [law_sup, pair_const, Measure.map_map]
  · rfl
  all_goals fun_prop

theorem const_le_iff_ae (a : ℝ) : const a ≤ f ↔ ∀ᵐ x ∂f.law, a ≤ x := by
  rw [const_le_iff, ae_iff, ← measureReal_eq_zero_iff]
  change _ ↔ f.law.real (Ici a)ᶜ = 0
  rw [measureReal_compl measurableSet_Ici, law_Ici, law_univ, sub_eq_zero, eq_comm (a := size _),
    size_eq_size_top]

theorem le_const_iff_ae (a : ℝ) : f ≤ const a ↔ ∀ᵐ x ∂f.law, x ≤ a := by
  rw [le_const_iff, ae_iff, ← measureReal_eq_zero_iff,
    show {x | ¬ x ≤ a} = Ioi a from Set.ext fun _ => not_le, law_Ioi, size_eq_zero]

theorem level_le_iff_pair (a b : ℝ) :
    f.level a ≤ g.level b ↔ ∀ᵐ z ∂(f.pair g), a ≤ z.1 → b ≤ z.2 := by
  have h : (f.pair g).real (Prod.fst ⁻¹' Ici a) = size (f.level a) := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst measurableSet_Ici, pair_fst,
      ← measureReal_def, law_Ici]
  rw [ae_iff, ← measureReal_eq_zero_iff,
    show {z : ℝ × ℝ | ¬ (a ≤ z.1 → b ≤ z.2)} = Prod.fst ⁻¹' Ici a \ (Ici a ×ˢ Ici b) by
      ext; simp only [_root_.Set.mem_ofPred, mem_sdiff, mem_preimage, mem_Ici, mem_prod_eq]; tauto,
    measureReal_sdiff (s₁ := Prod.fst ⁻¹' Ici a) (fun z hz => hz.1)
      (measurableSet_Ici.prod measurableSet_Ici),
    h, pair_rect, sub_eq_zero, ← inf_eq_left]
  exact ⟨fun e => by rw [e], fun e => eq_of_le_of_size_le inf_le_left e.le⟩

theorem le_iff_pair (f g : Score L) : f ≤ g ↔ ∀ᵐ z ∂(f.pair g), z.1 ≤ z.2 := by
  constructor
  · intro h
    filter_upwards [ae_all_iff.mpr fun q : ℚ => (level_le_iff_pair ..).mp (h ↑q)] with z hz
    by_contra! hh
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hh
    exact hq.not_ge (hz q hq'.le)
  · exact fun h a => (level_le_iff_pair ..).mpr (h.mono fun _ h' ha => ha.trans h')

theorem law_grade (a b : L) [Fact (a ≤ b)] :
    (f.grade a b).law + (f.restrict a).law = (f.restrict b).law := by
  refine ext_real_Ici fun x => ?_
  rw [measureReal_add_apply, law_Ici, law_Ici, law_Ici, size_Icc, size_Iic, size_Iic,
    level_grade, level_restrict, level_restrict, coe_gradeMap, coe_restrictMap, coe_restrictMap]
  have h := size_inf_add_size_sup (f.level x ⊓ b) a
  rw [inf_assoc, inf_eq_right.mpr (Fact.out : a ≤ b)] at h
  linarith

@[simp] theorem law_restrict_top : (f.restrict ⊤).law = f.law := by
  refine ext_real_Ici fun x => ?_
  simp [size_Iic]

@[simp] theorem law_restrict_bot : (f.restrict ⊥).law = 0 := by
  refine ext_real_Ici fun x => ?_
  simp [size_Iic]

theorem law_restrict_mono : Monotone (fun a => (f.restrict a).law) := by
  intro a b hab
  have : Fact (a ≤ b) := ⟨hab⟩
  dsimp only
  rw [← law_grade f a b]
  intro s; rw [Measure.add_apply]; exact le_add_self

theorem law_restrict_le (a : L) : (f.restrict a).law ≤ f.law := by
  rw [← f.law_restrict_top]
  exact f.law_restrict_mono le_top

theorem law_grade_le (a b : L) [Fact (a ≤ b)] : (f.grade a b).law ≤ f.law := by
  apply le_trans _ (f.law_restrict_le b)
  rw [← f.law_grade a b]
  intro s; rw [Measure.add_apply]; exact le_self_add

variable {f g}

omit [CompleteSpace L] in
theorem L2.l1 [CompleteSpace L] {f : Score L} (h : f.L2) : f.L1 :=
  MemLp.integrable (by norm_num) h

theorem Bounded.l2 (h : f.Bounded) : f.L2 := by
  obtain ⟨a, b, ha, hb⟩ := h
  refine MemLp.of_bound (by fun_prop) (max (-a) b) ?_
  filter_upwards [(f.const_le_iff_ae _).mp ha, (f.le_const_iff_ae _).mp hb] with x hx hx'
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg hx).trans (le_max_left ..)), hx'.trans (le_max_right ..)⟩

theorem Bounded.l1 (h : f.Bounded) : f.L1 := h.l2.l1

namespace L1

@[simp] theorem const (a) : (Score.const a : Score L).L1 := (Bounded.const a).l1

@[simp] theorem zero : (0 : Score L).L1 := const 0

variable (hf : f.L1)
include hf

theorem fst (g) : Integrable Prod.fst (f.pair g) := by
  rw [L1, ← f.pair_fst g, integrable_map_measure] at hf
  · exact hf
  all_goals fun_prop

theorem snd (g) : Integrable Prod.snd ((g : Score L).pair f) := by
  rw [L1, ← g.pair_snd f, integrable_map_measure] at hf
  · exact hf
  all_goals fun_prop

theorem op : f.op.L1 := by
  rw [L1, law_op, integrable_map_measure]
  · exact Integrable.neg hf
  all_goals fun_prop

theorem add (hg : g.L1) : (f + g).L1 := by
  rw [L1, law_add, integrable_map_measure]
  · exact (hf.fst g).add (hg.snd f)
  all_goals fun_prop

theorem shift (a) : (f.shift a).L1 := by
  rw [← add_const]
  exact hf.add (const _)

theorem scale (a) : (f.scale a).L1 := by
  rcases le_total a 0 with h | h
  · simp [scale_of_nonpos _ h]
  rw [L1, law_scale _ h, integrable_map_measure]
  · exact Integrable.const_mul hf _
  all_goals fun_prop

theorem sup (hg : g.L1) : (f ⊔ g).L1 := by
  rw [L1, law_sup, integrable_map_measure]
  · exact (hf.fst g).sup (hg.snd f)
  all_goals fun_prop

theorem inf (hg : g.L1) : (f ⊓ g).L1 := by
  rw [L1, law_inf, integrable_map_measure]
  · exact (hf.fst g).inf (hg.snd f)
  all_goals fun_prop

theorem restrict (a) : (f.restrict a).L1 :=
  Integrable.mono_measure hf (law_restrict_le f a)

theorem grade (a b : L) [Fact (a ≤ b)] : (f.grade a b).L1 :=
  Integrable.mono_measure hf (law_grade_le f a b)

end L1

namespace L2

@[simp] theorem const (a) : (Score.const a : Score L).L2 := (Bounded.const a).l2

@[simp] theorem zero : (0 : Score L).L2 := const 0

variable (hf : f.L2)
include hf

theorem fst (g) : MemLp Prod.fst 2 (f.pair g) := by
  rw [L2, ← f.pair_fst g, memLp_map_measure_iff] at hf
  · exact hf
  all_goals fun_prop

theorem snd (g) : MemLp Prod.snd 2 ((g : Score L).pair f) := by
  rw [L2, ← g.pair_snd f, memLp_map_measure_iff] at hf
  · exact hf
  all_goals fun_prop

theorem op : f.op.L2 := by
  rw [L2, law_op, memLp_map_measure_iff]
  · exact MemLp.neg hf
  all_goals fun_prop

theorem add (hg : g.L2) : (f + g).L2 := by
  rw [L2, law_add, memLp_map_measure_iff]
  · exact (hf.fst g).add (hg.snd f)
  all_goals fun_prop

theorem shift (a) : (f.shift a).L2 := by
  rw [← add_const]
  exact hf.add (const _)

theorem scale (a) : (f.scale a).L2 := by
  rcases le_total a 0 with h | h
  · simp [scale_of_nonpos _ h]
  rw [L2, law_scale _ h, memLp_map_measure_iff]
  · exact MemLp.const_mul hf _
  all_goals fun_prop

theorem sup (hg : g.L2) : (f ⊔ g).L2 := by
  rw [L2, law_sup, memLp_map_measure_iff]
  · exact (hf.fst g).sup (hg.snd f)
  all_goals fun_prop

theorem inf (hg : g.L2) : (f ⊓ g).L2 := by
  rw [L2, law_inf, memLp_map_measure_iff]
  · exact (hf.fst g).inf (hg.snd f)
  all_goals fun_prop

theorem restrict (a) : (f.restrict a).L2 :=
  MemLp.mono_measure (law_restrict_le f a) hf

theorem grade (a b : L) [Fact (a ≤ b)] : (f.grade a b).L2 :=
  MemLp.mono_measure (law_grade_le f a b) hf

end L2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
