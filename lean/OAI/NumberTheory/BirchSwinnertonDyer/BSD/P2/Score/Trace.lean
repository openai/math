module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Laws
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer.Layer

/-!
# Traces and integrated gap
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open MeasureTheory SharedCat Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

variable {f g : Score L}

@[simp] theorem trace_const (a) : (const a : Score L).trace = a * size (⊤ : L) := by
  rw [trace, law_const, integral_smul_measure]
  simp [size_nonneg, mul_comm]

@[simp] theorem trace_zero : (0 : Score L).trace = 0 := by
  simp [zero_eq]

@[simp] theorem trace_op (f : Score L) : f.op.trace = - f.trace := by
  unfold trace
  rw [law_op, integral_map, integral_neg]
  all_goals fun_prop

theorem trace_fst (f g : Score L) : f.trace = ∫ z, z.1 ∂(f.pair g) := by
  rw [trace, ← f.pair_fst g, integral_map]
  all_goals fun_prop

theorem trace_snd (f g : Score L) : g.trace = ∫ z, z.2 ∂(f.pair g) := by
  rw [trace, ← f.pair_snd g, integral_map]
  all_goals fun_prop

theorem trace_add (hf : f.L1) (hg : g.L1) : (f + g).trace = f.trace + g.trace := by
  rw [trace, law_add, integral_map, integral_add (hf.fst g) (hg.snd f),
    ← trace_fst, ← trace_snd]
  all_goals fun_prop

theorem trace_shift (hf : f.L1) (a) :
    (f.shift a).trace = f.trace + a * size (⊤ : L) := by
  rw [← add_const, trace_add hf (L1.const _), trace_const]

theorem trace_scale (f : Score L) {a} (ha : 0 ≤ a) :
    (f.scale a).trace = a * f.trace := by
  unfold trace
  rw [law_scale _ ha, integral_map, integral_const_mul]
  all_goals fun_prop

theorem trace_mono (hf : f.L1) (hg : g.L1) (h : f ≤ g) : f.trace ≤ g.trace := by
  rw [f.trace_fst g, f.trace_snd g]
  exact integral_mono_ae (hf.fst _) (hg.snd _) ((le_iff_pair ..).mp h)

theorem eq_of_le_of_trace (hf : f.L1) (hg : g.L1) (h : f ≤ g) (h' : g.trace ≤ f.trace) :
    f = g := by
  apply le_antisymm h
  rw [le_iff_pair, ← pair_swap, ae_map_iff (by fun_prop)
    (measurableSet_le measurable_fst measurable_snd)]
  have he : (∫ z, z.2 - z.1 ∂(f.pair g)) = 0 := by
    rw [integral_sub (hg.snd f) (hf.fst g), ← trace_fst, ← trace_snd, sub_eq_zero]
    exact h'.antisymm (trace_mono hf hg h)
  rw [integral_eq_zero_iff_of_nonneg_ae _ ((hg.snd f).sub' (hf.fst g))] at he
  · exact he.mono fun z hz => (sub_eq_zero.mp hz).le
  · exact ((le_iff_pair ..).mp h).mono fun _ hz => sub_nonneg.mpr hz

theorem trace_grade (hf : f.L1) (a b : L) [Fact (a ≤ b)] :
    (f.grade a b).trace = (f.restrict b).trace - (f.restrict a).trace := by
  rw [eq_sub_iff_add_eq]
  unfold trace
  rw [← f.law_grade a b]
  exact (integral_add_measure (hf.grade a b) (hf.restrict a)).symm

theorem trace_layer (hf : f.L1) :
    f.trace = ∫ a, size (f.level a) - if a ≤ 0 then size (⊤ : L) else 0 := by
  simpa [trace] using (Layer.layer_cake _ hf).2

theorem L1.integrable_layer (hf : f.L1) :
    Integrable (fun a => size (f.level a) - if a ≤ 0 then size (⊤ : L) else 0) := by
  simpa using (Layer.layer_cake _ hf).1

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
theorem level_top_of_le {a t : ℝ} (ha : const a ≤ f) (ht : t ≤ a) :
    f.level t = ⊤ :=
  (const_le_iff _).mp ((const_mono ht).trans ha)

omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
theorem level_bot_of_lt {a t : ℝ} (ha : f ≤ const a) (ht : a < t) :
    f.level t = ⊥ := by
  simpa [ht.not_ge] using ha t

theorem trace_interval {a b : ℝ} (hab : a ≤ b) (ha : const a ≤ f) (hb : f ≤ const b) :
    f.trace = a * size (⊤ : L) + ∫ t in a..b, size (f.level t) := by
  have hf : f.Bounded := ⟨a, b, ha, hb⟩
  rw [trace_layer hf.l1, add_comm]
  exact (Layer.on_interval _ _ hab
    (fun _ ht => by rw [level_top_of_le ha ht])
    (fun _ ht => by rw [level_bot_of_lt hb ht, size_bot])
    hf.l1.integrable_layer).2

theorem trace_sub (hf : f.L1) (hg : g.L1) :
    f.trace - g.trace = ∫ a, size (f.level a) - size (g.level a) := by
  rw [trace_layer hf, trace_layer hg,
    ← integral_sub hf.integrable_layer hg.integrable_layer]
  simp

theorem integrable_level_sub (hf : f.L1) (hg : g.L1) :
    Integrable (fun a => size (f.level a) - size (g.level a)) := by
  simpa using hf.integrable_layer.sub' hg.integrable_layer

theorem trace_sup_add_inf (hf : f.L1) (hg : g.L1) :
    (f ⊔ g).trace + (f ⊓ g).trace = f.trace + g.trace := by
  rw [trace_layer (hf.sup hg), trace_layer (hf.inf hg), trace_layer hf, trace_layer hg,
    ← integral_add (hf.sup hg).integrable_layer (hf.inf hg).integrable_layer,
    ← integral_add hf.integrable_layer hg.integrable_layer]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [level_sup, level_inf]
  linarith [size_inf_add_size_sup (f.level t) (g.level t)]

/-! ### The integrated gap -/

theorem d₁_trace (hf : f.L1) (hg : g.L1) :
    f.d₁ g = (f ⊔ g).trace - (f ⊓ g).trace := by
  rw [trace_sub (hf.sup hg) (hf.inf hg)]
  simp only [d₁, LengthLattice.dist_eq, level_sup, level_inf]

theorem d₁_of_le (hf : f.L1) (hg : g.L1) (h : f ≤ g) : f.d₁ g = g.trace - f.trace := by
  rw [d₁_trace hf hg, sup_eq_right.mpr h, inf_eq_left.mpr h]

theorem integrable_gap (hf : f.L1) (hg : g.L1) :
    Integrable (fun a => dist (f.level a) (g.level a)) := by
  simpa only [LengthLattice.dist_eq, level_sup, level_inf] using
    integrable_level_sub (hf.sup hg) (hf.inf hg)

theorem d₁_pair (hf : f.L1) (hg : g.L1) :
    f.d₁ g = ∫ z, |z.1 - z.2| ∂(f.pair g) := by
  rw [d₁_trace hf hg, trace, trace, law_sup, law_inf,
    integral_map, integral_map, ← integral_sub]
  · simp [max_sub_min_eq_abs, abs_sub_comm]
  · exact (hf.fst g).sup (hg.snd f)
  · exact (hf.fst g).inf (hg.snd f)
  all_goals fun_prop

section
omit [LengthLattice L] [CompleteSpace L]

theorem d₁_comm [LengthLattice L] [CompleteSpace L] (f g : Score L) : f.d₁ g = g.d₁ f := by
  simp only [d₁, dist_comm]

theorem d₁_nonneg [LengthLattice L] [CompleteSpace L] (f g : Score L) : 0 ≤ f.d₁ g := by
  exact integral_nonneg (fun _ => dist_nonneg)

@[simp] theorem d₁_self [LengthLattice L] [CompleteSpace L] (f : Score L) : f.d₁ f = 0 := by
  simp [d₁]

end

theorem d₁_eq_zero (hf : f.L1) (hg : g.L1) : f.d₁ g = 0 ↔ f = g := by
  refine ⟨?_, by rintro rfl; exact d₁_self _⟩
  rw [d₁_trace hf hg, sub_eq_zero]
  intro h
  have he := eq_of_le_of_trace (hf.inf hg) (hf.sup hg)
    (inf_le_left.trans le_sup_left) h.le
  exact le_antisymm (le_sup_left.trans (he.ge.trans inf_le_right))
    (le_sup_right.trans (he.ge.trans inf_le_left))

theorem abs_trace_sub_le (hf : f.L1) (hg : g.L1) : |f.trace - g.trace| ≤ f.d₁ g := by
  rw [trace_sub hf hg]
  apply le_trans (abs_integral_le_integral_abs)
  apply integral_mono (integrable_level_sub hf hg).abs (integrable_gap hf hg)
  intro t
  simpa only [Real.dist_eq] using dist_size_le (f.level t) (g.level t)

variable {k : Score L}

theorem d₁_triangle (hf : f.L1) (hg : g.L1) (hk : k.L1) :
    f.d₁ k ≤ f.d₁ g + g.d₁ k := by
  unfold d₁
  rw [← integral_add (integrable_gap hf hg) (integrable_gap hg hk)]
  exact integral_mono (integrable_gap hf hk)
    ((integrable_gap hf hg).add (integrable_gap hg hk))
    fun _ => dist_triangle ..

theorem d₁_sup (hf : f.L1) (hg : g.L1) (hk : k.L1) : (f ⊔ k).d₁ (g ⊔ k) ≤ f.d₁ g := by
  exact integral_mono (integrable_gap (hf.sup hk) (hg.sup hk))
    (integrable_gap hf hg) fun _ => dist_sup_right_le ..

theorem d₁_inf (hf : f.L1) (hg : g.L1) (hk : k.L1) : (f ⊓ k).d₁ (g ⊓ k) ≤ f.d₁ g := by
  exact integral_mono (integrable_gap (hf.inf hk) (hg.inf hk))
    (integrable_gap hf hg) fun _ => dist_inf_right_le ..

theorem d₁_add (hf : f.L1) (hg : g.L1) (hk : k.L1) : (f + k).d₁ (g + k) ≤ f.d₁ g := by
  rw [d₁_trace (hf.add hk) (hg.add hk), d₁_trace hf hg]
  have h₁ := trace_mono ((hf.add hk).sup (hg.add hk)) ((hf.sup hg).add hk)
    (sup_le (add_mono le_sup_left le_rfl) (add_mono le_sup_right le_rfl))
  have h₂ := trace_mono ((hf.inf hg).add hk) ((hf.add hk).inf (hg.add hk))
    (le_inf (add_mono inf_le_left le_rfl) (add_mono inf_le_right le_rfl))
  rw [trace_add (hf.sup hg) hk] at h₁
  rw [trace_add (hf.inf hg) hk] at h₂
  linarith

theorem d₁_scale (hf : f.L1) (hg : g.L1) {a} (ha : 0 ≤ a) :
    (f.scale a).d₁ (g.scale a) = a * f.d₁ g := by
  rw [d₁_trace (hf.scale _) (hg.scale _), ← scale_sup, ← scale_inf,
    trace_scale _ ha, trace_scale _ ha, d₁_trace hf hg, mul_sub]

theorem d₁_shift (hf : f.L1) (hg : g.L1) (a) :
    (f.shift a).d₁ (g.shift a) = f.d₁ g := by
  rw [d₁_trace (hf.shift _) (hg.shift _), ← shift_sup, ← shift_inf,
    trace_shift (hf.sup hg), trace_shift (hf.inf hg), d₁_trace hf hg]
  ring

theorem d₁_op (hf : f.L1) (hg : g.L1) : f.op.d₁ g.op = f.d₁ g := by
  rw [d₁_trace hf.op hg.op, ← op_inf, ← op_sup, trace_op, trace_op, d₁_trace hf hg]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
