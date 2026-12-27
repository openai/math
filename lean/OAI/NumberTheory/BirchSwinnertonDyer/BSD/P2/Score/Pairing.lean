module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer.Layer


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
open SharedCat MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]

/-- Restriction degree. -/
@[expose] def deg (f : Score L) (x : L) : ℝ :=
  (f.restrict x).trace

variable {f g h : Score L}

@[simp] theorem deg_top (f : Score L) : f.deg ⊤ = f.trace := by simp [deg, trace]

@[simp] theorem deg_bot (f : Score L) : f.deg ⊥ = 0 := by simp [deg, trace]

@[simp] theorem deg_const (a : ℝ) (x : L) :
    (const a).deg x = a * size x := by
  simp [deg, restrict, size_Iic]

theorem deg_mono (hf : f.L1) (hg : g.L1) (hfg : f ≤ g) (x) :
    f.deg x ≤ g.deg x :=
  trace_mono (hf.restrict x) (hg.restrict x) (map_mono _ _ hfg)

theorem deg_sub (hf : f.L1) (x y : L) [Fact (x ≤ y)] :
    f.deg y - f.deg x = (f.grade x y).trace :=
  (trace_grade hf x y).symm

theorem deg_shift (hf : f.L1) (c) (x : L) :
    (f.shift c).deg x = f.deg x + c * size x :=
  trace_shift (hf.restrict x) _

theorem deg_scale (f : Score L) {a : ℝ} (ha : 0 ≤ a) (x) :
    (f.scale a).deg x = a * f.deg x := by
  rw [deg, restrict, map_scale, trace_scale _ ha]; rfl

theorem deg_add (hf : f.L1) (hg : g.L1) (x) :
    f.deg x + g.deg x ≤ (f + g).deg x := by
  rw [deg, deg, ← trace_add (hf.restrict x) (hg.restrict x)]
  refine trace_mono ((hf.restrict x).add (hg.restrict x)) ((hf.add hg).restrict x)
    (map_add_ge _ _ _ _ (fun y z => Subtype.ext ?_))
  change (y ⊓ z) ⊓ x = (y ⊓ x) ⊓ (z ⊓ x)
  rw [inf_inf_inf_comm y x z x, inf_idem]

theorem deg_delta_mono (hf : f.L1) (hg : g.L1) (hfg : f ≤ g)
    {x y : L} (hxy : x ≤ y) :
    f.deg y - f.deg x ≤ g.deg y - g.deg x := by
  have : Fact (x ≤ y) := ⟨hxy⟩
  rw [deg_sub hf, deg_sub hg]
  exact trace_mono (hf.grade x y) (hg.grade x y) (map_mono _ _ hfg)

theorem deg_sub_le (hf : f.L1) (hg : g.L1) (hfg : f ≤ g) (x) :
    g.deg x - f.deg x ≤ g.trace - f.trace := by
  rw [← deg_top, ← deg_top]
  linarith [deg_delta_mono hf hg hfg (le_top (a := x))]

theorem deg_delta_abs (hf : f.L1) {c} (ha : const (-c) ≤ f) (hb : f ≤ const c)
    {x y : L} (hxy : x ≤ y) :
    |f.deg y - f.deg x| ≤ c * (size y - size x) := by
  have h₁ := deg_delta_mono (L1.const _) hf ha hxy
  have h₂ := deg_delta_mono hf (L1.const _) hb hxy
  rw [deg_const, deg_const] at h₁ h₂
  exact abs_le.mpr (by constructor <;> linarith)

theorem deg_layer (hf : f.L1) (x) :
    f.deg x = ∫ a, size (f.level a ⊓ x) - if a ≤ 0 then size x else 0 :=
  trace_layer (hf.restrict x)

theorem L1.integrable_deg_layer (hf : f.L1) (x) :
    Integrable (fun a => size (f.level a ⊓ x) - if a ≤ 0 then size x else 0) :=
  (hf.restrict x).integrable_layer

theorem deg_interval {a b} (hab : a ≤ b) (ha : const a ≤ f) (hb : f ≤ const b)
    (x : L) :
    f.deg x = a * size x + ∫ t in a..b, size (f.level t ⊓ x) := by
  refine trace_interval hab (f := f.restrict x) ?_ ?_
  · simpa [restrict] using map_mono _ (isMap_restrict x) ha
  · simpa [restrict] using map_mono _ (isMap_restrict x) hb

theorem deg_supermodular (hf : f.L1) (x y : L) :
    f.deg x + f.deg y ≤ f.deg (x ⊓ y) + f.deg (x ⊔ y) := by
  simp_rw [deg_layer hf, ← integral_add (hf.integrable_deg_layer _)
    (hf.integrable_deg_layer _)]
  refine integral_mono ((hf.integrable_deg_layer _).add (hf.integrable_deg_layer _))
    ((hf.integrable_deg_layer _).add (hf.integrable_deg_layer _)) fun t => ?_
  let z := f.level t
  have h : size (z ⊓ x) + size (z ⊓ y) ≤ size (z ⊓ (x ⊓ y)) + size (z ⊓ (x ⊔ y)) := by
    rw [← size_inf_add_size_sup, inf_inf_inf_comm, inf_idem]
    exact add_le_add le_rfl (size_mono
      (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)))
  dsimp only [Pi.add_apply]
  split <;> linarith [size_inf_add_size_sup x y]

/-! ### Reading degrees from a pair law -/

theorem law_restrict_level (f g : Score L) (t : ℝ) :
    (f.restrict (g.level t)).law =
      ((f.pair g).restrict {z | t ≤ z.2}).map Prod.fst := by
  refine ext_real_Ici fun a => ?_
  rw [law_Ici, size_Iic, level_restrict, coe_restrictMap, measureReal_def,
    Measure.map_apply measurable_fst measurableSet_Ici,
    Measure.restrict_apply (measurableSet_Ici.preimage measurable_fst)]
  exact (f.pair_rect g a t).symm

theorem deg_level (f g : Score L) (t : ℝ) :
    f.deg (g.level t) = ∫ z in {z | t ≤ z.2}, z.1 ∂(f.pair g) := by
  rw [deg, trace, law_restrict_level, integral_map]
  all_goals fun_prop

theorem law_restrict_own (f : Score L) (t : ℝ) :
    (f.restrict (f.level t)).law = f.law.restrict (Ici t) := by
  refine ext_real_Ici fun a => ?_
  rw [law_Ici, size_Iic, level_restrict, coe_restrictMap, measureReal_def,
    Measure.restrict_apply measurableSet_Ici, Ici_inter_Ici, ← measureReal_def, law_Ici]
  rcases le_total a t with h | h
  · rw [inf_eq_right.mpr (f.antitone h), max_eq_right h]
  · rw [inf_eq_left.mpr (f.antitone h), max_eq_left h]

theorem deg_own (hf : f.L1) (t : ℝ) :
    f.deg (f.level t) - t * size (f.level t) = ∫ x, max (x-t) 0 ∂f.law := by
  have h (x : ℝ) : max (x-t) 0 = (Ici t).indicator (fun y => y - t) x := by
    by_cases hx : t ≤ x
    · simp [hx]
    · simp [hx, (not_le.mp hx).le]
  simp_rw [h, integral_indicator measurableSet_Ici]
  rw [integral_sub ((show Integrable (fun x => x) f.law from hf).restrict) (integrable_const _),
    setIntegral_const, smul_eq_mul, mul_comm _ t, law_Ici,
    deg, trace, law_restrict_own]

/-- The weak level is optimal at each strike. -/
theorem deg_shift_max (hf : f.L1) (t : ℝ) (x : L) :
    f.deg x - t * size x ≤ f.deg (f.level t) - t * size (f.level t) := by
  rw [deg_own hf, sub_eq_add_neg, ← neg_mul, ← deg_shift hf, deg, trace, restrict,
    map_shift, law_shift, integral_map (by fun_prop) (by fun_prop)]
  have hi : Integrable (fun y => y-t) f.law := (show Integrable id f.law from hf).sub
    (integrable_const _)
  have hj := hi.sup (integrable_const 0)
  apply le_trans (integral_mono (hi.mono_measure (f.law_restrict_le x))
    (hj.mono_measure (f.law_restrict_le x)) (fun _ => le_max_left _ _))
  exact integral_mono_measure (f.law_restrict_le x)
    (Filter.Eventually.of_forall fun _ => le_max_right _ _) hj

/-! ### Basics of pairing -/

theorem inner_comm (f g : Score L) : f.inner g = g.inner f := by
  rw [inner, inner, ← pair_swap, integral_map]
  · simp [mul_comm]
  all_goals fun_prop

theorem inner_self (f : Score L) :
    f.inner f = ∫ x, x ^ 2 ∂f.law := by
  rw [inner, pair_self, integral_map]
  · simp [sq]
  all_goals fun_prop

@[simp] theorem inner_const (f : Score L) (a) :
    f.inner (const a) = f.trace * a := by
  rw [inner, pair_const, integral_map, integral_mul_const]
  · rfl
  all_goals fun_prop

@[simp] theorem const_inner (f : Score L) (a) :
    (const a).inner f = a * f.trace := by
  rw [inner_comm, inner_const, mul_comm]

@[simp] theorem inner_zero (f : Score L) : f.inner 0 = 0 := by simp [zero_eq]
@[simp] theorem zero_inner (f : Score L) : (0 : Score L).inner f = 0 := by simp [zero_eq]

@[simp] theorem inner_op (f g : Score L) : f.op.inner g.op = f.inner g := by
  rw [inner, pair_op, integral_map]
  · simp [inner]
  all_goals fun_prop

theorem inner_self_nonneg (f : Score L) : 0 ≤ f.inner f := by
  rw [inner_self]; exact integral_nonneg (fun x => sq_nonneg x)

theorem scale_inner (f g : Score L) {a} (ha : 0 ≤ a) :
    (f.scale a).inner g = a * f.inner g := by
  rw [inner, inner, pair_scale _ _ ha, integral_map]
  · simp [mul_assoc, integral_const_mul]
  all_goals fun_prop

theorem inner_scale (f g : Score L) {a} (ha : 0 ≤ a) :
    f.inner (g.scale a) = a * f.inner g := by
  rw [inner_comm, scale_inner _ _ ha, inner_comm]

theorem L2.integrable_mul (hf : f.L2) (hg : g.L2) :
    Integrable (fun z => z.1 * z.2) (f.pair g) :=
  (hf.fst g).integrable_mul (hg.snd f)

theorem shift_inner (hf : f.L2) (hg : g.L2) (a) :
    (f.shift a).inner g = f.inner g + a * g.trace := by
  rw [inner, pair_shift, integral_map]
  · dsimp
    simp_rw [add_mul]
    rw [integral_add (hf.integrable_mul hg) ((hg.l1.snd f).const_mul _),
      integral_const_mul, ← trace_snd]
    rfl
  all_goals fun_prop

theorem inner_scale_sq (f : Score L) {a} (ha : 0 ≤ a) :
    (f.scale a).inner (f.scale a) = a ^ 2 * f.inner f := by
  rw [scale_inner _ _ ha, inner_scale _ _ ha, sq, mul_assoc]

/-! ### Pairing via layers -/

private theorem inner_layer_both (hf : f.L2) (hg : g.L2) :
    Integrable (fun a => f.deg (g.level a) - if a ≤ 0 then f.trace else 0) ∧
    f.inner g = ∫ a, f.deg (g.level a) - if a ≤ 0 then f.trace else 0 := by
  simp_rw [deg_level, f.trace_fst g]
  exact Layer.integral_mul measurable_snd measurable_fst (hf.l1.fst g)
    (hf.integrable_mul hg)

theorem L2.integrable_layer (hf : f.L2) (hg : g.L2) :
    Integrable (fun a => f.deg (g.level a) - if a ≤ 0 then f.trace else 0) :=
  (inner_layer_both hf hg).1

theorem inner_layer (hf : f.L2) (hg : g.L2) :
    f.inner g = ∫ a, f.deg (g.level a) - if a ≤ 0 then f.trace else 0 :=
  (inner_layer_both hf hg).2

/-- Superadditivity, also for unbounded square-integrable flags. -/
theorem add_inner (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    f.inner h + g.inner h ≤ (f + g).inner h := by
  rw [inner_layer hf hh, inner_layer hg hh, inner_layer (hf.add hg) hh,
    ← integral_add (hf.integrable_layer hh) (hg.integrable_layer hh)]
  refine integral_mono ((hf.integrable_layer hh).add (hg.integrable_layer hh))
    ((hf.add hg).integrable_layer hh) fun t => ?_
  dsimp
  rw [trace_add hf.l1 hg.l1]
  split <;> linarith [deg_add hf.l1 hg.l1 (h.level t)]

theorem inner_add (hf : f.L2) (hg : g.L2) (hh : h.L2) :
    f.inner g + f.inner h ≤ f.inner (g + h) := by
  simpa only [inner_comm _ f] using add_inner hg hh hf

private theorem inner_interval_both (hf : f.L2) {a b} (hab : a ≤ b)
    (ha : const a ≤ g) (hb : g ≤ const b) :
    IntervalIntegrable (fun t => f.deg (g.level t)) volume a b ∧
      f.inner g = a * f.trace + ∫ t in a..b, f.deg (g.level t) := by
  have hg := Bounded.l2 ⟨a, b, ha, hb⟩
  rw [inner_layer hf hg, add_comm]
  exact Layer.on_interval _ _ hab
    (fun _ ht => by rw [level_top_of_le ha ht, deg_top])
    (fun _ ht => by rw [level_bot_of_lt hb ht, deg_bot])
    (hf.integrable_layer hg)

theorem inner_interval (hf : f.L2) {a b} (hab : a ≤ b)
    (ha : const a ≤ g) (hb : g ≤ const b) :
    f.inner g = a * f.trace + ∫ t in a..b, f.deg (g.level t) :=
  (inner_interval_both hf hab ha hb).2

theorem L2.intervalIntegrable_deg (hf : f.L2) {a b} (hab : a ≤ b)
    (ha : Score.const a ≤ g) (hb : g ≤ Score.const b) :
    IntervalIntegrable (fun t => f.deg (g.level t)) volume a b :=
  (inner_interval_both hf hab ha hb).1

theorem inner_mono (hf : f.L2) (hg : g.L2) (hh : h.L2)
    (hfg : f ≤ g) (hh₀ : 0 ≤ h) :
    f.inner h ≤ g.inner h := by
  rw [inner_layer hf hh, inner_layer hg hh]
  refine integral_mono (hf.integrable_layer hh) (hg.integrable_layer hh) fun t => ?_
  dsimp
  split
  · rename_i ht; rw [level_top_of_le hh₀ ht]; simp
  · exact sub_le_sub (deg_mono hf.l1 hg.l1 hfg _) le_rfl

theorem mul_le_inner_sub (hf : f.L2) (hg : g.L2) (hh : h.L2) (hfg : f ≤ g)
    {a} (ha : const a ≤ h) :
    a * (g.trace - f.trace) ≤ g.inner h - f.inner h := by
  have hm := inner_mono hf hg (hh.shift (-a)) hfg (by
    simpa [zero_eq] using shift_mono ha (le_refl (-a)))
  rw [inner_comm, shift_inner hh hf, inner_comm g, shift_inner hh hg] at hm
  rw [inner_comm, inner_comm f]
  linarith

theorem inner_sub_le_mul (hf : f.L2) (hg : g.L2) (hh : h.L2) (hfg : f ≤ g)
    {b} (hb : h ≤ const b) :
    g.inner h - f.inner h ≤ b * (g.trace - f.trace) := by
  have hm := mul_le_inner_sub hg.op hf.op hh.op ((op_le_op ..).mpr hfg)
    (by simpa using (op_le_op ..).mpr hb)
  simp only [trace_op, inner_op] at hm
  linarith

theorem abs_inner_sub_le_d₁ (hf : f.L2) (hg : g.L2) {b}
    (ha : const (-b) ≤ h) (hb : h ≤ const b) :
    |f.inner h - g.inner h| ≤ b * f.d₁ g := by
  have hh := Bounded.l2 ⟨_, _, ha, hb⟩
  have hc {k : Score L} (hk : k.L2) (hk' : k ≤ f ⊔ g) :
      |(f ⊔ g).inner h - k.inner h| ≤ b * ((f ⊔ g).trace - k.trace) :=
    abs_le.mpr ⟨by rw [← neg_mul]; exact mul_le_inner_sub hk (hf.sup hg) hh hk' ha,
      inner_sub_le_mul hk (hf.sup hg) hh hk' hb⟩
  calc
    _ ≤ |(f ⊔ g).inner h - f.inner h| + |(f ⊔ g).inner h - g.inner h| :=
      by simpa [abs_sub_comm] using abs_sub_le (f.inner h) ((f ⊔ g).inner h) (g.inner h)
    _ ≤ _ := add_le_add (hc hf le_sup_left) (hc hg le_sup_right)
    _ = _ := by
      rw [← mul_add, d₁_trace hf.l1 hg.l1]
      congr 1
      linarith [trace_sup_add_inf hf.l1 hg.l1]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
