module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.ShapeCap
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex

/-!
# Midpoint-convex length profiles

This file proves common numerical consequences of the midpoint convexity
provided by the pencil relations.

A `Profile` is a function of width midpoint convex along step costs, bounded
above on each negative cone. It's automatically continuous and monotone.

A capacity-bounded profile is one between zero and a constant times capacity
(for a given face). The deficit and ratio are then also monotone. Here we
compare on the tangent space, allowing two widths that only compare there.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Shape

open Filter Topology

variable {k : Kinds} (s : Shape k)

def Midpoint (rw : Bool) (f : HMat ℕ → ℝ) : Prop :=
  ∀ ⦃A w⦄, s.Valid rw A → s.Step rw w →
    f (A + w.wt) + f (A + w.wt) ≤ f A + f (A + w.wt + w.wt)

structure Profile (rw : Bool) (f : HMat ℕ → ℝ) : Prop where
  mid : s.Midpoint rw f
  bounded ⦃A⦄ : s.Valid rw A → ∃ K, ∀ ⦃B⦄, s.Valid rw B → B ≤ A → f B ≤ K

structure CapProfile (rw : Bool) (f : HMat ℕ → ℝ) (m : ℝ) (F : Face) : Prop where
  mid : s.Midpoint rw f
  face : s.IsFace F
  mass : 0 ≤ m
  nonneg ⦃A⦄ : s.Valid rw A → 0 ≤ f A
  le ⦃A⦄ : s.Valid rw A → f A ≤ m * s.cap F A

variable {s} {rw : Bool} {f : HMat ℕ → ℝ} {m : ℝ} {F : Face}
  {A B D : HMat ℕ} {w : Wall ℤ}

theorem Step.rat_smul (h : s.Step rw w) {r : ℚ} (hr : 0 ≤ r) :
    s.Step rw (r • w) := by
  have ht : (r • w).t = (r : ℝ) * w.t := by simp [Rat.smul_def]
  refine ⟨h.ray, ?_, ?_⟩
  · rw [ht]
    cases rw
    · exact (RatReal.cast r).mul h.scalar
    · trivial
  · rw [ht]
    exact mul_nonneg (by positivity) h.nonneg

theorem Steps.rat_smul (h : s.Steps rw A) {r : ℚ} (hr : 0 ≤ r) :
    s.Steps rw (r • A) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | tail _ hw ih =>
    rw [smul_add, ← Wall.wt_smul]
    exact ih.tail (hw.rat_smul hr)

namespace Midpoint

theorem line (h : s.Midpoint rw f) (ha : s.Valid rw A) (hw : s.Step rw w) (x) :
    MidConvex x (fun t => f (A + t • w.wt)) := by
  intro y t _ ht
  simpa only [Wall.wt_smul, add_smul, add_assoc] using
    h (ha.add (hw.valid_wt.rat_smul y)) (hw.rat_smul ht.le)

theorem line_left (h : s.Midpoint rw f) (ha : s.Valid rw A) (hw : s.Step rw w)
    {t : ℚ} (ht : t ≤ 0) :
    f A + t * (f (A + w.wt) - f A) ≤ f (A + t • w.wt) := by
  have H := (h.line ha hw t).chord le_rfl ht zero_le_one
  simp only [Rat.cast_zero, Rat.cast_one, zero_smul, add_zero, one_smul] at H
  linear_combination H

theorem line_right (h : s.Midpoint rw f) (ha : s.Valid rw A) (hw : s.Step rw w)
    {t : ℚ} (ht : 1 ≤ t) :
    f A + t * (f (A + w.wt) - f A) ≤ f (A + t • w.wt) := by
  have H := (h.line ha hw 0).chord le_rfl zero_le_one ht
  simp only [Rat.cast_zero, Rat.cast_one, zero_smul, add_zero, one_smul] at H
  linear_combination H

theorem step_bound (h : s.Midpoint rw f) (ha : s.Valid rw A) (hw : s.Step rw w)
    (c d : ℝ) (hb : ∀ᶠ t : ℚ in atTop, f (A + t • w.wt) ≤ c + t * d) :
    f (A + w.wt) - f A ≤ d := by
  by_contra! gt
  have pos := sub_pos.mpr gt
  obtain ⟨t, ⟨bt, one⟩, large⟩ := ((hb.and (eventually_ge_atTop 1)).and
    (eventually_gt_atTop ((c - f A) / (f (A + w.wt) - f A - d))).ratCast_atTop).exists
  linarith only [bt, h.line_right ha hw one, (div_lt_iff₀ pos).mp large]

end Midpoint

namespace Profile

theorem step (h : s.Profile rw f) (ha : s.Valid rw A) (hw : s.Step rw w) :
    f A ≤ f (A + w.wt) := by
  obtain ⟨K, hk⟩ := h.bounded ha
  by_contra! lt
  obtain ⟨t, ht⟩ := exists_rat_lt (min 0 ((f A - K) / (f A - f (A + w.wt))))
  obtain ⟨tz, ht⟩ := lt_min_iff.mp ht
  have hn : t ≤ 0 := by exact_mod_cast tz.le
  have hb := hk (ha.add (hw.valid_wt.rat_smul t)) (add_le_of_nonpos_right <| by
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_nonpos_of_nonpos_of_nonneg tz.le hw.steps.nonneg)
  linarith only [hb, h.mid.line_left ha hw hn, (lt_div_iff₀ (sub_pos.mpr lt)).mp ht]

theorem steps (h : s.Profile rw f) (ha : s.Valid rw A) (hd : s.Steps rw D) :
    f A ≤ f (A + D) := by
  induction hd with
  | zero => rw [add_zero]
  | tail hd hw ih =>
    rw [← add_assoc]
    exact ih.trans (h.step (ha.add hd.valid) hw)

theorem mono_steps (h : s.Profile rw f) (ha : s.Valid rw A) (hd : s.Steps rw (B - A)) :
    f A ≤ f B := by simpa only [add_sub_cancel] using h.steps ha hd

/-! ### Local continuity -/

private theorem step_small (h : s.Profile rw f) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (hw : s.Step rw w) {a b : ℝ} (lo : a < f A) (hi : f B < b) {r : ℚ} (rp : 0 < r) :
    ∃ t : ℚ, 0 < t ∧ t ≤ r ∧ a < f (A - t • w.wt) ∧ f (B + t • w.wt) < b := by
  let p := f (A + w.wt) - f A + 1
  let q := f (B + w.wt) - f B + 1
  have pp : 0 < p := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (h.step ha hw)) one_pos
  have qp : 0 < q := add_pos_of_nonneg_of_pos (sub_nonneg.mpr (h.step hb hw)) one_pos
  obtain ⟨t, tp, ht⟩ := exists_rat_btwn
    (lt_min (lt_min zero_lt_one (show (0:ℝ) < r by positivity)) <|
      lt_min (div_pos (sub_pos.mpr lo) pp) (div_pos (sub_pos.mpr hi) qp))
  rw [lt_min_iff, lt_min_iff, lt_min_iff, lt_div_iff₀ pp, lt_div_iff₀ qp] at ht
  obtain ⟨⟨one, rt⟩, ta, tb⟩ := ht
  dsimp only [p, q] at ta tb
  have tp' : 0 < t := by exact_mod_cast tp
  refine ⟨t, tp', by exact_mod_cast rt.le, ?_, ?_⟩
  · have e := h.mid.line_left ha hw (neg_nonpos.mpr tp'.le)
    rw [Rat.cast_neg, neg_smul, ← sub_eq_add_neg] at e
    linarith only [tp, ta, e]
  · have e := (h.mid.line hb hw 0).chord le_rfl tp'.le (show t ≤ 1 by exact_mod_cast one.le)
    simp only [Rat.cast_zero, Rat.cast_one, zero_smul, add_zero, one_smul] at e
    linarith only [tp, tb, e]

theorem steps_small (h : s.Profile rw f) (ha : s.Valid rw A) (hd : s.Steps rw D)
    {a b : ℝ} (lo : a < f A) (hi : f A < b) :
    ∃ t : ℚ, 0 < t ∧ a < f (A - t • D) ∧ f (A + t • D) < b := by
  induction hd with
  | zero =>
    simp only [smul_zero, sub_zero, add_zero]
    exact ⟨1, one_pos, lo, hi⟩
  | @tail D w hd hw ih =>
    obtain ⟨r, rp, hlo, hhi⟩ := ih
    obtain ⟨t, tp, tr, lt, gt⟩ := h.step_small
      (ha.sub (hd.valid.rat_smul r)) (ha.add (hd.valid.rat_smul r)) hw hlo hhi rp
    have hs := hd.rat_smul (sub_nonneg.mpr tr)
    rw [sub_smul] at hs
    refine ⟨t, tp, lt.trans_le ?_, lt_of_le_of_lt ?_ gt⟩
    · apply h.mono_steps ((ha.sub (hd.valid.rat_smul r)).sub (hw.valid_wt.rat_smul t))
      rw [smul_add, ← sub_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
      exact hs
    · rw [smul_add, ← add_assoc]
      apply h.mono_steps ((ha.add (hd.valid.rat_smul t)).add (hw.valid_wt.rat_smul t))
      rwa [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]

end Profile

/-! ## Steps around a positive buffer -/

variable [HMat.RegionTheory]

theorem steps_add_buffer (hd : s.Valid rw D) (hn : 0 ≤ D) {t : ℚ} (tp : 0 < t) :
    s.Steps rw (D + t • s.I) := by
  apply (hd.add ((s.valid_self rw).rat_smul t)).steps_of_strict
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact (HMat.strict_smul_self s.I (show (0:ℝ) < t by positivity)).mono (le_add_of_nonneg_left hn)

/-- Both buffered differences are sums of steps in a neighborhood. -/
theorem Valid.eventually_between (ha : s.Valid rw A) {t : ℚ} (tp : 0 < t) :
    ∀ᶠ B in 𝓝[{B | s.Valid rw B}] A,
      s.Steps rw (B - (A - t • s.I)) ∧ s.Steps rw ((A + t • s.I) - B) := by
  have hu := (s.valid_self rw).rat_smul t
  have hp : 0 < s.cap ∅ (t • s.I) := hu.cap_empty_pos.mpr (by
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact HMat.strict_smul_self _ (by positivity))
  have cap := s.face_empty.continuous_cap
  have h₁ : Continuous (fun B => s.cap ∅ (B - (A - t • s.I))) :=
    cap.comp (continuous_id.sub continuous_const)
  have h₂ : Continuous (fun B => s.cap ∅ ((A + t • s.I) - B)) :=
    cap.comp (continuous_const.sub continuous_id)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h₁.continuousAt.eventually (lt_mem_nhds (by simpa using hp)),
                  h₂.continuousAt.eventually (lt_mem_nhds (by simpa using hp))]
    with B b₁ b₂ hb
  have v₁ := hb.sub (ha.sub hu)
  have v₂ := (ha.add hu).sub hb
  exact ⟨v₁.steps_of_strict (v₁.cap_empty_pos.mp b₁),
    v₂.steps_of_strict (v₂.cap_empty_pos.mp b₂)⟩

namespace Profile

theorem continuousOn (h : s.Profile rw f) : ContinuousOn f {A | s.Valid rw A} := by
  intro A ha
  apply tendsto_order.2
  constructor
  · intro a lo
    obtain ⟨t, tp, lt, _⟩ :=
      h.steps_small ha (s.steps_self.ofRat _) lo (lt_add_one _)
    filter_upwards [ha.eventually_between tp] with B hb
    exact lt.trans_le (h.mono_steps (ha.sub ((s.valid_self _).rat_smul t)) hb.1)
  · intro b hi
    obtain ⟨t, tp, _, gt⟩ :=
      h.steps_small ha (s.steps_self.ofRat _) (sub_one_lt _) hi
    filter_upwards [self_mem_nhdsWithin, ha.eventually_between tp] with B hb he
    exact lt_of_le_of_lt (h.mono_steps hb he.2) gt

end Profile

/-! ## Order on tangent space -/

omit [HMat.RegionTheory] in
theorem Valid.tendsto_add_I (ha : s.Valid rw A) :
    Tendsto (fun t : ℚ => A + t • s.I) (𝓝[>] 0)
      (𝓝[{B | s.Valid rw B}] A) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall (fun t => ha.add ((s.valid_self rw).rat_smul t))⟩
  simp_rw [← Rat.cast_smul_eq_qsmul ℝ]
  have hc : Continuous (fun t : ℚ => A + (t : ℝ) • s.I) := by fun_prop
  simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)

theorem IsFace.steps_of_tle (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (hle : F.cost.TLe A B) {t : ℚ} (ht : 0 < t) :
    ∃ n : ℕ, s.Steps rw ((B + t • s.I + n • F.cost) - A) := by
  have ev := hf.isCost.eventually_le_padding ha.rowLE hb.rowLE hle
    (show 0 < ((t/2 : ℚ) : ℝ) by positivity)
  obtain ⟨n, le⟩ := (tendsto_natCast_atTop_atTop.eventually ev).exists
  rw [Rat.cast_smul_eq_qsmul, Nat.cast_smul_eq_nsmul] at le
  refine ⟨n, ?_⟩
  have hv := hb.add ((s.valid_self rw).rat_smul (t/2))
  rw [← add_halves t, add_smul, ← add_assoc, add_right_comm _ (_ • s.I), add_sub_right_comm]
  exact steps_add_buffer ((hv.add ((hf.valid_cost.ofRat rw).nsmul n)).sub ha)
    (sub_nonneg.mpr le) (half_pos ht)

theorem IsFace.mono_tle_of_steps (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (hle : F.cost.TLe A B)
    (hc : ContinuousWithinAt f {X | s.Valid rw X} B)
    (step : ∀ {X}, s.Steps rw (X - A) → f A ≤ f X)
    (inv : ∀ {X}, s.Valid rw X → ∀ n : ℕ, f (X + n • F.cost) = f X) :
    f A ≤ f B := by
  apply ge_of_tendsto (hc.tendsto.comp hb.tendsto_add_I)
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨n, hn⟩ := hf.steps_of_tle ha hb hle ht
  exact (step hn).trans_eq (inv (hb.add ((s.valid_self rw).rat_smul t)) n)

theorem Profile.mono (h : s.Profile rw f) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (hle : A ≤ B) : f A ≤ f B :=
  (s.face_empty).mono_tle_of_steps ha hb (.of_le hle) (h.continuousOn _ hb)
    (h.mono_steps ha) (by simp)

/-- The profile is bounded on negative cones for the tangent order. -/
def TBounded (s : Shape k) (rw : Bool) (f : HMat ℕ → ℝ) (F : Face) : Prop :=
  ∀ ⦃A⦄, s.Valid rw A → ∃ K, ∀ ⦃B⦄, s.Valid rw B → F.cost.TLe B A → f B ≤ K

namespace TBounded

omit [HMat.RegionTheory] in
theorem profile (h : s.TBounded rw f F) (mid : s.Midpoint rw f) :
    s.Profile rw f where
  mid := mid
  bounded _ ha := by
    obtain ⟨K, hk⟩ := h ha
    exact ⟨K, fun _ hb le => hk hb (.of_le le)⟩

omit [HMat.RegionTheory] in
theorem eq_step (h : s.TBounded rw f F) (mid : s.Midpoint rw f)
    (ha : s.Valid rw A) (hw : s.Step rw w) (le : F.cost.TLe w.wt 0) :
    f (A + w.wt) = f A := by
  refine le_antisymm ?_ ((h.profile mid).step ha hw)
  obtain ⟨K, hk⟩ := h ha
  rw [← sub_nonpos]
  apply mid.step_bound ha hw K 0
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [mul_zero, add_zero]
  apply hk (ha.add (hw.valid_wt.rat_smul t))
  have tle := (HMat.TLe.refl F.cost A).add (le.smul (show 0 ≤ (t : ℝ) by positivity))
  simpa only [smul_zero, add_zero, Rat.cast_smul_eq_qsmul] using tle

omit [HMat.RegionTheory] in
theorem eq_steps (h : s.TBounded rw f F) (mid : s.Midpoint rw f)
    (ha : s.Valid rw A) (hd : s.Steps rw D) (le : F.cost.TLe D 0) :
    f (A + D) = f A := by
  induction hd with
  | zero => rw [add_zero]
  | tail hd hw ih =>
    rw [← add_assoc,
      h.eq_step mid (ha.add hd.valid) hw
        ((HMat.TLe.of_le (le_add_of_nonneg_left hd.nonneg)).trans le)]
    exact ih ((HMat.TLe.of_le (le_add_of_nonneg_right hw.steps.nonneg)).trans le)

theorem mono_tle (h : s.TBounded rw f F) (mid : s.Midpoint rw f)
    (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (le : F.cost.TLe A B) : f A ≤ f B := by
  have hp := h.profile mid
  apply hf.mono_tle_of_steps ha hb le (hp.continuousOn _ hb) (hp.mono_steps ha)
  intro X hx n
  apply h.eq_steps mid hx
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact (hf.steps.ofRat rw).rat_smul (by positivity)
  · simpa only [smul_zero, Nat.cast_smul_eq_nsmul] using
      (F.cost.teq_self_zero.smul (n : ℝ)).tle

theorem congr (h : s.TBounded rw f F) (mid : s.Midpoint rw f)
    (hf : s.IsFace F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (e : F.cost.TEq A B) : f A = f B :=
  (h.mono_tle mid hf ha hb e.tle).antisymm (h.mono_tle mid hf hb ha e.symm.tle)

end TBounded

theorem IsFace.cap_line_pos (h : s.IsFace F) (hw : s.Step rw w)
    (hp : 0 < s.cap F A) (t : ℝ) :
    s.cap F (A + t • w.wt) =
      max (s.cap F A + t * (s.cap F (A + w.wt) - s.cap F A)) 0 := by
  unfold Shape.cap
  rw [Wall.wt, smul_smul]
  by_cases hv : w.v.RowLE F.cost.mat
  · rw [h.isCost.capacity_ray_const A hv, h.isCost.capacity_ray_const A hv,
      sub_self, mul_zero, add_zero, max_eq_left hp.le]
  rw [h.isCost.capacity_ray_of_pos hp hw.ray.rowLE hv,
    h.isCost.capacity_ray_of_pos hp hw.ray.rowLE hv w.t]
  have hn := (h.isCost.add (HMat.isCost_sq s.nonneg hw.ray.rowLE)).capacity_nonneg A
  rw [max_eq_left (add_nonneg hp.le (mul_nonneg hw.nonneg hn)), add_sub_cancel_left, mul_assoc]

namespace CapProfile

theorem tBounded (h : s.CapProfile rw f m F) : s.TBounded rw f F := by
  intro A _
  exact ⟨m * s.cap F A, fun _ hb tle => (h.le hb).trans <|
    mul_le_mul_of_nonneg_left (h.face.cap_mono_tle tle) h.mass⟩

theorem profile (h : s.CapProfile rw f m F) : s.Profile rw f := h.tBounded.profile h.mid

theorem mono (h : s.CapProfile rw f m F)
    (ha : s.Valid rw A) (hb : s.Valid rw B) (le : F.cost.TLe A B) : f A ≤ f B :=
  h.tBounded.mono_tle h.mid h.face ha hb le

theorem congr (h : s.CapProfile rw f m F)
    (ha : s.Valid rw A) (hb : s.Valid rw B) (e : F.cost.TEq A B) : f A = f B :=
  h.tBounded.congr h.mid h.face ha hb e

omit [HMat.RegionTheory] in
theorem eq_zero (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hz : s.cap F A = 0) :
    f A = 0 := by
  apply le_antisymm _ (h.nonneg ha)
  simpa only [hz, mul_zero] using h.le ha

theorem deficit_step (h : s.CapProfile rw f m F)
    (ha : s.Valid rw A) (hw : s.Step rw w) :
    m * s.cap F A - f A ≤ m * s.cap F (A + w.wt) - f (A + w.wt) := by
  rcases (h.face.cap_nonneg A).eq_or_lt with hz | hp
  · rw [h.eq_zero ha hz.symm, ← hz, mul_zero, sub_self]
    exact sub_nonneg.mpr (h.le (ha.add_wt hw))
  suffices f (A + w.wt) - f A ≤ m * (s.cap F (A + w.wt) - s.cap F A) by
    linarith only [this]
  apply h.mid.step_bound ha hw (m * s.cap F A)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (h.le (ha.add (hw.valid_wt.rat_smul t))).trans ?_
  have hn := h.face.cap_mono (le_add_of_nonneg_right (a := A) hw.steps.nonneg)
  rw [← Rat.cast_smul_eq_qsmul ℝ, h.face.cap_line_pos hw hp,
      max_eq_left (add_nonneg hp.le (mul_nonneg (by positivity) (sub_nonneg.mpr hn)))]
  exact le_of_eq (by ring)

private theorem left (h : s.CapProfile rw f m F) (ha : s.Valid rw A)
    (hw : s.Step rw w) {t : ℝ} (ht : t < 0) :
    f A + t * (f (A + w.wt) - f A) ≤ m * s.cap F (A + t • w.wt) := by
  let U := {x : ℝ | 0 ≤ x} ∪
    {x | f A + x * (f (A + w.wt) - f A) ≤ m * s.cap F (A + x • w.wt)}
  have : t ∈ U := by
    apply Rat.denseRange_cast.induction_on t (p := fun x => x ∈ U)
    · exact isClosed_Ici.union (isClosed_le (by fun_prop) (continuous_const.mul
        (h.face.continuous_cap.comp (by fun_prop))))
    · intro r
      rcases le_total 0 r with hr | hr
      · left; rw [Set.mem_ofPred]; exact_mod_cast hr
      right
      rw [Set.mem_ofPred, Rat.cast_smul_eq_qsmul]
      exact (h.mid.line_left ha hw hr).trans (h.le (ha.add (hw.valid_wt.rat_smul r)))
  exact this.resolve_left ht.not_ge

theorem ratio_nonneg (h : s.CapProfile rw f m F) (ha : s.Valid rw A) :
    0 ≤ f A / s.cap F A :=
  div_nonneg (h.nonneg ha) (h.face.cap_nonneg A)

theorem ratio_step (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hw : s.Step rw w) :
    f A / s.cap F A ≤ f (A + w.wt) / s.cap F (A + w.wt) := by
  rcases (h.face.cap_nonneg A).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact h.ratio_nonneg (ha.add_wt hw)
  have le := h.face.cap_mono (le_add_of_nonneg_right (a := A) hw.steps.nonneg)
  rcases le.eq_or_lt with eq | gt
  · rw [← eq]
    exact div_le_div_of_nonneg_right (h.profile.step ha hw) hp.le
  rw [div_le_div_iff₀ hp (hp.trans gt)]
  let D := s.cap F (A + w.wt) - s.cap F A
  have pos : 0 < D := sub_pos.mpr gt
  have hl := h.left ha hw (div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) pos)
  rw [h.face.cap_line_pos hw hp, div_mul_cancel₀ _ pos.ne', add_neg_cancel, max_self,
    mul_zero, div_mul_eq_mul_div, add_div_eq_mul_add_div _ _ pos.ne',
    div_le_iff₀ pos, zero_mul] at hl
  dsimp only [D] at hl
  linarith only [hl]

private theorem mono_of_step (h : s.CapProfile rw f m F) (g : ℝ → ℝ → ℝ)
    (step : ∀ {A w}, s.Valid rw A → s.Step rw w →
      g (f A) (s.cap F A) ≤ g (f (A + w.wt)) (s.cap F (A + w.wt)))
    (ha : s.Valid rw A) (hb : s.Valid rw B) (le : F.cost.TLe A B)
    (hc : ContinuousWithinAt (fun X => g (f X) (s.cap F X)) {X | s.Valid rw X} B) :
    g (f A) (s.cap F A) ≤ g (f B) (s.cap F B) := by
  refine h.face.mono_tle_of_steps ha hb le hc ?_ ?_
  · intro X hx
    refine hx.reach (P := fun Y => g (f A) (s.cap F A) ≤ g (f Y) (s.cap F Y)) le_rfl ?_
    intro Y w hy hw _ ih
    exact ih.trans (step (by simpa using ha.add hy.valid) hw)
  · intro X hx n
    have e : F.cost.TEq (X + n • F.cost) X := by
      simpa only [Nat.cast_smul_eq_nsmul] using F.cost.teq_add_smul X (n : ℝ)
    rw [h.congr (hx.add ((h.face.valid_cost.ofRat rw).nsmul n)) hx e, h.face.cap_congr e]

theorem deficit_mono (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (le : F.cost.TLe A B) :
    m * s.cap F A - f A ≤ m * s.cap F B - f B :=
  h.mono_of_step (fun x c => m*c-x) h.deficit_step ha hb le
    ((continuous_const.mul h.face.continuous_cap).continuousWithinAt.sub
      (h.profile.continuousOn B hb))

theorem ratio_mono (h : s.CapProfile rw f m F) (ha : s.Valid rw A) (hb : s.Valid rw B)
    (le : F.cost.TLe A B) :
    f A / s.cap F A ≤ f B / s.cap F B := by
  rcases (h.face.cap_nonneg A).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact h.ratio_nonneg hb
  exact h.mono_of_step (· / ·) h.ratio_step ha hb le
    ((h.profile.continuousOn B hb).div h.face.continuous_cap.continuousWithinAt
      (hp.trans_le (h.face.cap_mono_tle le)).ne')

end CapProfile
end OAI.NumberTheory.BSD.RADCOM.C05.Shape
