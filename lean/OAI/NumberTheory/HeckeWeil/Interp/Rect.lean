module

public import OAI.NumberTheory.HeckeWeil.AR.WBT
public import OAI.NumberTheory.HeckeWeil.Interp.Input
public import OAI.NumberTheory.HeckeWeil.AR.AngleAPI

/-!
# Rectangle estimates; recognition at a prime

Specializations form rectangles. Gaps superadd in depth; on rank-regular
objects, at large depth they also capture generic gaps (`Regular.gap_lim`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Interp

open AR Filter
open scoped Topology

/-- A low-depth cost repeats many times in the cost at greater depth. -/
structure Repeats (f : ℝ → ℝ) : Prop where
  nonneg {s} : 0 ≤ s → 0 ≤ f s
  super {s t} : 0 ≤ s → 0 ≤ t → f s + f t ≤ f (s + t)

namespace Repeats

variable {f : ℝ → ℝ} (h : Repeats f) {s t : ℝ}
include h

theorem zero : f 0 = 0 := by
  have := h.super (s := 0) (t := 0) le_rfl le_rfl
  rw [add_zero] at this; linarith [h.nonneg (s := 0) le_rfl]

theorem mono (hs : 0 ≤ s) (hst : s ≤ t) : f s ≤ f t := by
  simpa using (le_add_of_nonneg_right (h.nonneg (sub_nonneg.mpr hst))).trans
    (h.super hs (sub_nonneg.mpr hst))

theorem copies (hs : 0 ≤ s) (n : ℕ) : n * f s ≤ f (n * s) := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    push_cast
    rw [add_mul, add_mul, one_mul, one_mul]
    exact (add_le_add_left ih _).trans (h.super (by positivity) hs)

theorem bound (hs : 0 ≤ s) (hst : s ≤ t) {c} (ht : f t ≤ t * c) : f s ≤ 2 * s * c := by
  rcases hs.eq_or_lt with rfl | sp
  · simp [h.zero]
  have ht0 := sp.trans_le hst
  have hc := nonneg_of_mul_nonneg_right ((h.nonneg ht0.le).trans ht) ht0
  let n := ⌊t / s⌋₊
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ t / s by simpa using (one_le_div sp).mpr hst)
  have hnt : n * s ≤ t := (le_div_iff₀ sp).mp (Nat.floor_le (by positivity))
  have ht' : t ≤ n * (2 * s) := by
    have : t / s ≤ n * 2 := (Nat.lt_floor_add_one _).le.trans (by change (n : ℝ) + 1 ≤ _; linarith)
    rw [← mul_assoc]
    exact (div_le_iff₀ sp).mp this
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hn)
  refine (h.copies hs n).trans ((h.mono (by positivity) hnt).trans (ht.trans ?_))
  rw [← mul_assoc (n : ℝ)]
  exact mul_le_mul_of_nonneg_right ht' hc

theorem vanish (hvan : Tendsto (fun t => f t / t) atTop (𝓝 0)) (hs : 0 ≤ s) : f s = 0 := by
  refine le_antisymm ?_ (h.nonneg hs)
  have hlim := (tendsto_const_nhds (x := 2 * s)).mul hvan
  rw [mul_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop s] with t ht
  exact h.bound hs ht.le (by rw [mul_div_cancel₀ _ (hs.trans_lt ht).ne'])

end Repeats

namespace Rect

variable {X : Type*} [ShiftLat X] {J J' : ℝ → X} {r r' s t : ℝ}

theorem nonneg (h : Rect J r) (ht : 0 ≤ t) : 0 ≤ J t := by simpa using (h.cap ht).1

theorem mono (h : Rect J r) (hs : 0 ≤ s) (hst : s ≤ t) : J s ≤ J t :=
  (h.lower hs hst).ge.trans inf_le_left

theorem zero (h : Rect J r) : J 0 = 0 := by
  have := h.cap (t := 0) le_rfl
  exact (le_antisymm this.2 this.1).trans anchor_zero

theorem gap_repeats (h : Rect J r) (h' : Rect J' r') :
    Repeats (fun t => gap (J t) (J' t)) where
  nonneg _ := gap_nonneg ..
  super {s t} hs ht := by
    have hst : s ≤ s + t := le_add_of_nonneg_right ht
    have := gap_sort (J (s + t)) (anchor s) (J' (s + t)) (anchor s)
    rwa [h.lower hs hst, h'.lower hs hst, h.upper hs hst, h'.upper hs hst,
         add_sub_cancel_left, gap_shift, gap_self, add_zero] at this

theorem d1_repeats (h : Rect J r) (h' : Rect J' r') :
    Repeats (fun t => d1 (J t) (J' t)) where
  nonneg _ := d1_nonneg ..
  super {s t} hs ht := by
    unfold d1
    linarith [(h.gap_repeats h').super hs ht, (h'.gap_repeats h).super hs ht]

end Rect

variable {K : Type} [Field K] [NumberField K] {A : Geo K}

theorem spec_rect [AngleAPI.{1, 0}] (v : PrimeOne K) (x : A.L) :
    Rect (A.spec v x) (len x) where
  cap ht := (A.isSpec v).cap x ht
  length ht := (A.isSpec v).len x ht
  lower := (A.isSpec v).inf_anchor x
  upper := (A.isSpec v).sup_anchor x

/-- Rank closure of finite-height objects. -/
def Regular (x : A.L) := x ∈ closure {y | A.ht y ≠ ⊤}

namespace Regular

theorem of_finite {x : A.L} (hx : A.ht x ≠ ⊤) : Regular x := subset_closure hx

theorem of_bound {x : A.L} {a : ℝ} (hx : A.ht x ≤ ↑a) : Regular x :=
  of_finite (hx.trans_lt (WithTop.coe_lt_top _)).ne

theorem approx {x : A.L} (hx : Regular x) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : A.L, ∃ c : ℝ, A.ht y ≤ ↑c ∧ dist x y < ε := by
  obtain ⟨y, hy, he⟩ := Metric.mem_closure_iff.mp hx ε hε
  change A.ht y ≠ ⊤ at hy
  exact ⟨y, _, (WithTop.coe_untop _ hy).ge, he⟩

variable [AngleAPI.{1, 0}] {x y : A.L}

theorem bot : Regular (⊥ : A.L) := of_bound (a := 0) (by simp [A.ht_bot])

theorem inf (hx : Regular x) (hy : Regular y) : Regular (x ⊓ y) :=
  map_mem_closure₂ continuous_inf hx hy fun _ ha _ hb =>
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨ha, hb⟩) (A.ht_inf_le ..)

theorem sup (hx : Regular x) (hy : Regular y) : Regular (x ⊔ y) :=
  map_mem_closure₂ continuous_sup hx hy fun _ ha _ hb =>
    ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨ha, hb⟩) (A.ht_sup_le ..)

theorem defect_zero (hx : Regular x) (hy : Regular y) (v : PrimeOne K) :
    Tendsto (fun t => defect (A.spec v) x y t / t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, pa, ha, xa⟩ := hx.approx (show 0 < ε / 8 by positivity)
  obtain ⟨b, pb, hb, yb⟩ := hy.approx (show 0 < ε / 8 by positivity)
  filter_upwards [eventually_gt_atTop ((pa + pb) / ponWt K v / (ε / 2)), eventually_gt_atTop (0 : ℝ)]
    with t ht' ht
  have S := A.isSpec v
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (S.defect_nonneg _ _ ht.le) ht.le),
    div_lt_iff₀ ht, S.defect_gap _ _ ht.le]
  rw [div_lt_iff₀ (by positivity)] at ht'
  rw [dist_eq_d1, d1] at xa yb
  linarith [mul_lt_mul_of_pos_left xa ht, mul_lt_mul_of_pos_left yb ht,
    mul_le_mul_of_nonneg_left (gap_triangle x a y) ht.le,
    mul_le_mul_of_nonneg_left (gap_triangle a b y) ht.le,
    gap_triangle (A.spec v a t) (A.spec v x t) (A.spec v b t),
    gap_triangle (A.spec v x t) (A.spec v y t) (A.spec v b t),
    S.gap_le a x ht.le, S.gap_le y b ht.le, mul_pos ht hε,
    A.gap_bound ha hb v (ponWt_pos _ _) ht.le]

theorem gap_lim (hx : Regular x) (hy : Regular y) (v : PrimeOne K) :
    Tendsto (fun t => gap (A.spec v x t) (A.spec v y t) / t) atTop (𝓝 (gap x y)) := by
  have hf := (hx.defect_zero hy v).const_sub (gap x y)
  rw [sub_zero] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [(A.isSpec v).defect_gap _ _ ht.le]
  field_simp
  ring

theorem le (hx : Regular x) (hy : Regular y) (v : PrimeOne K)
    (h : ∀ t, 0 ≤ t → A.spec v x t ≤ A.spec v y t) : x ≤ y := by
  apply le_of_gap
  apply le_of_tendsto (hx.gap_lim hy v)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [gap_of_le (h t ht), zero_div]

theorem eq (hx : Regular x) (hy : Regular y) (v : PrimeOne K)
    (h : ∀ t, 0 ≤ t → A.spec v x t = A.spec v y t) : x = y :=
  le_antisymm (hx.le hy v (fun t ht => (h t ht).le))
    (hy.le hx v (fun t ht => (h t ht).ge))

/-- Rectangles common to two specializations also land in
the specialization of the intersection. -/
theorem common (hx : Regular x) (hy : Regular y) (v : PrimeOne K)
    {J : ℝ → A.Y v} {r : ℝ} (h : Rect J r)
    (jx : ∀ t, 0 ≤ t → J t ≤ A.spec v x t)
    (jy : ∀ t, 0 ≤ t → J t ≤ A.spec v y t)
    {t} (ht : 0 ≤ t) : J t ≤ A.spec v (x ⊓ y) t := by
  have sp := spec_rect v (x ⊓ y)
  refine (h.cap ht).capped.tight.le_of_gap (sp.cap ht).capped.tight ((h.gap_repeats sp).vanish ?_ ht).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hx.defect_zero hy v) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using div_nonneg (gap_nonneg ..) ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(A.isSpec v).defect_inf _ _ ht]
    exact div_le_div_of_nonneg_right (gap_mono_left (le_inf (jx t ht) (jy t ht)) _) ht

end Regular

end OAI.NumberTheory.HeckeWeil.Interp
