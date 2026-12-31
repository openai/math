module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Combining widths

See qecho.

* Elementary price manipulations.
* Smooth min, for rounding out a width at a cap, and interpolating.
* How to verify fit to a grid.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc Wave Box.Bracket Strip Set

section
variable [Zoom] {x y : K} {p q : ℝ}

/-! ## Width comparison -/

lemma ratio_price (hy : y ≠ 0) :
    Price 0 (x / y) ↔ ∀ r, Price r y → Price r x := by
  obtain ⟨_, he⟩ := exists_exact hy
  rw [he.div_price_zero_iff]
  exact ⟨fun h _ hp => h.mono (he.price_iff.mp hp), fun h => h _ he.price⟩

lemma exact_iff : ExactPrice p x ↔ ∀ r, Price r x ↔ r ≤ p := by
  refine ⟨fun h _ => h.price_iff, fun h => ⟨(h _).mpr le_rfl, ?_⟩⟩
  rintro ⟨_, hq, hp⟩
  exact hq.not_ge ((h _).mp hp)

lemma ratio_exact (hy : y ≠ 0) :
    ExactPrice 0 (x / y) ↔ ∀ r, Price r x ↔ Price r y := by
  obtain ⟨_, he⟩ := exists_exact hy
  simp only [he.div_exact_zero_iff, he.price_iff, exact_iff]

lemma cost_max (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Price p (x+y) ↔ Price p x ∧ Price p y :=
  ⟨fun h => ⟨h.of_le hx (le_add_of_nonneg_right hy), h.of_le hy (le_add_of_nonneg_left hx)⟩,
    fun h => h.1.add h.2⟩

lemma p2 (h : Price p x) : Price p (2*x) :=
  pmul (.ofNat 2) h

lemma h2 (h : High p x) : High p (2*x) :=
  let ⟨_, hq, hp⟩ := h
  ⟨_, hq, p2 hp⟩

lemma high_lt (hy : 0 < y) (he : Low p y) (h : High p x) : x < y := by
  exact (le_abs_self x).trans_lt ((h.abs_lt he).trans_eq (abs_of_pos hy))

/-! ## Smooth minimum -/

def w (x : K) := K.smoothTransition (3 / 2 - x)

lemma lifts_w : Lifts w := ((LiftsOn.const _).sub .id).smoothTransition
lemma w_antitone : Antitone w :=
  fun _ _ h => K.smoothTransition.monotone (sub_le_sub_left h _)

lemma at_low (hx : 0 ≤ x) (h : x ≤ 1/2) : softOne x = x := by
  calc
    _ = ∫ᶻ _ in (0 : K)..x, (1 : K) := by
      apply integralZ_congr
      rw [boxZ_set_k, uIcc_of_le hx]
      exact fun _ hp => K.smoothTransition.one_of_one_le (by linarith [hp.2])
    _ = _ := by rw [integralZ_const_boxZ, Cart.content_k, smul_eq_mul, mul_one, sub_zero]

lemma softOne_zero : softOne 0 = 0 := at_low le_rfl (by norm_num)

variable [IntegrationTheory]

lemma lifts_one : Lifts softOne :=
  liftsOn_boxZ (.const 0) .id (LiftsOn.id.snd.post lifts_w)

lemma dif_one (x) : HasDifZ softOne x 1 (w x) :=
  hasDifZ_primitive lifts_w (subset_univ _) .univ

lemma slope (h : x ≤ y) :
    ∃ t ∈ Icc x y, softOne y - softOne x = w t * (y - x) := by
  rcases h.eq_or_lt with rfl|hlt
  · exact ⟨_, ⟨le_rfl, le_rfl⟩, by rw [sub_self, sub_self, mul_zero]⟩
  obtain ⟨_, hst, e⟩ := mean_valueZ hlt (lifts_one.mono (subset_univ _)) fun _ _ => dif_one _
  exact ⟨_, ⟨hst.1.le, hst.2.le⟩, e⟩

lemma at_high (hx : 3 / 2 ≤ x) : softOne x = 1 := by
  have d (z) : HasDifZ (fun t => softOne t - softOne (2-t)) z 1 1 := by
    have hr : HasDifZ (fun t => softOne (2-t)) z 1 ((-1 : K) • w (2-z)) := by
      apply ((dif_one (2-z)).dir_smul (-1)).congr_line
      exact Filter.Eventually.of_forall fun _ => by dsimp; congr 1; ring
    apply ((dif_one z).sub hr).congr_value
    rw [smul_eq_mul, w, w, show 3/2 - (2-z) = 1 - (3/2 - z) by ring, K.smoothTransition.one_sub]
    ring
  have lift : Lifts (fun t => softOne t - softOne (2-t)) :=
    lifts_one.sub (((LiftsOn.const _).sub .id).post lifts_one)
  obtain ⟨_, _, e⟩ := mean_valueZ (by norm_num : (1:K) < 3/2) (lift.mono (subset_univ _))
    (f' := fun _ => 1) fun _ _ => d _
  rw [show (2:K)-1=1 by norm_num, show (2:K)-3/2=1/2 by norm_num,
    at_low (by norm_num) le_rfl] at e
  obtain ⟨t, ht, e'⟩ := slope hx
  rw [w, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht.1), zero_mul] at e'
  linarith

lemma mono_one : Monotone softOne := by
  intro x y h
  obtain ⟨_, _, e⟩ := slope h
  rw [← sub_nonneg, e]
  exact mul_nonneg (K.smoothTransition.nonneg _) (sub_nonneg.mpr h)

lemma one_left (hx : 0 ≤ x) : softOne x ≤ x := by
  obtain ⟨_, _, e⟩ := slope hx
  rw [softOne_zero, sub_zero, sub_zero] at e
  exact e.le.trans (mul_le_of_le_one_left hx (K.smoothTransition.le_one _))

lemma one_right (x) : softOne x ≤ 1 := by
  rcases le_total x (3/2) with h|h
  · exact (mono_one h).trans (at_high le_rfl).le
  · exact (at_high h).le

lemma support (x y : K) : softOne y - softOne x ≤ w x * (y - x) := by
  rcases le_total x y with h|h
  · obtain ⟨_, ht, e⟩ := slope h
    exact e.le.trans (mul_le_mul_of_nonneg_right (w_antitone ht.1) (sub_nonneg.mpr h))
  · obtain ⟨_, ht, e⟩ := slope h
    have := mul_le_mul_of_nonneg_right (w_antitone ht.2) (sub_nonneg.mpr h)
    linarith

lemma plane {a b : K} (ha : 0 < a) (hb : 0 < b) :
    ∃ α β, 0 ≤ α ∧ 0 ≤ β ∧ α+β ≤ 1 ∧
      ∀ s t, 0 < t → softMin s t - softMin a b ≤ α * (s-a) + β * (t-b) := by
  let x := a / b
  have hx : 0 < x := div_pos ha hb
  have e : x * b = a := div_mul_cancel₀ _ hb.ne'
  have wp : 0 ≤ w x := K.smoothTransition.nonneg _
  refine ⟨w x, softOne x - w x * x, wp, ?_, ?_, ?_⟩
  · have h := support x 0
    rw [softOne_zero] at h
    linarith
  · rcases le_total 1 x with h|h
    · linarith [one_right x, mul_le_mul_of_nonneg_left h wp]
    · have wl : w x ≤ 1 := K.smoothTransition.le_one _
      linarith [one_left hx.le, mul_le_mul_of_nonneg_right wl (sub_nonneg.mpr h)]
  · intro s t ht
    change t * softOne (s/t) - b * softOne x ≤ _
    linear_combination t * (support x (s/t)) + w x * (div_mul_cancel₀ s ht.ne') - w x * e

variable {a b s t u : K}

lemma nonexp (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hu : 0 ≤ u) (hf : s-a ≤ u) (hg : t-b ≤ u) :
    softMin s t - softMin a b ≤ u := by
  obtain ⟨α, β, ha, hb, h, H⟩ := plane ha hb
  refine (H s t ht).trans ((add_le_add (mul_le_mul_of_nonneg_left hf ha)
    (mul_le_mul_of_nonneg_left hg hb)).trans ?_)
  rw [← add_mul]
  exact mul_le_of_le_one_left hu h

lemma lip (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hf : |s-a| ≤ u) (hg : |t-b| ≤ u) :
    |softMin s t - softMin a b| ≤ u := by
  have hu := (abs_nonneg _).trans hf
  rw [abs_sub_le_iff] at *
  exact ⟨nonexp ha hb ht hu hf.1 hg.1, nonexp hs ht hb hu hf.2 hg.2⟩

lemma left (ha : 0 < a) (hb : 0 < b) : softMin a b ≤ a :=
  (mul_le_mul_of_nonneg_left (one_left (div_pos ha hb).le) hb.le).trans
    (mul_div_cancel₀ _ hb.ne').le

lemma right (a) (hb : 0 < b) : softMin a b ≤ b :=
  mul_le_of_le_one_right hb.le (one_right _)

omit [IntegrationTheory] in
lemma plateauL (ha : 0 < a) (hb : 0 < b) (h : 2*a ≤ b) : softMin a b = a := by
  rw [softMin, at_low (div_pos ha hb).le ((div_le_iff₀ hb).mpr (by linarith)),
    mul_div_cancel₀ _ hb.ne']

lemma plateauR (hb : 0 < b) (h : 3*b/2 ≤ a) : softMin a b = b := by
  rw [softMin, at_high ((le_div_iff₀ hb).mpr (by linarith)), mul_one]

lemma lower (ha : 0 < a) (hb : 0 < b) : a ≤ 2 * softMin a b ∨ b ≤ 2 * softMin a b := by
  rcases le_total (2*a) b with h|h
  · left; rw [plateauL ha hb h]; linarith
  · right
    have hl := mono_one (show 1/2 ≤ a/b from (le_div_iff₀ hb).mpr (by linarith))
    rw [at_low (by norm_num) le_rfl] at hl
    rw [softMin]; linarith [mul_le_mul_of_nonneg_left hl hb.le]

lemma pos (ha : 0 < a) (hb : 0 < b) : 0 < softMin a b := by
  rcases lower ha hb with h|h <;> linarith

lemma cost (ha : 0 < a) (hb : 0 < b) :
    Price p (softMin a b) ↔ Price p a ∨ Price p b := by
  constructor
  · intro h; exact (lower ha hb).imp ((p2 h).of_le ha.le) ((p2 h).of_le hb.le)
  · rintro (h|h)
    · exact h.of_le (pos ha hb).le (left ha hb)
    · exact h.of_le (pos ha hb).le (right a hb)

lemma lifts {X R : Type} [Reps X R] {a b : X → K} {U : Set X}
    (ha : LiftsOn a U) (hb : LiftsOn b U) (h : ∀ x ∈ U, 0 < b x) :
    LiftsOn (fun x => softMin (a x) (b x)) U :=
  hb.mul ((ha.div hb fun x hx => (h x hx).ne').post lifts_one)

variable [ArcTheory] [ElemTheory]

lemma arc_one {x : K → K} (hx : Arc x) (hp : ∀ t ∈ delta, Price 0 (x t)) :
    Arc (fun t => softOne (x t)) := by
  refine arc_boxZ (.const 0) hx (f := fun _ => w)
    (fun _ _ => lifts_w.mono (subset_univ _)) fun z hz => ?_
  have bm (t : K) : Cart.boxMap 0 t z = t*z := by
    have e := Cart.coord_boxMap (0 : K) t z ()
    change Cart.boxMap 0 t z = 0 + (t-0) * z at e
    rwa [zero_add, sub_zero] at e
  simp only [bm, w]
  apply hol_smoothTransition (3/2 - x 0*z) ((Arc.const _).sub (hx.mul (.const _)))
  rw [unitZ_set_k] at hz
  intro t ht
  change High 0 ((_ - _) - (_ - _))
  rw [sub_sub_sub_cancel_left, ← sub_mul]
  exact ((hx.high_sub hp zero_mem_delta ht).mul_price
    (Price.one.of_le hz.1 hz.2)).mono (add_zero _).symm.le

lemma arc {a b : K → K} (ha : Arc a) (hb : Arc b)
    (pa : ∀ t ∈ delta, ExactPrice p (a t)) (pb : ∀ t ∈ delta, ExactPrice q (b t))
    (ha' : ∀ t ∈ delta, 0 < a t) (hb' : ∀ t ∈ delta, 0 < b t) :
    Arc (fun t => softMin (a t) (b t)) := by
  rcases le_or_gt q p with h|h
  · exact hb.mul (arc_one
      (ha.div hb (fun t ht => (pb t ht).price) (pb 0 zero_mem_delta).low)
      fun t ht => (pb t ht).div_price_zero_iff.mpr ((pa t ht).price.mono h))
  · refine hb.congr fun t ht => (plateauR (hb' t ht) ?_).symm
    have hl := high_lt (ha' t ht) (pa t ht).low (h2 ((pb t ht).price.high h))
    linarith [hb' t ht]

end

lemma profile [Zoom] {x e r : K} (he : 0 < e) :
    ExactPrice 0 (x / (e + |r|)) ↔ ∀ p, Price p x ↔ Price p e ∧ Price p r := by
  rw [ratio_exact (by positivity)]
  simp only [cost_max he.le (abs_nonneg r), price_abs_iff]

/-! ## Fit, and changes of strips or grid -/

variable [Request] [Design] [Block] [Loom] {k p : ℝ} {a b s : Strip} {g : Grid}
local notation "d" => (3 * Jj)

omit [Loom] [Block] in
lemma Jbig : 20 ≤ Jj := by
  have h := c_start (q := 80) (by decide)
  have get (n : ℕ) (hn : 5 ≤ n) (hl : 2^n < Slot.step Request.k) : 20 ≤ c 80 :=
    le_trans (le_trans (by decide : 20 ≤ 2^5) (Nat.pow_le_pow_right (by decide) hn))
      (hl.le.trans h)
  have h' := get 4096 (by decide) (Slot.base_step _)
  unfold Jj; exact_mod_cast h'

lemma active_pos (hg : g.Reg k) {i} (hi : g.u i ≠ 0) : 0 < g.u i :=
  (hg.nonneg _).lt_of_ne' hi

/-- It suffices to check the lower profile. In the primary case,
only check it for large enough sines. -/
structure Fits (s : Strip) (g : Grid) : Prop where
  center {i} : g.u i ≠ 0 → ∀ {p}, Price p (g.u i) → Price p (s.L (g.q i))
  ordinary {i} : g.u i ≠ 0 → i ≠ 0 →
    ∀ {t}, High d (K.sin (t - g.q i)) →
    ∀ {p}, Price p (s.L t) → Price p (g.u i) ∧ Price p (K.sin (t - g.q i))
  primary : g.u 0 ≠ 0 →
    ∀ {t}, High d (K.sin (t - g.q 0)) → ¬ Price 5 (K.sin (t - g.q 0) / g.u 0) →
    ∀ {p}, Price p (s.L t) → Price p (K.sin (t - g.q 0))

omit [Loom] in
lemma two_lip {f : K → K} {t u : K} (h : |f t - f u| ≤ 2 * |K.sin (t - u)|)
    (hr : Price p (K.sin (t - u))) : Price p (f t) ↔ Price p (f u) := by
  have hp := (p2 hr.abs).of_abs_le (h.trans (le_abs_self _))
  exact ⟨fun ht => by rw [← sub_sub_cancel (f t) (f u)]; exact ht.sub hp,
    fun hu => by rw [← sub_add_cancel (f t) (f u)]; exact hp.add hu⟩

lemma fits (hg : g.Reg k) (hs : s.OK k) (h : s.Fit g) : Fits s g where
  center hi _ := (ratio_price hi).mp (h.center hi) _
  ordinary hi h0 _ ht p := ((profile (active_pos hg hi)).mp (h.ordinary hi h0 _ ht) p).mp
  primary hi t ht hn p hp :=
    (((profile (hs.pos _)).mp (h.primary hi t ht (.inr hn)) p).mp hp).2

lemma Fits.out (h : Fits s g) (hg : g.Reg k)
    (hs : ∀ u, 0 < s.L u)
    (hl : ∀ t u, |s.L t - s.L u| ≤ 2 * |K.sin (t - u)|) : s.Fit g where
  center hi := (ratio_price hi).mpr fun _ => h.center hi
  ordinary hi h0 _ ht := (profile (active_pos hg hi)).mpr fun _ =>
    ⟨h.ordinary hi h0 ht, fun ⟨he, hr⟩ => (two_lip (hl _ _) hr).mpr (h.center hi he)⟩
  primary hi t ht he := (profile (hs _)).mpr fun p => by
    refine ⟨fun hp => ?_, fun ⟨hc, hr⟩ => (two_lip (hl _ _) hr).mpr hc⟩
    suffices hr : Price p (K.sin (t - g.q 0)) from ⟨(two_lip (hl _ _) hr).mp hp, hr⟩
    by_cases hn : Price 5 (K.sin (t - g.q 0) / g.u 0)
    · obtain ⟨r, hr⟩ := exists_exact hi
      have hu := hr.div_price_iff.mp hn
      rcases le_total p (5+r) with l|l
      · exact hu.mono l
      · exact ((he.resolve_right (not_not.mpr hn))
          (hr.div_price_iff.mpr ((two_lip (hl _ _) hu).mp (hp.mono l)))).elim
    · exact h.primary hi ht hn hp

lemma fit_between (hg : g.Reg k) (ha : a.OK k) (hb : b.OK k) (hs : s.OK k)
    (h : s.Between a b) (hfa : a.Fit g) (hfb : b.Fit g) : s.Fit g := by
  have fa := fits hg ha hfa
  have fb := fits hg hb hfb
  have lower {t p} (hp : Price p (s.L t)) : Price p (a.L t) ∨ Price p (b.L t) :=
    (h t).imp (fun e => (ratio_price (hs.pos t).ne').mp e.1 p hp)
      (fun e => (ratio_price (hs.pos t).ne').mp e.1 p hp)
  refine Fits.out { center := ?_, ordinary := ?_, primary := ?_ } hg hs.pos hs.lip
  · intro i hi p hp
    rcases h (g.q i) with e|e
    · exact (ratio_price (hb.pos _).ne').mp e.2 p (fb.center hi hp)
    · exact (ratio_price (ha.pos _).ne').mp e.2 p (fa.center hi hp)
  · intro i hi h0 t ht p hp
    exact (lower hp).elim (fa.ordinary hi h0 ht) (fb.ordinary hi h0 ht)
  · intro hi t ht hn p hp
    exact (lower hp).elim (fa.primary hi ht hn) (fb.primary hi ht hn)

lemma tiny {h : Grid} (hf : a.Fit g) (hk : d ≤ k) (ha : a.OK k)
    (hg : g.Reg k) (hh : h.Reg k) (hz : ∀ i, h.u i = 0 ↔ g.u i = 0)
    (hq : ∀ i, g.u i ≠ 0 → Price (2 * k) (h.q i - g.q i))
    (hu : ∀ i, g.u i ≠ 0 → ExactPrice 0 (h.u i / g.u i)) :
    a.Fit h := by
  have f := fits hg ha hf
  let old {i} (hi : h.u i ≠ 0) := (hz i).not.mp hi
  let t' (i) (t) := t - (h.q i - g.q i)
  have e i t : t' i t - g.q i = t - h.q i := by unfold t'; ring
  have u {i} (hi : h.u i ≠ 0) := (ratio_exact (old hi)).mp (hu i (old hi))
  have ne {i} (hi : h.u i ≠ 0) := (hq i (old hi)).mono (show k ≤ _ by linarith [Jpos])
  have l {i} (hi : h.u i ≠ 0) {t p} (hp : Price p (a.L t)) :
      Price p (a.L (t' i t)) :=
    (two_lip (ha.lip _ _) (Price.sin_of
      (by unfold t'; rw [sub_sub_cancel]; exact (ne hi).mono (hp.le (ha.low t))))).mp hp
  refine Fits.out { center := ?_, ordinary := ?_, primary := ?_ } hh ha.pos ha.lip
  · intro i hi p hp
    have hl := f.center (old hi) ((u hi p).mp hp)
    exact (two_lip (ha.lip _ _) ((ne hi).mono (hl.le (ha.low _))).sin_of).mpr hl
  · intro i hi h0 t ht p hp
    rw [← e] at ht ⊢
    rw [u hi]
    exact f.ordinary (old hi) h0 ht (l hi hp)
  · intro hi t ht hn p hp
    rw [← e] at ht hn ⊢
    refine f.primary (old hi) ht ?_ (l hi hp)
    obtain ⟨r, hr⟩ := exists_exact (old hi)
    have hr' := hr.div_exact_zero_iff.mp (hu _ (old hi))
    rw [hr.div_price_iff, ← hr'.div_price_iff]
    exact hn

end

open ZoomCalc Wave Box.Bracket Strip Set

/-! ## Interpolating between strips

Raise one width or the other up to an adjustable level (soft maximum),
then take a soft minimum. This avoids a fine-scale width being visible
in a broader width that needs broader regularity.
-/

section
variable [Zoom]

def raise (a b : K) := a + b - softMin a b

variable {a b : K}

lemma raised (ha : 0 < a) (hb : 0 < b) (h : 2*a ≤ b) :
    raise a b = b := by
  rw [raise, plateauL ha hb h, add_sub_cancel_left]

variable [IntegrationTheory]

lemma as_is (hb : 0 < b) (h : 3*b/2 ≤ a) :
    raise a b = a := by
  rw [raise, plateauR hb h, add_sub_cancel_right]

lemma le_raise (a) (hb : 0 < b) : a ≤ raise a b :=
  le_sub_iff_add_le.mpr (by gcongr; exact right a hb)

lemma le_raise' (ha : 0 < a) (hb : 0 < b) : b ≤ raise a b := by
  unfold raise; linarith [left ha hb]

lemma raise_pos (ha : 0 < a) (hb : 0 < b) : 0 < raise a b :=
  ha.trans_le (le_raise a hb)

lemma raise_cost (ha : 0 < a) (hb : 0 < b) {p q}
    (pa : ExactPrice p a) (pb : ExactPrice q b) :
    ExactPrice (min p q) (raise a b) := by
  refine exact_iff.mpr fun r => ?_
  rw [le_min_iff, ← pa.price_iff, ← pb.price_iff]
  exact ⟨fun h => ⟨h.of_le ha.le (le_raise a hb), h.of_le hb.le (le_raise' ha hb)⟩,
    fun h => (h.1.add h.2).sub ((cost ha hb).mpr (.inl h.1))⟩

lemma raise_lip {s t x y} (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hx : |s-a| ≤ x) (hy : |t-b| ≤ y) :
    |raise s t - raise a b| ≤ x+y := by
  have aux {s t a b} (hs : 0 < s) (ht : 0 < t) (hb : 0 < b)
      (lx : |s-a| ≤ x) (ly : |t-b| ≤ y) : raise s t - raise a b ≤ x+y := by
    obtain ⟨α, β, ha, hb', h, H⟩ := plane hs ht
    unfold raise
    calc
      _ ≤ (1-α)*(s-a) + (1-β)*(t-b) := by linarith [H a b hb]
      _ ≤ _ := add_le_add
        ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans lx) (by linarith)).trans
          (mul_le_of_le_one_left ((abs_nonneg _).trans lx) (by linarith)))
        ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans ly) (by linarith)).trans
          (mul_le_of_le_one_left ((abs_nonneg _).trans ly) (by linarith)))
  exact abs_sub_le_iff.mpr ⟨aux hs ht hb hx hy,
    aux ha hb ht (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])⟩

lemma lifts_raise {X R : Type} [Reps X R] {a b : X → K} {U : Set X}
    (ha : LiftsOn a U) (hb : LiftsOn b U) (h : ∀ x ∈ U, 0 < b x) :
    LiftsOn (fun x => raise (a x) (b x)) U :=
  (ha.add hb).sub (lifts ha hb h)

end

section
variable [Zoom]

/-- Positive, exact price fixed along the arc. -/
structure Steady (a : K → K) : Prop where
  arc : Arc a
  pos : ∀ t ∈ delta, 0 < a t
  fixed : ∃ p, ∀ t ∈ delta, ExactPrice p (a t)

lemma Steady.const {x : K} (hx : 0 < x) : Steady (fun _ => x) :=
  let ⟨_, hp⟩ := exists_exact hx.ne'
  ⟨.const _, fun _ _ => hx, _, fun _ _ => hp⟩

lemma Steady.cap [ArcTheory] [IntegrationTheory] [ElemTheory] {a b}
    (ha : Steady a) (hb : Steady b) : Arc (fun t => softMin (a t) (b t)) :=
  let ⟨_, pa⟩ := ha.fixed
  let ⟨_, pb⟩ := hb.fixed
  Soft.arc ha.arc hb.arc pa pb ha.pos hb.pos

end

variable [Request] [Design] [Block] {a b : Strip} {k p : ℝ}
local notation "d" => (3 * Jj)

lemma high_width (ha : a.OK k) {x y} (h : High p (x-y)) : High p (a.L x - a.L y) :=
  let ⟨_, hq, hp⟩ := h
  ⟨_, hq, (p2 hp.sin_of.abs).of_abs_le ((ha.lip x y).trans (le_abs_self _))⟩

lemma steady_raise [ArcTheory] [IntegrationTheory] [ElemTheory]
    (ha : a.OK k) {r x} (hr : Steady r)
    (hx : Arc x) (hm : ∀ t ∈ delta, High p (x t - x 0))
    (hp : Low p (raise (a.L (x 0)) (r 0))) :
    Steady (fun t => raise (a.L (x t)) (r t)) := by
  obtain ⟨u, pu⟩ := ha.width.exactAt (x 0)
  obtain ⟨v, pv⟩ := hr.fixed
  have pos := fun t ht => raise_pos (ha.pos (x t)) (hr.pos t ht)
  rcases le_or_gt u p with h|h
  · have pu' := fun t ht => pu.also (high_width ha ((hm t ht).mono h))
    have ha' : Steady (fun t => a.L (x t)) :=
      ⟨Rephase.hol_width ha (x 0) hx (fun _ ht =>
        pu.div_high_zero_iff.mpr ((hm _ ht).mono h)), fun _ _ => ha.pos _, _, pu'⟩
    exact ⟨(ha'.arc.add hr.arc).sub (ha'.cap hr), pos, _,
      fun _ ht => raise_cost (ha.pos _) (hr.pos _ ht) (pu' _ ht) (pv _ ht)⟩
  · have c := raise_cost (ha.pos _) (hr.pos _ zero_mem_delta) pu (pv _ zero_mem_delta)
    have hv := (min_le_iff.mp (c.price.le hp)).resolve_left h.not_ge
    have e (t) (ht : t ∈ delta) : raise (a.L (x t)) (r t) = r t := by
      have hu := (high_width ha (hm t ht)).add (pu.price.high h)
      rw [sub_add_cancel] at hu
      exact raised (ha.pos _) (hr.pos t ht)
        (high_lt (hr.pos t ht) ((pv t ht).low.mono hv) (h2 hu)).le
    exact ⟨hr.arc.congr (fun t ht => (e t ht).symm), pos, v,
      fun t ht => by rw [e t ht]; exact pv t ht⟩

/-- Temporary level during interpolation, low for the first half
of the path, rises to above the cap by the end. -/
def levelUp (k : ℝ) (t : K) :=
  mon (2*k) + (2*cap) * K.smoothTransition (2*t - 1)

/-- Width with its adjustable lower cap. -/
def side (a : Strip) (k : ℝ) (t x : K) :=
  raise (a.L x) (levelUp k t)

def gauge (a b : Strip) (t x : K) :=
  a.r x + K.smoothTransition t * (b.r x - a.r x)

def path (a b : Strip) (k : ℝ) (t : K) : Strip :=
  ⟨fun x => softMin (side a k t x) (side b k (1-t) x), gauge a b t⟩

lemma cap_pos : 0 < cap := mon_pos _

lemma low_abs {x y : K} (hx : 0 < x) (hp : Low p x) (h : x ≤ y) : Low p y :=
  hp.of_abs_le (by rw [abs_of_pos hx]; exact h.trans (le_abs_self _))

lemma floor_level (k t) : mon (2*k) ≤ levelUp k t :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) cap_pos.le)
    (K.smoothTransition.nonneg _))

lemma level_pos (k t) : 0 < levelUp k t := (mon_pos (2*k)).trans_le (floor_level k t)

lemma top_level (k) : 2*cap ≤ levelUp k 1 := by
  rw [levelUp, K.smoothTransition.one_of_one_le (by norm_num), mul_one]
  exact le_add_of_nonneg_left (mon_pos _).le

lemma lifts_level (k) : Lifts (levelUp k) :=
  (LiftsOn.const _).add ((LiftsOn.const _).mul
    (((LiftsOn.const _).mul .id).sub (.const _)).smoothTransition)

lemma gauge_step (ha : Step a.r) (hb : Step b.r) (t) : Step (gauge a b t) where
  lifts := ha.lifts.add ((LiftsOn.const _).mul (hb.lifts.sub ha.lifts))
  arc x := (ha.arc x).add ((Arc.const _).mul ((hb.arc x).sub (ha.arc x)))
  loose x := by
    rw [gauge, add_sub_right_comm]
    exact (ha.loose x).add (pmul (.smoothTransition _) ((hb.loose x).sub_trans
      (ha.loose x).sub_symm))
  close x y := by
    obtain ⟨c, hc, e⟩ := ha.close x y
    obtain ⟨z, hz, e'⟩ := hb.close x y
    refine ⟨_, hc.add (pmul (.smoothTransition t) (hz.sub hc)), ?_⟩
    rw [gauge, gauge, add_sub_add_comm, ← mul_sub, sub_sub_sub_comm, e, e']
    ring

variable [IntegrationTheory] {t : K}
section
variable (ha : a.OK k)
include ha

lemma side_pos (t x) : 0 < side a k t x :=
  raise_pos (ha.pos _) (level_pos ..)

lemma side_top (x) : 2*cap ≤ side a k 1 x :=
  (top_level k).trans (le_raise' (ha.pos _) (level_pos ..))

lemma side_as_is (ht : t ≤ 1/2) (x) : side a k t x = a.L x := by
  have p : High k (mon (2*k)) :=
    (Price.mon _).high (by linarith [Jpos, ha.cap_le])
  refine as_is (level_pos ..) ?_
  rw [levelUp, K.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  linarith [ha.pos x, high_lt (ha.pos x) (ha.low x) (h2 p)]

lemma side_lip (t x y) : |side a k t x - side a k t y| ≤ 2 * |K.sin (x-y)| := by
  rw [← add_zero (2*_)]
  exact raise_lip (ha.pos _) (level_pos ..) (ha.pos _) (level_pos ..) (ha.lip x y)
    (by rw [sub_self, abs_zero])

variable (hb : b.OK k)
include hb

lemma joint : Joint (path a b k) univ where
  L := Soft.lifts
    (lifts_raise (LiftsOn.id.snd.post ha.liftL) (LiftsOn.id.fst.post (lifts_level k))
      (fun _ _ => level_pos ..))
    (lifts_raise (LiftsOn.id.snd.post hb.liftL)
      (((LiftsOn.const 1).sub LiftsOn.id.fst).post (lifts_level k)) (fun _ _ => level_pos ..))
    (fun _ _ => side_pos hb ..)
  r := (LiftsOn.id.snd.post ha.step.lifts).add (LiftsOn.id.fst.smoothTransition.mul
    ((LiftsOn.id.snd.post hb.step.lifts).sub (LiftsOn.id.snd.post ha.step.lifts)))

lemma path0 : path a b k 0 = a := by
  apply Strip.ext
  · funext x; simp only [path, sub_zero, side_as_is ha (by norm_num : (0:K) ≤ 1/2)]
    exact plateauL (ha.pos _) (side_pos hb ..) (by linarith [ha.bound x, side_top hb x])
  · funext x; simp only [path, gauge, K.smoothTransition.zero, zero_mul, add_zero]

lemma path1 : path a b k 1 = b := by
  apply Strip.ext
  · funext x; simp only [path, sub_self, side_as_is hb (by norm_num : (0:K) ≤ 1/2)]
    exact plateauR (hb.pos _) (by linarith [hb.bound x, side_top ha x, hb.pos x])
  · funext x; simp only [path, gauge, K.smoothTransition.one, one_mul, add_sub_cancel]

lemma path_pos (t x) : 0 < (path a b k t).L x :=
  pos (side_pos ha ..) (side_pos hb ..)

lemma path_upper (t x) :
    (path a b k t).L x ≤ a.L x ∨ (path a b k t).L x ≤ b.L x := by
  rcases le_total t (1/2) with ht|ht
  · exact .inl ((left (side_pos ha ..) (side_pos hb ..)).trans (side_as_is ha ht x).le)
  · exact .inr ((right _ (side_pos hb ..)).trans (side_as_is hb (by linarith) x).le)

lemma path_lower (t x) :
    a.L x ≤ 2 * (path a b k t).L x ∨ b.L x ≤ 2 * (path a b k t).L x :=
  (lower (side_pos ha t x) (side_pos hb (1-t) x)).imp
    (le_trans (le_raise _ (level_pos ..))) (le_trans (le_raise _ (level_pos ..)))

lemma between_path (t) : (path a b k t).Between a b := by
  intro x
  have h {l m r : K} (pl : 0 < l) (pm : 0 < m) (pr : 0 < r)
      (hl : l ≤ 2*m) (hr : m ≤ r) : Price 0 (l/m) ∧ Price 0 (m/r) :=
    ⟨(ratio_price pm.ne').mpr fun _ hp => (p2 hp).of_le pl.le hl,
     (ratio_price pr.ne').mpr fun _ hp => hp.of_le pm.le hr⟩
  have u := path_upper ha hb t x
  have l := path_lower ha hb t x
  rcases le_total (a.L x) (b.L x) with le|le
  · exact .inl (h (ha.pos x) (path_pos ha hb ..) (hb.pos x)
      (l.elim id (le_trans le)) (u.elim (fun g => g.trans le) id))
  · exact .inr (h (hb.pos x) (path_pos ha hb ..) (ha.pos x)
      (l.elim (le_trans le) id) (u.elim id (fun g => g.trans le)))

lemma floor_path (t x) : Low k ((path a b k t).L x) := by
  intro hh
  rcases path_lower ha hb t x with hl|hl
  · exact (high_lt (ha.pos x) (ha.low x) (h2 hh)).not_ge hl
  · exact (high_lt (hb.pos x) (hb.low x) (h2 hh)).not_ge hl

variable [ArcTheory] [ElemTheory]

lemma arc_path {t : K → K} (ha' : Steady (fun z => levelUp k (t z)))
    (hb' : Steady (fun z => levelUp k (1 - t z))) {x : K → K}
    (hx : Arc x) (hp : Low p ((path a b k (t 0)).L (x 0)))
    (hm : ∀ z ∈ delta, High p (x z - x 0)) :
    Arc (fun z => (path a b k (t z)).L (x z)) :=
  (steady_raise ha ha' hx hm
    (low_abs (path_pos ha hb ..) hp (left (side_pos ha ..) (side_pos hb ..)))).cap
  (steady_raise hb hb' hx hm
    (low_abs (path_pos ha hb ..) hp (right _ (side_pos hb ..))))

omit ha hb [IntegrationTheory] [ArcTheory] [ElemTheory] in
lemma slice {s : K → Strip} (h : Joint s univ) (t : K) : Lifts (s t).L :=
  h.L.comp ((LiftsOn.const t).pair LiftsOn.id) (fun _ _ => mem_univ _)
lemma path_ok (t) : (path a b k t).OK k where
  pos := path_pos ha hb t
  bound x := (path_upper ha hb t x).elim
    (fun h => h.trans (ha.bound x)) (fun h => h.trans (hb.bound x))
  lip x y := Soft.lip (side_pos ha t x) (side_pos hb (1-t) x) (side_pos ha t y)
    (side_pos hb (1-t) y) (side_lip ha ..) (side_lip hb ..)
  floor x := (floor_path ha hb t x).inv
  liftL := slice (joint ha hb) t
  step := gauge_step ha.step hb.step t
  regL x := by
    obtain ⟨p, hp⟩ := exists_exact (path_pos ha hb t x).ne'
    refine arc_path ha hb (t := fun _ => t) (.const (level_pos ..)) (.const (level_pos ..))
      ((Arc.const x).add ((Arc.const ((path a b k t).L x)).mul Arc.id)) (p := p) ?_ ?_
    · rw [mul_zero, add_zero]; exact hp.low
    · intro z hz
      rw [mul_zero, add_zero, add_sub_cancel_left]
      exact (hp.price.mul_high hz).mono (add_zero p).symm.le

omit ha hb [IntegrationTheory] in
lemma level_shift {s t : K} (h : Price p (s-t)) : Price p (levelUp k s - levelUp k t) := by
  rw [levelUp, levelUp, add_sub_add_left_eq_sub, ← mul_sub]
  refine pmul (p2 (Rephase.cap_ex.price.mono Rephase.dnn)) (transition_sub ?_)
  rw [sub_sub_sub_cancel_right, ← mul_sub]
  exact p2 h

omit ha hb [IntegrationTheory] in
lemma steady_level {t} (ht : Arc t) (h : ∀ z ∈ delta, Price (20*k) (t z - t 0)) (hk : 0 < k) :
    Steady (fun z => levelUp k (t z)) where
  arc := by
    refine (Arc.const _).add ((Arc.const _).mul
      (hol_smoothTransition (2*t 0-1) (((Arc.const _).mul ht).sub (.const _)) ?_))
    intro z hz
    change High 0 ((_ - _) - (_ - _))
    rw [sub_sub_sub_cancel_right, ← mul_sub]
    exact (p2 (h z hz)).high (by linarith)
  pos _ _ := level_pos ..
  fixed := by
    obtain ⟨p, hp⟩ := exists_exact (level_pos k (t 0)).ne'
    have hl := hp.price.le (low_abs (mon_pos _) (ExactPrice.mon _).low (floor_level k (t 0)))
    exact ⟨_, fun _ hz => hp.also ((level_shift (h _ hz)).high (by linarith))⟩

omit hb in
lemma side_shift {s t} (h : Price p (s-t)) (x) : Price p (side a k s x - side a k t x) := by
  have hl := raise_lip (ha.pos x) (level_pos k s) (ha.pos x) (level_pos k t) le_rfl le_rfl
  rw [sub_self, abs_zero, zero_add] at hl
  exact (level_shift h).of_abs_le hl

lemma path_shift {s t} (h : Price p (s-t)) (x) :
    Price p ((path a b k s).L x - (path a b k t).L x) := by
  have hp : Price p ((1-s)-(1-t)) := by rw [sub_sub_sub_cancel_left]; exact h.sub_symm
  refine ((side_shift ha h x).abs.add (side_shift hb hp x).abs).of_abs_le ?_
  exact (lip (side_pos ha ..) (side_pos hb ..) (side_pos ha ..) (side_pos hb ..)
    (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))).trans
      (le_abs_self _)

lemma path_slide {t} (ht : Arc t) (h : ∀ z ∈ delta, Price (20*k) (t z - t 0)) :
    Slide (fun z => path a b k (t z)) k (fun _ => id) := by
  have hk : 20 ≤ k := by linarith [ha.cap_le, Jbig]
  have kp : 0 < k := by linarith
  exact {
    step := .identity
    arcL x := arc_path ha hb (steady_level ht h kp)
      (steady_level ((Arc.const _).sub ht) (by
        intro z hz; rw [sub_sub_sub_cancel_left]; exact (h _ hz).sub_symm) kp)
      (.const x) (floor_path ha hb _ _) (by intro z _; rw [sub_self]; exact .zero)
    width x z hz := by
      rw [id_eq, div_sub_one (path_pos ha hb ..).ne']
      exact ((path_shift ha hb (h z hz) x).div (floor_path ha hb _ _)).mono (by linarith)
    arcR x := (Arc.const (a.r x)).add ((hol_smoothTransition (t 0) ht
      (fun _ hz => (h _ hz).high (by linarith))).mul (.const (b.r x - a.r x)))
    gauge x z hz := by
      change Price _ (Soft.gauge a b _ x - Soft.gauge a b _ x)
      rw [gauge, gauge, add_sub_add_left_eq_sub, ← sub_mul]
      exact ((transition_sub (h z hz)).mul
        ((hb.step.loose x).sub_trans (ha.step.loose x).sub_symm)).mono (by linarith)
  }

lemma homotopy [Loom] : Path (path a b k) a b k where
  left := path0 ha hb
  right := path1 ha hb
  joint := joint ha hb
  ok := path_ok ha hb
  between := between_path ha hb
  slide _ := path_slide ha hb ((Arc.const _).add ((Arc.const _).mul Arc.id)) (by
    intro z hz; rw [mul_zero, add_zero, add_sub_cancel_left]
    exact ((Price.mon _).mul (High.price hz)).mono (add_zero _).symm.le)
  fit hg hfa hfb t := fit_between hg ha hb (path_ok ha hb t) (between_path ha hb t) hfa hfb

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Soft
