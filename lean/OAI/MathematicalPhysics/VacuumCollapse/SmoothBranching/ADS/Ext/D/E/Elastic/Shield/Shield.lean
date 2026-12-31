module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount

/-!
# Shield: small cutoffs

For the Loom mask decomposition in the axial slots argument
(ADS `dann`, compare F.D8). This file has ingredients not specific
to the placement geometry:

* cutoff at a price radius (`stroke`), supported at that price
  and equal to one for higher price;
* periodically locating a position via a point on the unit circle
  scaled by the period (`orbit`);
* pulse of unit mean (`flash`);
* producing a partition (`slice`).

For partitioning amongst many possible centers we include a
factor-four comparison: under perturbation at higher price than
the cutoff radius, a cutoff stays within that factor, hence
so too does the normalizing denominator. This allows normalization
without poles in the arc test. We use it where at least one of the
centers has unit value; elsewhere the partition needn't sum to one.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Shield

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Round shield -/

private theorem flatGlue_cmp {a b : K} (h : High 0 (a-b)) :
    a.flatGlue ≤ 2 * b.flatGlue := by
  rcases le_or_gt a 0 with ha|ha
  · rw [K.flatGlue_zero ha]
    exact mul_nonneg (by norm_num) (K.flatGlue_nonneg _)
  by_cases l : High 0 a
  · rw [K.flatGlue_small l]
    exact mul_nonneg (by norm_num) (K.flatGlue_nonneg _)
  change Low 0 a at l
  have hb : 0 < b := by
    have := (le_abs_self _).trans_lt (h.abs_lt l)
    rw [abs_of_pos ha] at this
    linarith only [this]
  have m : Low 0 b := (by ring : a - (a-b) = b) ▸ l.sub h
  let d := a⁻¹ - b⁻¹
  have dh : High 0 d := by
    rw [show d = -(a-b)/(a*b) by dsimp [d]; field_simp; ring]
    simpa using h.neg.div (l.mul m)
  have half : Low 0 ((1:K)/2) := by
    simpa only [map_div₀, map_one, map_ofNat] using (ExactPrice.real (by norm_num : (1:ℝ)/2 ≠ 0)).low
  have E : 1 ≤ 2 * d.exp := by
    have := (neg_le_abs d).trans_lt (dh.abs_lt half)
    rw [abs_of_pos (by norm_num)] at this
    linarith only [this, K.add_one_le_exp dh.expOK]
  calc
    _ ≤ a.flatGlue * (2*d.exp) := le_mul_of_one_le_right (K.flatGlue_nonneg _) E
    _ = _ := by
      rw [K.flatGlue_pos_case ha, K.flatGlue_pos_case hb, mul_left_comm,
          ← K.exp_add (.of_nonpos (by simpa using ha.le)) dh.expOK,
          show -a⁻¹ + d = -b⁻¹ by dsimp [d]; ring]

private theorem sumGlue_pos (a : K) : 0 < a.flatGlue + (1-a).flatGlue :=
  lt_of_le_of_ne' (add_nonneg (K.flatGlue_nonneg _) (K.flatGlue_nonneg _))
    (Low.glue_denom a).ne_zero

private theorem transition_cmp {a b : K} (h : High 0 (a-b)) :
    a.smoothTransition ≤ 4 * b.smoothTransition := by
  rw [K.smoothTransition, K.smoothTransition, ← mul_div_assoc,
      div_le_div_iff₀ (sumGlue_pos a) (sumGlue_pos b)]
  have db := flatGlue_cmp (show High 0 (b-a) by simpa only [neg_sub] using h.neg)
  have dc := flatGlue_cmp (show High 0 ((1-b)-(1-a)) from
    (by ring : a-b = (1-b)-(1-a)) ▸ h)
  calc
    _ ≤ (2*b.flatGlue) * (2*a.flatGlue + 2*(1-a).flatGlue) :=
      mul_le_mul (flatGlue_cmp h) (add_le_add db dc) (sumGlue_pos b).le
        (mul_nonneg (by norm_num) (K.flatGlue_nonneg _))
    _ = _ := by ring

def bubble (z : KC) : K := K.smoothTransition (1 - z.normSq)

namespace bubble

variable {z w : KC}

theorem range (z : KC) : bubble z ∈ Set.Icc (0:K) 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem one (h : High 0 z) : bubble z = 1 :=
  K.smoothTransition.one_of_small (by rw [sub_sub_cancel]; simpa using h.normSq)

theorem support (h : bubble z ≠ 0) : Price 0 z := by
  have b : z.normSq ≤ 1 := le_of_not_gt fun g =>
    h (K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr g.le))
  exact price_norm_iff.mp (Price.one.of_le z.abs_nonneg
    (le_of_sq_le_sq (by simpa only [KC.sq_abs, one_pow]) (by norm_num)))

private theorem cmpAux (h : High 0 (z-w)) (hz : Price 0 z) :
    High 0 ((1 - z.normSq) - (1 - w.normSq)) := by
  have hw : Price 0 w := by simpa using hz.sub h.price
  rw [KC.normSq_apply, KC.normSq_apply]
  convert ((h.re.mul_price (hz.re.add hw.re)).add (h.im.mul_price (hz.im.add hw.im))).neg using 1
  · norm_num
  · rw [KC.sub_re, KC.sub_im]
    ring

theorem cmp (h : High 0 (z-w)) : bubble z ≤ 4 * bubble w := by
  by_cases b : bubble z = 0
  · rw [b]; exact mul_nonneg (by norm_num) (range w).1
  exact transition_cmp (cmpAux h (support b))

theorem lifts : Lifts bubble :=
  LiftsOn.smoothTransition ((LiftsOn.const _).sub LiftsOn.id.normSq)

theorem arc [ElemTheory] {z : K → KC} (hz : Arc z)
    (h : ∀ t ∈ delta, High 0 (z t - z 0)) :
    Arc (fun t => bubble (z t)) := by
  by_cases b : Price 0 (z 0)
  · apply ElemTheory.arc_smoothTransition
    · apply Arc.sub (Arc.const _)
      simp only [KC.normSq_apply]
      exact (hz.re.pow _).add (hz.im.pow _)
    · intro t ht
      exact (cmpAux (h t ht) (by simpa using (h t ht).price.add b)).price
  · apply (Arc.const (0:K)).congr
    intro t ht
    symm
    exact not_ne_iff.mp (fun g => b (by simpa using (support g).sub (h t ht).price))

end bubble

/-! ## Periodic shield

Embed a circle in the complex plane with radius proportional to the period.
-/

def orbit (period x : K) : KC := (period : KC) * KC.wave (x / period)

namespace orbit
variable {c x y : K} {p : ℝ}

theorem price (h : Price p (x-y)) : Price p (orbit c x - orbit c y) := by
  unfold orbit
  rw [← mul_sub]
  by_cases e : c = 0
  · simp [e]
  obtain ⟨q, pq⟩ := exists_exact e
  have hc : Price (p-q) (x/c-y/c) := by rw [← sub_div]; exact h.div pq.low
  exact (by ring : q + (p-q) = p) ▸ pq.price.ofK.mul hc.wave_sub

theorem high (h : High p (x-y)) : High p (orbit c x - orbit c y) := by
  obtain ⟨q, lt, h⟩ := h
  exact ⟨q, lt, price h⟩

theorem locate (hc : c ≠ 0) (h : Price p (orbit c x - orbit c y)) :
    ∃ t, IntK t ∧ Price p (x - (y+c*t)) := by
  obtain ⟨q, pq⟩ := exists_exact hc
  have hp := (h.div pq.ofK.low).div (ExactPrice.wave (y/c)).low
  have ne := pq.ofK.low.ne_zero
  unfold orbit at hp
  rw [← mul_sub, mul_div_cancel_left₀ _ ne, sub_zero,
    sub_div, div_self (KC.wave_ne_zero _), ← KC.wave_sub, ← sub_div] at hp
  obtain ⟨t, ht, le⟩ := IntK.exists_nearest ((x-y)/c)
  have lo := KC.wave_lower le
  have h' : Price (p-q) ((x-y)/c-t) := by
    rw [KC.wave_sub_int _ ht] at lo
    exact (price_norm_iff.mpr hp).of_abs_le (lo.trans (le_abs_self _))
  refine ⟨t, ht, ?_⟩
  convert h'.mul pq.price using 1
  · ring
  · rw [sub_mul, div_mul_cancel₀ _ hc]; ring

theorem lifts (c : K) : Lifts (orbit c) :=
  (LiftsOn.const _).mul (by
    apply LiftsOn.wave
    simp only [div_eq_mul_inv]
    exact LiftsOn.id.mul (LiftsOn.const _))

theorem period {t : K} (ht : IntK t) : orbit c (y+c*t) = orbit c y := by
  by_cases e : c = 0
  · simp [e]
  unfold orbit
  rw [add_div, mul_div_cancel_left₀ _ e, KC.wave_add, ht.wave_eq_one, mul_one]

theorem arc [ElemTheory] (hc : Low p c) {g : K → K} (a : Arc g)
    (h : ∀ t ∈ delta, Price p (g t - g 0)) :
    Arc (fun t => orbit c (g t)) := by
  apply Arc.mul (Arc.const _)
  apply ElemTheory.arc_wave
  · simp only [div_eq_mul_inv]; exact a.mul (Arc.const _)
  · intro t ht
    rw [← sub_div]; simpa using (h t ht).div hc

end orbit

def stroke (p : ℝ) (z : KC) : K := bubble (z / (mon p : KC))

namespace stroke

variable {z w : KC} {p : ℝ}

theorem lifts (p : ℝ) : Lifts (stroke p) := by
  have H : Lifts (fun z : KC => z / (mon p : KC)) := by
    simp only [div_eq_mul_inv]
    exact LiftsOn.id.mul (LiftsOn.const _)
  exact bubble.lifts.comp H (Set.mapsTo_univ ..)

theorem range (p : ℝ) (z : KC) : stroke p z ∈ Set.Icc (0:K) 1 :=
  bubble.range _

theorem one (h : High p z) : stroke p z = 1 :=
  bubble.one (by simpa using h.div (ExactPrice.mon p).ofK.low)

theorem support (h : stroke p z ≠ 0) : Price p z := by
  have m := (ExactPrice.mon p).ofK
  have h' : Price 0 (z / (mon p : KC)) := bubble.support h
  simpa only [div_mul_cancel₀ _ m.low.ne_zero, zero_add] using h'.mul m.price

theorem cmp (h : High p (z-w)) : stroke p z ≤ 4 * stroke p w :=
  bubble.cmp (by rw [← sub_div]; simpa using h.div (ExactPrice.mon p).ofK.low)

theorem arc [ElemTheory] {g : K → KC} (a : Arc g)
    (h : ∀ t ∈ delta, High p (g t - g 0)) :
    Arc (fun t => stroke p (g t)) := by
  apply bubble.arc
  · simp only [div_eq_mul_inv]; exact a.mul (Arc.const _)
  · intro t ht; rw [← sub_div]
    simpa using (h t ht).div (ExactPrice.mon p).ofK.low

end stroke

/-! ## A clock pulse of mean one -/

private def puff (p : ℝ) (x : K) := stroke p (orbit 1 x - orbit 1 0)

/-- Normalized pulse, as a function of clock phase. -/
@[no_expose] def flash (p : ℝ) (z : KC) : K :=
  stroke p (z - 1) * (integralZ unitZ (puff p))⁻¹

@[simp] private theorem orbit_one (x : K) : orbit 1 x = KC.wave x := by
  simp [orbit]

private theorem puff_lifts (p : ℝ) : Lifts (puff p) :=
  (stroke.lifts p).comp ((orbit.lifts _).sub (.const _)) (Set.mapsTo_univ ..)

private theorem puff_small {p : ℝ} {x : K} (h : High p x) : puff p x = 1 :=
  stroke.one (orbit.high (by rwa [sub_zero]))

private theorem puff_one (p : ℝ) : puff p 1 = 1 := by
  unfold puff
  simp only [orbit_one, IntK.one.wave_eq_one, KC.wave_zero, sub_self]
  exact stroke.one .zero

private theorem puff_low [IntegrationTheory] {p : ℝ} (hp : 0 < p) :
    Low p (integralZ unitZ (puff p)) := by
  rintro ⟨q, lt, hq⟩
  obtain ⟨r, hr, hr'⟩ := exists_between lt
  let a := mon r
  have a0 : 0 < a := mon_pos r
  have ea : ExactPrice r a := .mon _
  have a1 : a < 1 := by
    simpa only [abs_of_pos a0, abs_one] using
      (ea.price.high (hp.trans hr)).abs_lt ExactPrice.one.low
  have tiny := (hq.high hr').abs_lt ea.low
  rw [abs_of_pos a0] at tiny
  suffices a ≤ integralZ unitZ (puff p) from tiny.not_ge (this.trans (le_abs_self _))
  change a ≤ integralZ (boxZ 0 1) (puff p)
  rw [← boxZ_add_k (b := a) ((puff_lifts p).mono (Set.subset_univ _))]
  have const : integralZ (boxZ 0 a) (puff p) = a := by
    calc
      _ = ∫ᶻ _ in 0..a, (1:K) := integralZ_congr (by
        intro x hx
        rw [boxZ_set_k, Set.uIcc_of_le a0.le] at hx
        exact puff_small ((ea.price.of_le hx.1 hx.2).high hr))
      _ = a := by rw [integralZ_const_boxZ, Cart.content_k, sub_zero, smul_eq_mul, mul_one]
  rw [const]
  exact le_add_of_nonneg_right (boxZ_pos (x := 1) ((puff_lifts p).mono (Set.subset_univ _))
    (by rw [Cart.content_k]; exact sub_pos.mpr a1)
    (fun _ _ => (stroke.range ..).1)
    (by rw [boxZ_set_k]; exact Set.right_mem_uIcc)
    (by rw [puff_one]; exact zero_lt_one)).le

namespace flash

theorem lifts (p : ℝ) : Lifts (flash p) :=
  ((stroke.lifts p).comp (LiftsOn.id.sub (.const _)) (Set.mapsTo_univ ..)).mul (.const _)

theorem arc [ElemTheory] {p : ℝ} {z : K → KC}
    (a : Arc z) (h : ∀ t ∈ delta, High p (z t - z 0)) :
    Arc (fun t => flash p (z t)) :=
  (stroke.arc (a.sub (.const _)) (fun t ht => by simpa using h t ht)).mul (.const _)

theorem support {p : ℝ} {x : K} (h : flash p (KC.wave x) ≠ 0) :
    ∃ t, IntK t ∧ Price p (x - t) := by
  have h' : Price p (orbit 1 x - orbit 1 0) :=
    stroke.support (by
      simp only [orbit_one, KC.wave_zero]
      exact left_ne_zero_of_mul h)
  simpa using orbit.locate one_ne_zero h'

theorem price [IntegrationTheory] {p : ℝ} (hp : 0 < p) (z : KC) :
    Price (-p) (flash p z) := by
  obtain ⟨lo, hi⟩ := stroke.range p (z - 1)
  simpa [flash] using (Price.one.of_le lo hi).mul (puff_low hp).inv

theorem unit [IntegrationTheory] {p : ℝ} (hp : 0 < p) (t : K) :
    (∫ᶻ x, flash p (KC.wave (x+t)) ∂unitZ) = 1 := by
  let y := integralZ unitZ (puff p)
  have eq (x : K) : flash p (KC.wave x) = puff p x * y⁻¹ := by
    simp only [flash,puff,orbit_one,KC.wave_zero,y]
  have per : PeriodicZ (puff p) := by
    intro x n hn
    have : IntK n := hn ()
    simp only [puff, orbit_one, KC.wave_add, this.wave_eq_one, mul_one]
  simp only [eq]
  rw [integralZ_mul_const, unitZ_translate _ per (puff_lifts p)]
  exact mul_inv_cancel₀ (puff_low hp).ne_zero

end flash

/-! ## Dividing shields

Turn a family of (possibly masked) bubbles into a partition on the
covered area. The denominator has no poles during arc tests there by
the comparison lemma above (`stroke.cmp`).
-/

variable {A R : Type} [Reps A R] [Tabular A]

def slice (f : A → K) (i : A) : K :=
  f i / max (integralZ (tabZ A) f) (1/8)

namespace slice

variable [GenericTheory] {f : A → K}

theorem lifts {B T : Type} [Reps B T] {g : B → A → K} (h : Lifts (Function.uncurry g)) :
    Lifts (Function.uncurry (fun x => slice (g x))) := by
  have hd : Lifts (fun x => integralZ (tabZ A) (g x)) :=
    LiftsOn.integralZ_finite (h.mono (Set.subset_univ _))
  exact h.div ((hd.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).max (.const _)) (by
    intro x hx; exact (lt_max_of_lt_right (by norm_num)).ne')

theorem range (hl : Lifts f) (hn : ∀ i, 0 ≤ f i) (i) :
    slice f i ∈ Set.Icc (0:K) 1 :=
  let hp : (0:K) < max _ (1/8) := lt_max_of_lt_right (by norm_num)
  ⟨div_nonneg (hn _) hp.le, (div_le_one hp).mpr ((le_tabInt hl hn i).trans (le_max_left _ _))⟩

theorem unit (hl : Lifts f) (hn : ∀ i, 0 ≤ f i) (hit : ∃ i, f i = 1) :
    integralZ (tabZ A) (slice f) = 1 := by
  obtain ⟨i, h⟩ := hit
  have pos : 1/8 ≤ integralZ (tabZ A) f :=
    le_trans (by norm_num) (h ▸ le_tabInt hl hn i)
  have e : slice f = fun i => f i * (integralZ (tabZ A) f)⁻¹ :=
    funext (fun i => by rw [slice, max_eq_left pos, div_eq_mul_inv])
  rw [e, integralZ_mul_const]
  exact mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) pos).ne'

theorem arc [ArcTheory] [IntegrationTheory] {g : K → A → K}
    (hl : ∀ t ∈ delta, Lifts (g t))
    (hn : ∀ t ∈ delta, ∀ i, 0 ≤ g t i)
    (hit : ∃ t ∈ delta, ∃ i, g t i = 1)
    (cmp : ∀ t ∈ delta, ∀ u ∈ delta, ∀ i, g t i ≤ 4 * g u i)
    (ha : ∀ i, Arc (fun t => g t i)) (i) :
    Arc (fun t => slice (g t) i) := by
  let d t := integralZ (tabZ A) (g t)
  have pos (t) (ht : t ∈ delta) : 1/8 ≤ d t := by
    obtain ⟨u, hu, j, eq⟩ := hit
    have := cmp u hu t ht j
    apply le_trans _ (le_tabInt (hl t ht) (hn t ht) j)
    rw [eq] at this; linarith only [this]
  obtain ⟨p,hp⟩ := exists_exact (lt_of_lt_of_le (by norm_num) (pos _ zero_mem_delta)).ne'
  have fee (t) (ht : t ∈ delta) : Price p (d t) := by
    have : Price p (4*d 0) := by simpa using (Price.ofNat 4).mul hp.price
    apply this.of_le (le_trans (by norm_num) (pos _ ht))
    change _ ≤ 4 * integralZ _ _
    rw [← integralZ_const_mul]
    exact tabInt_mono (hl t ht) ((LiftsOn.const _).mul (hl _ zero_mem_delta))
      (cmp t ht _ zero_mem_delta)
  have ad : Arc d := arc_integralZ_finite (fun j _ => ha j)
    (fun t ht => (hl t ht).mono (Set.subset_univ _))
  exact ((ha i).div ad fee hp.low).congr (by
    intro t ht
    change _ = _ / max (d t) _
    rw [max_eq_left (pos _ ht)])

end slice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Shield
