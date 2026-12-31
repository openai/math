module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ribbon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldCharacter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTabCount
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex

/-!
# Real circular harmonics

Exact Fourier series on the twisted circuit, in the basis used
for reduced traces at junctions (ADS jbelt).

* `RoundKit` and `Fourier` are proved at the end of this file.
* We first change basis on pairs of frequencies. We deduce
  orthogonality, uniqueness and spectral bounds from the cube
  Fourier theory. Regularity gives bounded spectral support.
* Synthesis now reduces to integration on a truncation table.
  It yields width without loss and prices with the direct counting
  loss; when sharply counting at a given width, we can pass to
  tables of slightly larger cardinality and take a limit.
* For the high spectrum (`Tall`), we also give rules independent
  of the choice of basis, for instance differentiating a family
  or commuting with angular differentiation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

variable [Zoom]

variable {f g : K → KC} {m : K} {k : Zed} {w p : ℝ}

/-! ## The two by two change of basis -/

namespace Key

def tone (m : K) (k : Zed) (u : K) : KC := KC.phase ((m + k.val) * u)

def eps (k : Zed) : KC := if k < 0 then -1 else 1

def half : KC := (K.sqrt 2 : K) / (2 : KC)

def part (k : Zed) : KC :=
  if k = 0 then 1 / 2 else if k < 0 then KC.I * half else half

/-- Assemble the real harmonic from a pair of exponentials. -/
def mix (k : Zed) (x y : KC) : KC :=
  part k * (x + eps k * y)

lemma half_sq : half ^ 2 = 1 / 2 := by
  have h : (KC.ofK (K.sqrt 2)) ^ 2 = 2 := by
    rw [← KC.ofK_pow, K.sq_sqrt (by norm_num), KC.ofK_ofNat]
  rw [half, div_pow, h]
  norm_num

lemma mix_zero (x : KC) : mix 0 x x = x := by
  simp only [mix, part, eps, lt_self_iff_false, ↓reduceIte]
  ring

lemma mix_mul (k : Zed) (x y z : KC) :
    mix k x y * z = mix k (x * z) (y * z) := by
  unfold mix
  rw [mul_assoc, add_mul, mul_assoc]

lemma eps_neg (h : k ≠ 0) : eps (-k) = -eps k := by
  rcases h.lt_or_gt with h|h
  · simp [eps, h, not_lt_of_ge h.le]
  · simp [eps, h, not_lt_of_ge h.le]

lemma diagonal (h : k ≠ 0) :
    mix k (mix k 0 1) (mix k 1 0) = 1 := by
  simp only [mix, part, ite_eq_right h, mul_one, mul_zero, zero_add, add_zero, eps]
  split
  · linear_combination -2 * KC.I^2 * half_sq - KC.I_sq
  · linear_combination 2 * half_sq

lemma offdiag (h : k ≠ 0) :
    mix (-k) (mix k 1 0) (mix k 0 1) = 0 := by
  unfold mix
  rw [eps_neg h]
  unfold eps
  split <;> ring

lemma part_ne (h : k ≠ 0) : part k ≠ 0 := by
  intro e
  apply zero_ne_one (α := KC)
  simpa only [mix, e, zero_mul] using diagonal h

lemma inject (h : k ≠ 0) {x y x' y' : KC} (a : mix k x y = mix k x' y')
    (b : mix (-k) y x = mix (-k) y' x') : y = y' := by
  have ha := mul_left_cancel₀ (part_ne h) a
  have hb := mul_left_cancel₀ (part_ne (neg_ne_zero.mpr h)) b
  rw [eps_neg h] at hb
  unfold eps at ha hb
  split at ha
  · next h =>
    rw [ite_eq_left h] at hb
    linear_combination - ha / 2 + hb / 2
  · next h =>
    rw [ite_eq_right h] at hb
    linear_combination ha / 2 + hb / 2

private lemma cos (x : K) :
    KC.phase x + KC.phase (-x) = 2 * KC.ofK x.cos := by
  rw [two_mul]
  ext <;> simp

private lemma sin (x : K) :
    KC.I * (KC.phase x + -1 * KC.phase (-x)) = 2 * KC.ofK (-x).sin := by
  rw [two_mul]
  ext <;> simp

lemma harmonic_eq (k : Zed) (u : K) :
    KC.ofK (harmonic k u) = mix k (KC.phase (k.val*u)) (KC.phase (-(k.val*u))) := by
  by_cases h : k = 0
  · simp [h, harmonic, mix_zero]
  have h' : k.val ≠ 0 := fun e => h (Zed.ext e)
  unfold harmonic mix part eps
  simp only [ite_eq_right h, ite_eq_right h', show (k.val < 0) = (k < 0) from rfl]
  split
  · rw [mul_comm KC.I, mul_assoc, sin, neg_mul, KC.ofK_mul, half]
    ring
  · rw [one_mul, cos, KC.ofK_mul, half]
    ring

lemma solo_pair (m : K) (k : Zed) (u : K) :
    solo m k u = mix k (tone m k u) (tone m (-k) u) := by
  simp only [solo, KC.smul_def, harmonic_eq, mix_mul, ← KC.phase_add, tone,
    Zed.val_neg, add_mul, neg_mul]
  rw [add_comm (_ * _), add_comm (-_)]

end Key

open Key

/-! ## The section mean -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] (a b : K → A)

theorem mean_const (a : A) : mean (fun _ => a) = a :=
  unitZ_const _

theorem mean_add : mean (fun x => a x + b x) = mean a + mean b :=
  integralZ_add ..

theorem mean_sub : mean (fun x => a x - b x) = mean a - mean b :=
  integralZ_sub ..

theorem mean_neg : mean (fun x => -a x) = -mean a :=
  integralZ_neg ..

theorem mean_smul (c : K) : mean (fun x => c • a x) = c • mean a :=
  integralZ_smul ..

theorem mean_congr {a b : K → A} (h : ∀ x, a x = b x) : mean a = mean b :=
  congrArg mean (funext h)

theorem mean_cmul (c : KC) (f : K → KC) : mean (fun x => c * f x) = c * mean f :=
  integralZ_const_mul_c ..

theorem mean_conj (f : K → KC) : mean (fun x => conj (f x)) = conj (mean f) :=
  (conj_integralZ ..).symm

variable [GenericTheory] [IntegrationTheory]
variable {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable {D T : Type} [Reps D T] {U : Set D} {v : D → K → A}

theorem price_mean {a : K → A} (h : Lifts a) (hp : Price p a) : Price p (mean a) := by
  rw [← zero_add p]
  exact price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
    (((LiftsOn.const _).mul .id).post h) fun _ _ => hp _

theorem Rows.mean (h : Rows v U) : LiftsOn (fun d => mean (v d)) U :=
  LiftsOn.integralZ_finite
    (h.evalOn LiftsOn.id.fst ((LiftsOn.const _).mul LiftsOn.id.snd) fun _ hd => hd.1)

theorem mean_integral (μ : MeasureZ D) [μ.Finite] (h : Rows v μ.set) :
    mean (fun x => ∫ᶻ d, v d x ∂μ) = ∫ᶻ d, mean (v d) ∂μ :=
  integralZ_swap_finite
    (h.evalOn LiftsOn.id.snd ((LiftsOn.const _).mul LiftsOn.id.fst) fun _ hd => hd.2)

end

theorem coeff_eq_mean (m : K) (f : K → KC) (k : Zed) :
    coeff m f k = mean (fun u => solo (-m) k u * f u) := by
  simp only [coeff, solo, KC.smul_def, mul_assoc]

/-! ## Comparing to cube coefficients -/

namespace Key

def strip (m : K) (f : K → KC) (x : K) :=
  KC.phase (-m * (2*K.pi*x)) * f (2*K.pi*x)

def scan (m : K) (f : K → KC) (k : Zed) :=
  fourierCoeffZ (strip m f) k.val

theorem scan_eq (m : K) (f : K → KC) (k : Zed) :
    scan m f k = mean (fun u => tone (-m) (-k) u * f u) := by
  rw [scan, mean, fourierCoeffZ_apply]
  refine integralZ_congr fun x _ => ?_
  simp only [smul_eq_mul, waveZ, KC.wave, pairZ_k, tone, Zed.val_neg, strip]
  rw [← mul_assoc, ← KC.phase_add]
  ring_nf

lemma mean_mix (k : Zed) (f g : K → KC) :
    mean (fun x => mix k (f x) (g x)) = mix k (mean f) (mean g) := by
  unfold mix
  rw [mean_cmul, mean_add, mean_cmul]

theorem coeff_eq (m : K) (f : K → KC) (k : Zed) :
    coeff m f k = mix k (scan m f (-k)) (scan m f k) := by
  simp only [coeff_eq_mean, solo_pair, mix_mul, scan_eq, neg_neg]
  exact mean_mix ..

theorem scan_inj (h : coeff m f = coeff m g) (k : Zed) : scan m f k = scan m g k := by
  simp only [funext_iff, coeff_eq] at h
  by_cases hk : k = 0
  · subst k
    simpa only [neg_zero, mix_zero] using h 0
  · exact inject hk (h k) (by simpa only [neg_neg] using h (-k))

lemma strip_tone (m : K) (k : Zed) : strip m (tone m k) = waveZ k.val := by
  funext x
  rw [strip, tone, ← KC.phase_add, waveZ, KC.wave, pairZ_k]
  congr 1
  ring

variable [FourierTheory]

lemma scan_tone (m : K) (k j : Zed) :
    scan m (tone m k) j = if j = k then 1 else 0 := by
  rw [scan, strip_tone, fourierCoeffZ_waveZ (cartInt_k.mpr k.int) (cartInt_k.mpr j.int)]
  simp only [Zed.val_eq]

lemma scan_solo (m : K) (k j : Zed) :
    scan m (solo m k) j =
      mix k (if j = k then 1 else 0) (if j = -k then 1 else 0) := by
  rw [← scan_tone m, ← scan_tone m, scan_eq, scan_eq, scan_eq, ← mean_mix]
  refine mean_congr fun u => ?_
  rw [solo_pair, mul_comm, mix_mul]
  exact congrArg₂ (mix k) (mul_comm ..) (mul_comm ..)

end Key

/-- Orthonormality, with twists. -/
theorem coeff_solo [FourierTheory] (m : K) (k j : Zed) :
    coeff m (solo m k) j = if k = j then 1 else 0 := by
  simp only [coeff_eq, scan_solo, neg_neg, neg_eq_iff_eq_neg]
  by_cases h : j = k
  · subst j
    by_cases hk : k = 0
    · simp [hk, mix_zero]
    · have hn : k ≠ -k := fun e => hk (neg_eq_self.mp e.symm)
      simp [hn, diagonal hk]
  by_cases h' : j = -k
  · subst j
    have hk : k ≠ 0 := by rintro rfl; simp at h
    simp [h, Ne.symm h, offdiag hk]
  · simp [h, h', Ne.symm h, mix]

/-! ## Prices and lifting -/

theorem price_root_two : Price 0 (K.sqrt 2) := by
  simpa using Price.sqrt (Price.ofNat 2)

theorem price_harmonic (k : Zed) : Price 0 (harmonic k) := by
  intro u
  unfold harmonic
  split
  · exact .one
  rw [← zero_add (0 : ℝ)]
  split
  · exact price_root_two.mul (.sin _)
  · exact price_root_two.mul (.cos _)

theorem price_solo (m : K) (k : Zed) : Price 0 (solo m k) := by
  intro u
  rw [← zero_add (0 : ℝ)]
  exact ((price_harmonic k).apply u).smul (.phase _)

section
variable {D T : Type} [Reps D T] {U : Set D}
variable {c u : D → K} {i : D → Zed}

theorem liftsOn_harmonic (hi : LiftsOn i U) (hu : LiftsOn u U) :
    LiftsOn (fun d => harmonic (i d) (u d)) U := by
  have h := Zed.lifts_val_iff.mpr hi
  have side : LiftsOn (fun d => (i d).val < 0) U := Zed.lifts_lt hi (.const 0)
  have eq : LiftsOn (fun d => (i d).val = 0) U :=
    (hi.eq (.const 0)).congr fun _ _ => propext Zed.val_eq.symm
  exact eq.if_then_else (.const 1) (side.if_then_else
    ((LiftsOn.const _).mul (h.neg.mul hu).sin)
    ((LiftsOn.const _).mul (h.mul hu).cos))

theorem liftsOn_solo (hc : LiftsOn c U) (hi : LiftsOn i U) (hu : LiftsOn u U) :
    LiftsOn (fun d => solo (c d) (i d) (u d)) U :=
  (liftsOn_harmonic hi hu).smul (hc.mul hu).phase

theorem lifts_solo (m : K) (k : Zed) : Lifts (solo m k) :=
  liftsOn_solo (.const _) (.const _) .id

variable [GenericTheory] [IntegrationTheory]

theorem liftsOn_coeff {v : D → K → KC} (hc : LiftsOn c U) (hv : Rows v U) (hi : LiftsOn i U) :
    LiftsOn (fun d => coeff (c d) (v d) (i d)) U := by
  simp only [coeff_eq_mean]
  exact Rows.mean ((liftsOn_solo (Rows.ofLiftsOn hc.neg) (Rows.ofLiftsOn hi)
    LiftsOn.id.snd).mul hv)

theorem Rows.coeff {v : D → K → KC} (hv : Rows v U) (hc : LiftsOn c U) :
    Rows (fun d => coeff (c d) (v d)) U :=
  liftsOn_coeff (ofLiftsOn hc) (hv.pull LiftsOn.id.fst fun _ h => h.1) LiftsOn.id.snd

theorem lifts_coeff (m : K) (hf : Lifts f) : Lifts (coeff m f) :=
  liftsOn_coeff (.const m) (Rows.rconst hf) .id

theorem price_coeff (m : K) (hf : Lifts f) (hp : Price p f) : Price p (coeff m f) := by
  intro k
  rw [coeff_eq_mean]
  refine price_mean ((lifts_solo _ _).mul hf) fun u => ?_
  rw [← zero_add p]
  exact ((price_solo _ _).apply u).mul (hp u)

end

/-! ## Regularity and twists -/

open Filter

lemma Key.eventual_price (x : K) : ∀ᶠ r in atTop, Price (-r) x := by
  obtain ⟨q, h⟩ := exists_price x
  exact (eventually_ge_atTop (-q)).mono fun _ hr => h.mono (neg_le.mp hr)

section
variable [ElemTheory]

lemma uniform_phase (hm : Price (-w) m) :
    UniformZ w (fun u => KC.phase (m * u)) := by
  refine UniformZ.phase.comp ((UniformZ.const _).mul' .id) ?_
  intro x y hy
  rw [mem_disc, ← mul_sub]
  simpa using hm.mul_high (mem_disc.mp hy)

lemma Key.uniform_tone (hm : Price (-w) m) (hk : Price (-w) k.val) : UniformZ w (tone m k) :=
  uniform_phase (hm.add hk)

theorem uniform_solo (hm : Price (-w) m) (hk : Price (-w) k.val) : UniformZ w (solo m k) := by
  rw [funext (solo_pair m k)]
  exact (UniformZ.const _).mul' ((uniform_tone hm hk).add'
    ((UniformZ.const _).mul' (uniform_tone (k := -k) hm hk.neg)))

end

lemma Key.tone_shift (m : K) (k : Zed) (u i : K) (hi : IntK i) :
    tone m k (u + 2 * K.pi * i) = KC.wave (m * i) * tone m k u := by
  unfold tone
  rw [show (m + k.val) * (u + 2 * K.pi * i) =
    2 * K.pi * (m * i + k.val * i) + (m + k.val) * u by ring,
    KC.phase_add, ← KC.wave, KC.wave_add_int _ (k.int.mul hi)]

theorem round_solo [ElemTheory] (m : K) (k : Zed) : Round m (solo m k) where
  reg := by
    obtain ⟨_, hm, hk⟩ := ((eventual_price m).and (eventual_price k.val)).exists
    exact .of_uniform (uniform_solo hm hk)
  twist u i hi := by
    rw [solo_pair, solo_pair, tone_shift _ _ _ _ hi, tone_shift _ _ _ _ hi,
      mul_comm _ (mix ..), mix_mul]
    exact congrArg₂ _ (mul_comm ..) (mul_comm ..)

lemma price_tau : Price 0 (2 * K.pi) := by
  rw [← zero_add (0 : ℝ)]
  exact (Price.ofNat 2).mul .pi_const

namespace Key

lemma strip_lifts (m : K) (h : Lifts f) : Lifts (strip m f) := by
  have hx : Lifts (fun x => 2 * K.pi * x) := (LiftsOn.const _).mul .id
  exact ((LiftsOn.const _).mul hx).phase.mul (hx.post h)

lemma strip_periodic (h : Round m f) : PeriodicZ (strip m f) := by
  intro x i hi
  rw [strip, strip, mul_add _ x, h.twist _ _ (cartInt_k.mp hi), ← mul_assoc,
    KC.wave, ← KC.phase_add]
  ring_nf

lemma strip_uniform [ElemTheory] (hm : Price (-w) m) (hf : UniformZ w f) :
    UniformZ w (strip m f) := by
  refine ((uniform_phase hm.neg).mul' hf).comp ((UniformZ.const _).mul' .id) ?_
  intro x y hy
  rw [mem_disc, ← mul_sub]
  simpa using price_tau.mul_high (mem_disc.mp hy)

end Key

theorem Round.coeff_inj [FourierTheory] (hf : Round m f) (hg : Round m g)
    (h : coeff m f = coeff m g) : f = g := by
  have e : strip m f = strip m g :=
    fourierCoeffZ_inj (strip_lifts _ hf.reg.lifts) (strip_periodic hf)
      (strip_lifts _ hg.reg.lifts) (strip_periodic hg)
      fun k hk => scan_inj h ⟨k, cartInt_k.mp hk⟩
  have ht : 2 * K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_ne_zero
  funext u
  simpa only [strip, mul_div_cancel₀ _ ht, mul_right_inj' (KC.phase_ne_zero _)] using
    congrFun e (u / (2 * K.pi))

section
variable [GenericTheory] [IntegrationTheory] [FourierTheory] [ElemTheory]

theorem Round.bars (hf : Round m f) (hm : Price (-w) m) (hu : UniformZ w f) :
    Bars w (coeff m f) := by
  have hh := strip_uniform hm hu
  have hfq (k : Zed) (hn : scan m f k ≠ 0) : Price (-w) k.val :=
    (hol_iff_fourierCoeffZ hh.lifts (strip_periodic hf)).mp hh.hol _ (cartInt_k.mpr k.int) hn
  refine ⟨lifts_coeff m hf.reg.lifts, fun k hn => ?_⟩
  by_cases h : scan m f k = 0
  · have e : scan m f (-k) ≠ 0 := fun e => hn (by simp [coeff_eq, h, e, mix])
    simpa using (hfq _ e).neg
  · exact hfq _ h

theorem Round.exists_bars (hf : Round m f) : ∃ w, Bars w (coeff m f) := by
  obtain ⟨_, hm, hw⟩ := ((eventual_price m).and hf.reg.eventually).exists
  exact ⟨_, hf.bars hm hw⟩

end

/-! ## Truncation tables -/

theorem exists_cutoff (hw : 0 ≤ w) : ∃ z : Zed, 0 < z.val ∧ ExactPrice (-w) z.val := by
  obtain ⟨k, hk, h₁, h₂⟩ := IntK.exists_floor (mon (-w))
  have hm := mon_pos (-w)
  have hp := hm.trans h₂
  refine ⟨⟨k+1, hk.add .one⟩, hp, show ExactPrice (-w) (k+1) from ⟨?_, ?_⟩⟩
  · exact ((Price.mon (-w)).add (Price.one.mono (neg_nonpos.mpr hw))).of_abs_le
      ((abs_of_pos hp).le.trans ((add_le_add_left h₁ _).trans (le_abs_self _)))
  · exact (ExactPrice.mon (-w)).low.of_abs_le
      ((abs_of_pos hm).le.trans (h₂.le.trans (le_abs_self _)))

def Covers (w : ℝ) (z : Zed) : Prop := ∀ k : Zed, Price (-w) k.val → k ∈ z.set

theorem covers {w' : ℝ} {z : Zed} (h : w < w') (hp : 0 < z.val) (hl : Low (-w') z.val) :
    Covers w z := by
  intro k hk
  change (|k|).val ≤ z.val
  rw [Zed.val_abs]
  exact ((hk.high (neg_lt_neg h)).abs_lt hl).le.trans (abs_of_pos hp).le

theorem exists_cover (w : ℝ) : ∃ z : Zed, Covers w z := by
  obtain ⟨w', hw⟩ := exists_gt (max w 0)
  obtain ⟨z, hp, hl⟩ := exists_cutoff ((le_max_right ..).trans_lt hw).le
  exact ⟨z, covers ((le_max_left ..).trans_lt hw) hp hl.low⟩

theorem price_card_set {z : Zed} (hw : 0 ≤ w) (hz : Price (-w) z.val) :
    Price (-w) (tabCard z.set) := by
  rw [Zed.card_set]
  rcases max_choice (z.val+z.val+1) 0 with h|h <;> rw [h]
  · exact (hz.add hz).add (Price.one.mono (neg_nonpos.mpr hw))
  · exact .zero

theorem exists_cover_price {w' : ℝ} (hw : 0 ≤ w) (h : w < w') :
    ∃ z : Zed, Covers w z ∧ Price (-w') (tabCard z.set) := by
  have hw' := hw.trans h.le
  obtain ⟨z, hp, hl⟩ := exists_cutoff hw'
  exact ⟨_, covers h hp hl.low, price_card_set hw' hl.price⟩

theorem Bars.trunc {z : Zed} {v : Zed → KC} (h : Bars w v) (hz : Covers w z) :
    ∀ k ∉ z.set, v k = 0 :=
  fun _ hk => of_not_not fun hn => hk (hz _ (h.freq _ hn))

theorem Pad.trunc {z : Zed} {v : Ribbon} (h : Pad w v) (hz : Covers w z) :
    ∀ a ∉ Mark.box z, v a = 0 :=
  fun _ hk => of_not_not fun hn => hk (hz _ (h.freq _ hn))

section
variable [GenericTheory]

private theorem table_bound {A R : Type} [Reps A R] {s : Set A} [Tabular s] {u : A → KC}
    (h : Lifts u) (hs : ∀ a ∉ s, u a = 0) : ∃ p, Price p u := by
  obtain ⟨p, hp⟩ := compactZ_tabular.exists_price_image (show Lifts (fun a : s => u a) from
    LiftsOn.id.val.post h)
  refine ⟨p, fun a => ?_⟩
  by_cases ha : a ∈ s
  · exact hp ⟨a, ha⟩ trivial
  · rw [hs a ha]
    exact .zero

theorem Bars.exists_price {v : Zed → KC} (h : Bars w v) : ∃ p, Price p v :=
  let ⟨_, hz⟩ := exists_cover w
  table_bound h.lifts (h.trunc hz)

theorem Pad.exists_price {v : Ribbon} (h : Pad w v) : ∃ p, Price p v :=
  let ⟨_, hz⟩ := exists_cover w
  table_bound h.lifts (h.trunc hz)

theorem Padded.exists_price {v : Ribbon} (h : Padded v) : ∃ p, Price p v :=
  let ⟨_, h⟩ := h
  h.exists_price

end

/-! ## Integrating families -/

section
variable [GenericTheory] [IntegrationTheory]
variable {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Finite]

section
variable {B T : Type} [Reps B T]
variable {C S : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C S] [AddCommGroup S] [Module ℝ S] [RepsCart C S] {v : A → B → C}

omit [IntegrationTheory] in
theorem Rows.lifts_integral (h : Rows v μ.set) :
    Lifts (fun x => ∫ᶻ a, v a x ∂μ) :=
  LiftsOn.integralZ_finite
    (h.evalOn LiftsOn.id.snd LiftsOn.id.fst fun _ hx => hx.2)

omit [GenericTheory] in
theorem Rows.hol_integral [Arcs B] (h : Rows v μ.set) {s : Set B}
    (hh : ∀ a ∈ μ.set, Hol (v a) s) :
    Hol (fun x => ∫ᶻ a, v a x ∂μ) s :=
  hol_integralZ hh fun _ _ => (h.eval (.const _)).integrableZ

theorem Rows.uniform_integral [Arcs B] [Sub B] [Prices B] (h : Rows v μ.set)
    (hh : ∀ a ∈ μ.set, UniformZ w (v a)) :
    UniformZ w (fun x => ∫ᶻ a, v a x ∂μ) :=
  ⟨h.lifts_integral, fun x => h.hol_integral fun a ha => (hh a ha).hol x⟩

end

variable {v : A → K → KC}

theorem mean_mul_integral (hv : Rows v μ.set) (hf : Lifts f) :
    mean (fun x => f x * ∫ᶻ a, v a x ∂μ) = ∫ᶻ a, mean (fun x => f x * v a x) ∂μ := by
  simp only [← integralZ_const_mul_c]
  exact mean_integral μ ((Rows.rconst hf).mul hv)

theorem coeff_integral (m : K) (hv : Rows v μ.set) (k : Zed) :
    coeff m (fun x => ∫ᶻ a, v a x ∂μ) k = ∫ᶻ a, coeff m (v a) k ∂μ := by
  simp only [coeff_eq_mean]
  exact mean_mul_integral hv (lifts_solo ..)

theorem Rows.round_integral (hv : Rows v μ.set) (hr : ∀ a ∈ μ.set, Round m (v a))
    (hu : ∀ a ∈ μ.set, UniformZ w (v a)) :
    Round m (fun x => ∫ᶻ a, v a x ∂μ) where
  reg := .of_uniform (hv.uniform_integral hu)
  twist u i hi := by
    rw [← integralZ_const_mul_c]
    exact integralZ_congr fun a ha => (hr a ha).twist _ _ hi

end

/-! ## Linearity -/

namespace Round

theorem zero : Round m 0 where
  reg := .zero
  twist := by intros; simp

theorem add (hf : Round m f) (hg : Round m g) : Round m (f + g) where
  reg := hf.reg.add hg.reg
  twist u i hi := by simp only [Pi.add_apply, hf.twist u i hi, hg.twist u i hi, mul_add]

theorem neg (hf : Round m f) : Round m (-f) where
  reg := hf.reg.neg
  twist u i hi := by simp only [Pi.neg_apply, hf.twist u i hi, mul_neg]

theorem sub (hf : Round m f) (hg : Round m g) : Round m (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem smul (hf : Round m f) (c : KC) : Round m (c • f) where
  reg := hf.reg.const_smul c
  twist u i hi := by
    simp only [Pi.smul_apply, smul_eq_mul, hf.twist u i hi]
    exact mul_left_comm ..

end Round

theorem mean_weight_comm (f g : K → KC) (c : KC) :
    mean (fun x => g x * (c * f x)) = c * mean (fun x => g x * f x) :=
  (mean_congr (fun _ => mul_left_comm ..)).trans (mean_cmul ..)

def coeffMap (m : K) : (K → KC) →ₗ[KC] (Zed → KC) where
  toFun := coeff m
  map_add' f g := by
    funext k
    simp only [Pi.add_apply, coeff_eq_mean, mul_add, mean_add]
  map_smul' c f := by
    funext k
    simp only [Pi.smul_apply, coeff_eq_mean, RingHom.id_apply, smul_eq_mul, mean_weight_comm]

section
variable (m : K) (f g : K → KC)

@[simp] theorem coeff_zero : coeff m 0 = 0 :=
  (coeffMap m).map_zero

theorem coeff_add : coeff m (f+g) = coeff m f + coeff m g :=
  (coeffMap m).map_add ..

theorem coeff_sub : coeff m (f-g) = coeff m f - coeff m g :=
  (coeffMap m).map_sub ..

theorem coeff_neg : coeff m (-f) = -coeff m f :=
  (coeffMap m).map_neg _

theorem coeff_smul (c : KC) : coeff m (c • f) = c • coeff m f :=
  (coeffMap m).map_smul ..

theorem coeff_smulK (c : K) : coeff m (c • f) = c • coeff m f :=
  ((coeffMap m).restrictScalars K).map_smul ..

end

/-! ## Synthesis -/

variable {z : Zed} {v : Zed → KC} {w' : ℝ}

theorem Bars.mono (h : Bars w v) (he : w ≤ w') : Bars w' v :=
  ⟨h.lifts, fun k hn => (h.freq k hn).mono (neg_le_neg he)⟩

namespace Key

def echo (m : K) (v : Zed → KC) (z : Zed) (x : K) : KC :=
  ∫ᶻ k : z.set, v k * solo m k x ∂tabZ _

lemma rows (m : K) (z : Zed) (hv : Lifts v) :
    Rows (fun (k : z.set) x => v k * solo m k x) Set.univ :=
  (LiftsOn.id.fst.val.post hv).mul
    (liftsOn_solo (.const _) LiftsOn.id.fst.val LiftsOn.id.snd)

lemma uniform_row [ElemTheory] (hm : Price (-w) m) (hv : Bars w v) (k : Zed) :
    UniformZ w (fun x => v k * solo m k x) := by
  by_cases h : v k = 0
  · simp only [h, zero_mul]
    exact .const _
  exact (UniformZ.const _).mul' (uniform_solo hm (hv.freq k h))

variable [GenericTheory] [IntegrationTheory]

lemma echo_round [ElemTheory] (m : K) (hv : Bars w v) (z : Zed) : Round m (echo m v z) := by
  obtain ⟨_, hm, he⟩ := ((eventual_price m).and (eventually_ge_atTop w)).exists
  exact (rows m z hv.lifts).round_integral
    (fun _ _ => (round_solo ..).smul _) (fun _ _ => uniform_row hm (hv.mono he) _)

lemma against (m : K) (hv : Lifts v) (hg : Lifts g) (z : Zed) :
    mean (fun x => g x * echo m v z x) =
      ∫ᶻ k : z.set, v k * coeff (-m) g k ∂tabZ _ := by
  refine (mean_mul_integral (rows m z hv) hg).trans ?_
  refine integralZ_congr fun k _ => ?_
  rw [mean_weight_comm, coeff_eq_mean, neg_neg]
  exact congrArg _ (mean_congr fun _ => mul_comm ..)

lemma echo_coeff [FourierTheory] (m : K) (hv : Lifts v)
    (hz : ∀ k ∉ z.set, v k = 0) : coeff m (echo m v z) = v := by
  funext k
  rw [coeff_eq_mean, against m hv (lifts_solo ..)]
  simp only [coeff_solo]
  by_cases hk : k ∈ z.set
  · rw [tabInt_single ⟨k, hk⟩]
    · simp
    · intro j h
      rw [ite_eq_right (fun hj => h (Subtype.ext hj.symm)), mul_zero]
  · rw [hz k hk]
    exact tabInt_zero fun j => by
      rw [ite_eq_right (fun (hj : k = j.val) => hk (hj ▸ j.property)), mul_zero]

end Key

section
variable [FourierTheory]

theorem Round.play_coeff (hf : Round m f) : play m (coeff m f) = f := by
  have h : Round m (play m (coeff m f)) ∧ coeff m (play m (coeff m f)) = coeff m f :=
    Classical.epsilon_spec (p := fun g => Round m g ∧ coeff m g = coeff m f) ⟨f, hf, rfl⟩
  exact h.1.coeff_inj hf h.2

variable [GenericTheory] [IntegrationTheory] [ElemTheory]

namespace Bars

lemma play_eq (hv : Bars w v) (m : K) (hz : ∀ k ∉ z.set, v k = 0) :
    play m v = echo m v z := by
  have h := (echo_round m hv z).play_coeff
  rwa [echo_coeff m hv.lifts hz] at h

theorem round_play (hv : Bars w v) (m : K) : Round m (play m v) := by
  obtain ⟨z, hz⟩ := exists_cover w
  rw [hv.play_eq _ (hv.trunc hz)]
  exact echo_round m hv z

theorem coeff_play (hv : Bars w v) (m : K) : coeff m (play m v) = v := by
  obtain ⟨z, hz⟩ := exists_cover w
  rw [hv.play_eq _ (hv.trunc hz)]
  exact echo_coeff m hv.lifts (hv.trunc hz)

theorem uniform_play (hv : Bars w v) (hm : Price (-w) m) :
    UniformZ w (play m v) := by
  obtain ⟨z, hz⟩ := exists_cover w
  rw [hv.play_eq _ (hv.trunc hz)]
  exact (rows m z hv.lifts).uniform_integral fun _ _ => uniform_row hm hv _

theorem price_play (hv : Bars w v) (m : K) (hw : 0 ≤ w) (hp : Price p v) :
    Price (p-w) (play m v) := by
  refine Price.close fun q hq => ?_
  obtain ⟨z, hz, hc⟩ := exists_cover_price hw (show w < p-q by exact lt_sub_comm.mp hq)
  rw [hv.play_eq _ (hv.trunc hz)]
  intro x
  rw [show q = -(p-q) + (p+0) by ring]
  exact price_tabInt hc ((rows m z hv.lifts).eval (.const x)) fun _ =>
    (hp.apply _).mul ((price_solo _ _).apply x)

end Bars

theorem Rows.play {D T : Type} [Reps D T] {U : Set D}
    {m : D → K} {v : D → Zed → KC} (hv : Rows v U) (hm : LiftsOn m U)
    (h : ∀ d ∈ U, Bars w (v d)) :
    Rows (fun d => play (m d) (v d)) U := by
  obtain ⟨z, hz⟩ := exists_cover w
  have hr : Rows (fun d => echo (m d) (v d) z) U :=
    LiftsOn.tabIntOn
      ((hv.evalOn LiftsOn.id.fst.fst LiftsOn.id.snd.val fun _ ha => ha.1.1).mul
        (liftsOn_solo (ofLiftsOn (ofLiftsOn hm)) LiftsOn.id.snd.val LiftsOn.id.fst.snd))
  exact hr.rcongr fun d hd => ((h d hd).play_eq _ ((h d hd).trunc hz)).symm

end

/-- Two truncations yield the same hyperfinite sum if both
contain the support of a liftable function. -/
theorem sum_table_trunc [GenericTheory] {A R : Type} [Reps A R] [DiscreteZ A]
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {a : A → B} (h : Lifts a) {s t : Set A} [Tabular s] [Tabular t]
    (hs : ∀ i ∉ s, a i = 0) (ht : ∀ i ∉ t, a i = 0) :
    (∫ᶻ i : s, a i ∂tabZ _) = ∫ᶻ i : t, a i ∂tabZ _ :=
  tabInt_rel (p := fun i j => i.val = j.val)
    (LiftsOn.id.fst.val.eq LiftsOn.id.snd.val)
    (LiftsOn.id.val.post h)
    (fun _ _ _ h h' => Subtype.ext (h.trans h'.symm))
    (fun _ _ _ h h' => Subtype.ext (h.symm.trans h'))
    (fun _ _ => congrArg a)
    (fun _ h => ht _ fun hm => h ⟨⟨_, hm⟩, rfl⟩)
    (fun _ h => hs _ fun hm => h ⟨⟨_, hm⟩, rfl⟩)

section

variable [GenericTheory] [IntegrationTheory] [ElemTheory] [FourierTheory]

namespace Round

theorem echo_coeff (hf : Round m f) (hz : ∀ k ∉ z.set, coeff m f k = 0) :
    echo m (coeff m f) z = f := by
  obtain ⟨_, hb⟩ := hf.exists_bars
  rw [← hb.play_eq m hz, hf.play_coeff]

/-- Parseval. No periodicity needed for the other factor. -/
theorem parseval (hf : Round m f) (hg : Lifts g) (z : Zed)
    (hz : ∀ k ∉ z.set, coeff m f k * coeff (-m) g k = 0) :
    mean (fun x => f x * g x) =
      ∫ᶻ k : z.set, coeff m f k * coeff (-m) g k ∂tabZ _ := by
  obtain ⟨w, hb⟩ := hf.exists_bars
  obtain ⟨z', hz'⟩ := exists_cover w
  have e := against m hb.lifts hg z'
  rw [hf.echo_coeff (hb.trunc hz')] at e
  refine (mean_congr (fun _ => mul_comm ..)).trans (e.trans ?_)
  exact sum_table_trunc (hb.lifts.mul (lifts_coeff _ hg))
    (fun k hk => mul_eq_zero_of_left (hb.trunc hz' k hk) _) hz

theorem exists_price (hf : Round m f) : ∃ p, Price p f := by
  obtain ⟨w, hb⟩ := hf.exists_bars
  obtain ⟨p, hp⟩ := hb.exists_price
  have h := (hb.mono (le_max_right 0 w)).price_play m (le_max_left ..) hp
  rw [hf.play_coeff] at h
  exact ⟨_, h⟩

end Round

end

/-! ## High frequency tests -/

namespace Tall

theorem zero : Tall m w 0 := by
  intro g _ _
  simp [mean_const]

theorem add (hf : Tall m w f) (hg : Tall m w g) : Tall m w (f + g) := by
  intro a ha hu
  simp only [Pi.add_apply, mul_add, mean_add, hf a ha hu, hg a ha hu, add_zero]

theorem neg (hf : Tall m w f) : Tall m w (-f) := by
  intro a ha hu
  simp only [Pi.neg_apply, mul_neg, mean_neg, hf a ha hu, neg_zero]

theorem sub (hf : Tall m w f) (hg : Tall m w g) : Tall m w (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem smul (hf : Tall m w f) (c : KC) : Tall m w (c • f) := by
  intro a ha hu
  simp only [Pi.smul_apply, smul_eq_mul, mean_weight_comm, hf a ha hu, mul_zero]

theorem mul (hf : Tall m w f) (hg : Periodic g) (hgu : UniformZ w g) :
    Tall m w (g * f) := by
  intro a ha hu
  have hwu := hu.mul' hgu
  simp only [Pi.mul_apply, ← mul_assoc]
  refine hf _ ⟨.of_uniform hwu, fun u i hi => ?_⟩ hwu
  rw [ha.twist u i hi, hg u i hi, mul_assoc]

theorem coeff_zero [ElemTheory] (hf : Tall m w f) (hm : Price (-w) m)
    (hk : Price (-w) k.val) : coeff m f k = 0 :=
  (coeff_eq_mean ..).trans (hf _ (round_solo ..) (uniform_solo hm.neg hk))

variable [GenericTheory] [IntegrationTheory]

theorem integral {A R : Type} [Reps A R] (μ : MeasureZ A) [μ.Finite]
    {a : A → K → KC} (ha : Rows a μ.set) (ht : ∀ x ∈ μ.set, Tall m w (a x)) :
    Tall m w (fun u => ∫ᶻ x, a x u ∂μ) := by
  intro g hg hu
  rw [mean_mul_integral ha hg.reg.lifts]
  exact (integralZ_congr fun x hx => ht x hx _ hg hu).trans (integralZ_zero _)

variable [FourierTheory] [ElemTheory]

theorem iff (hf : Lifts f) (hm : Price (-w) m) :
    Tall m w f ↔ ∀ k : Zed, Price (-w) k.val → coeff m f k = 0 := by
  refine ⟨fun ht _ => ht.coeff_zero hm, fun h g hg hu => ?_⟩
  have e (k : Zed) : coeff (-m) g k * coeff (- -m) f k = 0 := by
    rw [neg_neg]
    by_cases hn : coeff (-m) g k = 0
    · exact mul_eq_zero_of_left hn _
    · exact mul_eq_zero_of_right _ (h _ ((hg.bars hm.neg hu).freq k hn))
  rw [hg.parseval hf 0 (fun k _ => e k)]
  exact tabInt_zero fun _ => e _

theorem limit (hf : Lifts f)
    (h : ∀ p, ∃ g, Lifts g ∧ Tall m w g ∧ Price p (g-f)) :
    Tall m w f := by
  intro a ha hu
  obtain ⟨q, hq⟩ := ha.exists_price
  refine (zero_of_price fun p => ?_)
  obtain ⟨g, hg, ht, hp⟩ := h (p-q)
  have e : Price (q + (p-q)) (mean (fun x => a x * (g x - f x))) :=
    price_mean (ha.reg.lifts.mul (hg.sub hf)) fun x => (hq.apply x).mul (hp x)
  simpa only [add_sub_cancel, mul_sub, mean_sub, ht a ha hu, zero_sub, neg_neg] using e.neg

end Tall

/-! ## Translation and differentiation -/

theorem Round.translate (hf : Round m f) (c : K) : Round m (fun x => f (x+c)) where
  reg :=
    let ⟨_, h⟩ := hf.reg
    .of_uniform (h.translate c)
  twist u i hi := by rw [add_right_comm, hf.twist _ _ hi]

theorem Round.periodic_mul (hf : Round m f) (hg : Round (-m) g) :
    Periodic (fun x => g x * f x) := by
  intro u i hi
  dsimp only
  rw [hg.twist _ _ hi, hf.twist _ _ hi, mul_mul_mul_comm, neg_mul, ← KC.wave_add,
    neg_add_cancel, KC.wave_zero, one_mul]

section
variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {a : K → A} [IntegrationTheory]

theorem mean_translate (ha : Periodic a) (h : Lifts a) (c : K) :
    mean (fun x => a (x+c)) = mean a := by
  have ht : 2 * K.pi ≠ 0 := mul_ne_zero (by norm_num) K.pi_ne_zero
  unfold mean
  refine Eq.trans ?_ (unitZ_translate (c/(2*K.pi)) ?_ ?_)
  · simp only [mul_add, mul_div_cancel₀ _ ht]
  · intro x i hi
    dsimp only
    rw [mul_add, ha _ _ (cartInt_k.mp hi)]
  · exact ((LiftsOn.const _).mul .id).post h

theorem mean_reflect (ha : Periodic a) (h : Lifts a) :
    mean (fun x => a (-x)) = mean a := by
  unfold mean
  refine Eq.trans ?_ (unitZ_neg ?_ ?_)
  · simp only [mul_neg]
  · intro x i hi
    dsimp only
    rw [mul_add, ha _ _ (cartInt_k.mp hi)]
  · exact ((LiftsOn.const _).mul .id).post h

theorem hasDifZ_mean {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {v : X → K → A} {s : Set X} {x : X} (hh : ∀ u, Hol (fun t => v t u) s)
    (hv : ∀ t ∈ s, Lifts (v t)) (hx : NearZ x s) (d : X) :
    HasDifZ (fun t => mean (v t)) x d (mean (fun u => difZ (fun t => v t u) x d)) :=
  hasDifZ_integralZ_finite_hol
    (fun _ _ => hh _) (fun _ ht => ((LiftsOn.const _).mul .id).post (hv _ ht)) hx d

end

namespace Tall

variable [IntegrationTheory]

theorem translate (ht : Tall m w f) (hr : Round m f) (c : K) :
    Tall m w (fun x => f (x+c)) := by
  intro g hg hu
  have h := hg.translate (-c)
  simpa only [add_neg_cancel_right] using
    (mean_translate (hr.periodic_mul h) (h.reg.lifts.mul hr.reg.lifts) c).trans
      (ht _ h (hu.translate _))

variable [ArcTheory]

theorem dif_family {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    {v : X → K → KC} {x : X} {r : ℝ} (hv : ∀ t ∈ disc r x, Lifts (v t))
    (hh : ∀ u, Hol (fun t => v t u) (disc r x))
    (ht : ∀ t ∈ disc r x, Tall m w (v t)) (d : X) :
    Tall m w (fun u => difZ (fun t => v t u) x d) := by
  intro g hg hu
  let a t := mean (fun u => g u * v t u)
  have ha : a =ᶠ[nhdsZ x] (fun _ => 0) := ⟨r, fun t he => ht t he g hg hu⟩
  have hd : difZ a x d = _ :=
    (hasDifZ_mean (fun u => (Hol.const (g u)).mul (hh u))
      (fun t h => hg.reg.lifts.mul (hv t h)) (.disc r x) d).difZ
  rw [difZ_congr ha, difZ_const] at hd
  rw [hd]
  refine mean_congr fun u => ?_
  have hu' : HolAt (fun t => v t u) x := ⟨r, hh u⟩
  exact ((hu'.hasDifZ d).linear (LinearMap.mul K KC (g u))).difZ.symm

theorem dif (ht : Tall m w f) (hr : Round m f) :
    Tall m w (fun u => difZ f u 1) := by
  obtain ⟨r, hu⟩ := hr.reg
  have h (u : K) : Hol (fun t => f (u+t)) (disc r (0 : K)) := by
    simpa only [add_comm _ u] using (hu.translate u).hol 0
  have hf (u : K) : difZ f u 1 = difZ (fun t => f (u+t)) 0 1 :=
    difZ_congr_line (.of_forall fun _ => by rw [zero_add])
  rw [funext hf]
  exact dif_family (fun t _ => (hr.translate t).reg.lifts)
    h (fun t _ => ht.translate hr t) 1

end Tall

end

open ZoomCalc
open scoped FastAdd

theorem roundKit
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [FourierTheory] :
    RoundKit where
  solo m k :=
    { round := round_solo m k
      uniform := fun _ => uniform_solo
      price := price_solo m k
      coeff := coeff_solo m k }
  coeff hf :=
    { lifts := lifts_coeff _ hf.reg.lifts
      price := price_coeff _ hf.reg.lifts
      bars := fun _ => hf.bars
      tall_iff := fun _ => Tall.iff hf.reg.lifts
      play := hf.play_coeff
      synthesis := fun hz => congrFun (hf.echo_coeff hz).symm
      parseval := fun hg => hf.parseval hg.reg.lifts }
  play m hv :=
    { round := hv.round_play m
      coeff := hv.coeff_play m
      uniform := fun _ => hv.uniform_play
      price := hv.price_play m }
  family :=
    { solo := liftsOn_solo LiftsOn.id.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
      coeff := fun hm hv => hv.coeff hm
      play := fun hm hv => hv.play hm }
  tall _ _ :=
    { zero := .zero
      add := Tall.add
      smul := fun c ht => ht.smul c
      mul := Tall.mul
      limit := Tall.limit
      dif := fun hr ht => ht.dif hr
      dif_family := fun hf hh ht => Tall.dif_family
        (fun _ _ => ((LiftsOn.const _).pair .id).post hf) hh ht 1
      integral := Tall.integral }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.roundKit

/-! ## Ribbon algebra -/

open scoped ZoomCalc.Tablet

section
variable [Zoom] {u u' v : Ribbon} {w p q : ℝ}

theorem Padded.lifts (h : Padded u) : Lifts u :=
  let ⟨_, h⟩ := h
  h.lifts

namespace Mark

def pack (z : Zed) : (Pair × Bool) × z.set ≃ box z where
  toFun x := ⟨(x.2.val, x.1), x.2.property⟩
  invFun a := (a.val.2, ⟨a.val.1, a.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem lifts_pack (z : Zed) : Lifts (pack z) :=
  (LiftsOn.id.snd.val.pair LiftsOn.id.fst).subtype_mk _

theorem box_card_price {z : Zed} (hc : Price p (tabCard z.set)) :
    Price p (tabCard (box z)) := by
  rw [← tabCard_bij (lifts_pack z) (pack z).bijective, tabCard_prod, tabCard_fintype]
  rw [← zero_add p]
  exact (Price.natCast _).mul hc

theorem box_sum [GenericTheory] (z : Zed) (hu : Lifts u) :
    (∫ᶻ a : box z, u a ∂tabZ _) = ∑ i, ∑ b, ∫ᶻ k : z.set, u (k, i, b) ∂tabZ _ := by
  rw [← tabInt_comp (lifts_pack z) (pack z).bijective (LiftsOn.id.val.post hu),
    tabInt_prod ((lifts_pack z).val.post hu), tabInt_fintype, Fintype.sum_prod_type]
  rfl

end Mark

theorem dot_comm (u v : Ribbon) : dot u v = dot v u := by
  simp only [dot, mul_comm]

variable [RoundKit] [GenericTheory]

theorem Padded.dot_eq (hu : Padded u) (hv : Padded v) {z : Zed}
    (h : ∀ a ∉ Mark.box z, u a * v a = 0) :
    dot u v = ∫ᶻ a : Mark.box z, u a * v a ∂tabZ _ := by
  refine Eq.trans ?_ (Mark.box_sum z (hu.lifts.mul hv.lifts)).symm
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hv⟩ := hv
  have hu' := RoundKit.play 0 (hu.bars i b)
  have hv' := RoundKit.play 0 (hv.bars i b)
  have parse := (RoundKit.coeff hu'.round).parseval (g := play 0 (fun k => v (k, i, b)))
  simp only [neg_zero] at parse
  specialize parse hv'.round z
  rw [hu'.coeff, hv'.coeff] at parse
  exact parse fun k => h (k, i, b)

theorem Pad.dot_eq (hu : Pad w u) (hv : Padded v) {z : Zed} (hz : Covers w z) :
    dot u v = ∫ᶻ a : Mark.box z, u a * v a ∂tabZ _ :=
  hu.padded.dot_eq hv fun a ha => mul_eq_zero_of_left (hu.trunc hz a ha) _

theorem add_dot (hu : Padded u) (hu' : Padded u') (hv : Padded v) :
    dot (u + u') v = dot u v + dot u' v := by
  obtain ⟨w, hu, hu'⟩ := hu.common hu'
  obtain ⟨_, hz⟩ := exists_cover w
  rw [(hu.add hu').dot_eq hv hz, hu.dot_eq hv hz, hu'.dot_eq hv hz]
  simp only [Pi.add_apply, add_mul, integralZ_add]

theorem smul_dot (hu : Padded u) (hv : Padded v) (c : KC) :
    dot (c • u) v = c * dot u v := by
  obtain ⟨w, hu⟩ := hu
  obtain ⟨_, hz⟩ := exists_cover w
  rw [(hu.smul c).dot_eq hv hz, hu.dot_eq hv hz]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integralZ_const_mul_c]

theorem omega_skew (hu : Padded u) (hv : Padded v) :
    omega u v = - omega v u := by
  obtain ⟨w, hu, hv⟩ := hu.common hv
  obtain ⟨z, hz⟩ := exists_cover w
  rw [omega, omega, hu.dot_eq hv.spin.padded hz, hv.dot_eq hu.spin.padded hz, ← integralZ_neg]
  let f (a : Mark.box z) : Mark.box z := ⟨a.val.flip, a.property⟩
  have hf : Lifts f := (liftsOn_flip LiftsOn.id.val).subtype_mk _
  have hi : Function.Involutive f := fun _ => Subtype.ext (Mark.flip_flip _)
  refine tabInt_bij hf hi.bijective (LiftsOn.id.val.post (hu.lifts.mul hv.spin.lifts)) fun a => ?_
  change u a * spin v a = -(v a.val.flip * spin u a.val.flip)
  cases e : a.val.pol <;> simp [spin, e, mul_comm]

theorem Pad.dot_price (hu : Pad w u) (hv : Padded v) (hw : 0 ≤ w)
    (hp : Price p u) (hq : Price q v) :
    Price (p + q - w) (dot u v) := by
  refine Price.close fun r hr => ?_
  obtain ⟨z, hz, hc⟩ := exists_cover_price hw (lt_sub_comm.mp hr)
  rw [hu.dot_eq hv hz, show r = -(p+q-r) + (p+q) by ring]
  exact price_tabInt (Mark.box_card_price hc) (LiftsOn.id.val.post (hu.lifts.mul hv.lifts))
    fun a => (hp.apply a).mul (hq a)

theorem Rows.dot {D T : Type} [Reps D T] {U : Set D} {u v : D → Ribbon}
    (hu : Rows u U) (hv : Rows v U)
    (hp : ∀ d ∈ U, Pad w (u d)) (hq : ∀ d ∈ U, Padded (v d)) :
    LiftsOn (fun d => dot (u d) (v d)) U := by
  obtain ⟨z, hz⟩ := exists_cover w
  have hr : Rows (fun _ (a : Mark.box z) => a.val) U := LiftsOn.id.snd.val
  have hl : LiftsOn (fun d => ∫ᶻ a : Mark.box z, u d a * v d a ∂tabZ _) U :=
    LiftsOn.tabIntOn ((hu.rcomp hr).mul (hv.rcomp hr))
  exact hl.congr fun d hd => ((hp d hd).dot_eq (hq d hd) hz).symm

end

theorem spool_canonical [Zoom] [Request] [Design] [Forecast] (s : Stage) :
    0 < (spool s).val ∧ ExactPrice (-freqLow s) (spool s).val :=
  Classical.epsilon_spec (p := fun z : Zed => 0 < z.val ∧ ExactPrice (-freqLow s) z.val)
    (exists_cutoff (mul_nonneg s.weight_pos.le (inv_nonneg.mpr (Nat.cast_nonneg _))))

theorem fourier_rules [RoundKit] [GenericTheory] : Fourier where
  ribbon :=
    { sum := fun _ => fun hu hv => hu.dot_eq hv
      price := fun hb hu hv => hu.dot_price hv hb
      lifts := Rows.dot
      comm := fun _ _ => dot_comm _ _
      add := add_dot
      smul := smul_dot
      skew := omega_skew
      price_card := fun _ hb hz => Mark.box_card_price (price_card_set hb hz)
      some_price := Padded.exists_price }
  spool_spec _ := spool_canonical _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Soft.fourier_rules

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
