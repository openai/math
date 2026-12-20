module

public import OAI.NumberTheory.HeckeWeil.AR.ProductDispl
public import OAI.NumberTheory.HeckeWeil.AR.Reval
public import OAI.NumberTheory.HeckeWeil.G.Latitude
public import Mathlib.Analysis.SpecialFunctions.Exp
import OAI.NumberTheory.HeckeWeil.G.PureLens
import OAI.NumberTheory.HeckeWeil.G.WebConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Amplifying a coarse call bound to a sharp exponential bound
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Extremal

open Filter MeasureTheory Real Set
open scoped Topology

section Cash

def cash (J a b z : ℝ) : ℝ := exp (max a (min z b) / J) - exp (a / J)

def combo (J a b : ℝ) (c : ℝ → ℝ) : ℝ :=
  (exp (a / J) * (c a - c b) +
    ∫ s in a..b, exp (s / J) * (c s - c b) / J) / J


variable {J a b : ℝ}

lemma cash_combo (hJ : 0 < J) (hab : a ≤ b) (z : ℝ) :
    cash J a b z = combo J a b (fun s => max (z - s) 0) := by
  let t := max a (min z b)
  have ha : a ≤ t := le_max_left _ _
  have hb : t ≤ b := max_le hab (min_le_right _ _)
  have h (s) (hs : s ∈ Icc a t) :
      max (z - s) 0 - max (z - b) 0 = t - s := by
    rcases hs with ⟨_, _⟩
    unfold t at *
    grind
  let f (s : ℝ) := exp (s / J) * (max (z - s) 0 - max (z - b) 0) / J
  have right : (∫ s in t..b, f s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    rw [uIcc_of_le hb]
    rintro s ⟨_, _⟩
    have : max (z - s) 0 = max (z - b) 0 := by unfold t at *; grind
    simp [f, this]
  let F (s : ℝ) := exp (s / J) * (t - s + J)
  have cf : Continuous f := by unfold f; fun_prop
  have left : (∫ s in a..t, f s) = F t - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (cf.intervalIntegrable ..)
    rw [uIcc_of_le ha]
    intro s hs
    refine (((hasDerivAt_id' s).div_const J).exp.mul
      (((hasDerivAt_id' s).const_sub t).add_const J)).congr_deriv ?_
    simp only [f, h s hs]
    field_simp
    ring
  unfold combo
  rw [← intervalIntegral.integral_add_adjacent_intervals
     (cf.intervalIntegrable a t) (cf.intervalIntegrable t b), left, right, h _ ⟨le_rfl, ha⟩]
  change exp (t / J) - exp (a / J) = _
  unfold F
  field_simp
  ring

open HeckeWeil.AR

lemma combo_law (hJ : 0 < J) (hab : a ≤ b)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (h : Integrable (fun z => z) μ) :
    combo J a b (strike μ) = ∫ z, cash J a b z ∂μ := by
  let f (z s : ℝ) := exp (s / J) * (max (z - s) 0 - max (z - b) 0) / J
  have i : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioc a b))) := by
    refine (integrable_const (exp (b / J) * (b - a) / J)).mono' ?_ ?_
    · unfold f Function.uncurry
      fun_prop
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    rintro ⟨z, s⟩ (⟨ha, hb⟩ : s ∈ Ioc a b)
    have h₁ : 0 ≤ max (z - s) 0 - max (z - b) 0 := by grind
    have h₂ : max (z - s) 0 - max (z - b) 0 ≤ b - a := by grind
    change ‖exp (s / J) * _ / J‖ ≤ _
    rw [norm_of_nonneg (by positivity)]
    gcongr
  have k (s) : Integrable (fun z => max (z - s) 0) μ :=
    (h.sub (integrable_const s)).sup (integrable_const _)
  symm
  simp only [cash_combo hJ hab, combo, intervalIntegral.integral_of_le hab]
  rw [integral_div, integral_add, integral_integral_swap i]
  · simp only [f, integral_div, integral_const_mul, integral_sub (k _) (k _),
      strike]
  · exact ((k a).sub (k b)).const_mul _
  · exact i.integral_prod_left

lemma combo_le (hJ : 0 < J) (hab : a ≤ b) {c : ℝ → ℝ} (hc : Continuous c)
    (hb : 0 ≤ c b) {R : ℝ} (h : ∀ s, exp (s / J) * c s ≤ J * R) :
    combo J a b c ≤ (1 + (b - a) / J) * R := by
  have h' (s) : exp (s / J) * (c s - c b) ≤ J * R :=
    le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ hb) (exp_pos _).le) (h s)
  unfold combo
  rw [div_le_iff₀ hJ]
  apply le_trans (b := J * R + ∫ _s in a..b, R)
  · refine add_le_add (h' _) (intervalIntegral.integral_mono_on hab
      (Continuous.intervalIntegrable (by fun_prop) ..)
      (continuous_const.intervalIntegrable ..) ?_)
    intro s _
    rw [div_le_iff₀ hJ, mul_comm R]
    exact h' s
  apply le_of_eq
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp

lemma combo_cont {X : Type*} [TopologicalSpace X] (c : X → ℝ → ℝ)
    (hc : Continuous (fun p : X × ℝ => c p.1 p.2)) :
    Continuous fun x => combo J a b (c x) := by
  have h (s) : Continuous fun x => c x s :=
    hc.comp (continuous_id.prodMk (continuous_const (y := s)))
  refine Continuous.div_const ((continuous_const.mul ((h _).sub (h _))).add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)) _
  exact (((continuous_snd.div_const _).rexp.mul
    (hc.sub ((h b).comp continuous_fst))).div_const _)

lemma combo_aff {c d e : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    (u v : ℝ) (h : ∀ s, e s = u * c s + v * d s) :
    combo J a b e = u * combo J a b c + v * combo J a b d := by
  have hf (s) : exp (s / J) * (e s - e b) / J =
      u * (exp (s / J) * (c s - c b) / J) + v * (exp (s / J) * (d s - d b) / J) := by
    rw [h, h]
    ring
  unfold combo
  simp only [hf]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h, h]
  · ring
  · exact Continuous.intervalIntegrable (by fun_prop) ..
  · exact Continuous.intervalIntegrable (by fun_prop) ..

lemma cash_nonneg (hJ : 0 < J) (z : ℝ) : 0 ≤ cash J a b z :=
  sub_nonneg.mpr (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (le_max_left ..) hJ.le))

lemma cash_int (hJ : 0 < J) {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => cash J a b (f x)) μ := by
  refine (integrable_const (exp (max a b / J))).mono' (by unfold cash; fun_prop) ?_
  filter_upwards with x
  rw [norm_of_nonneg (cash_nonneg hJ _)]
  unfold cash
  apply le_trans (sub_le_self _ (exp_pos _).le)
  gcongr
  exact min_le_right ..

lemma cash_mul (hJ : 0 < J) (x y : ℝ) :
    cash J a b x * cash J a b y ≤ cash J (a+a) (b+b) (x+y) := by
  rcases le_total (min x b) a with hx | hx
  · have : cash J a b x = 0 := by simp [cash, hx]
    simpa [this] using cash_nonneg (a := a+a) (b := b+b) hJ (x+y)
  rcases le_total (min y b) a with hy | hy
  · have : cash J a b y = 0 := by simp [cash, hy]
    rw [this, mul_zero]
    exact cash_nonneg hJ _
  have hxy : exp (max a (min x b) / J) * exp (max a (min y b) / J) ≤
      exp (max (a+a) (min (x+y) (b+b)) / J) := by
    rw [← exp_add, ← add_div]
    gcongr
    grind
  have h₁ := mul_nonneg (exp_pos (a / J)).le (cash_nonneg (a := a) (b := b) hJ x)
  have h₂ := mul_nonneg (exp_pos (a / J)).le (cash_nonneg (a := a) (b := b) hJ y)
  unfold cash at *
  rw [add_div, exp_add]
  linarith

lemma cash_conv (hJ : 0 < J) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ z, cash J a b z ∂μ) ^ 2 ≤ ∫ z, cash J (a+a) (b+b) z ∂μ.conv μ := by
  have i : Integrable (cash J a b) μ := cash_int hJ measurable_id
  rw [pow_two, ← integral_prod_mul, Measure.conv,
    integral_map (by fun_prop) (by unfold cash; fun_prop)]
  exact integral_mono (i.mul_prod i) (cash_int hJ (by fun_prop)) (fun _ => cash_mul hJ ..)


/-- Real Fatou with frequent upper bound. -/
public lemma real_fatou (μ : Measure ℝ) (f : ℝ → ℝ → ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (hf : ∀ t, Measurable (f t)) (h0 : ∀ t z, 0 ≤ f t z)
    (ht : ∀ z, Tendsto (fun t => f t z) atTop (𝓝 (g z)))
    {Q : ℝ} (h : ∃ᶠ t in atTop, Integrable (f t) μ ∧ ∫ z, f t z ∂μ ≤ Q) :
    Integrable g μ ∧ ∫ z, g z ∂μ ≤ Q := by
  have hQ : 0 ≤ Q := by
    obtain ⟨t, _, h⟩ := h.exists
    exact (integral_nonneg (h0 t)).trans h
  have g0 : 0 ≤ᵐ[μ] g := .of_forall fun z =>
    ge_of_tendsto' (ht z) (fun t => h0 t z)
  have hfub : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal Q := by
    have H := lintegral_liminf_le (μ := μ) (u := atTop) (fun t => (hf t).ennreal_ofReal)
    simp_rw [fun z => (ENNReal.tendsto_ofReal (ht z)).liminf_eq] at H
    refine H.trans (liminf_le_of_frequently_le (h.mono ?_))
    rintro t ⟨i, e⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall (h0 t))]
    exact ENNReal.ofReal_le_ofReal e
  have i : Integrable g μ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal g0).mpr (hfub.trans_lt ENNReal.ofReal_lt_top)⟩

  rw [← ofReal_integral_eq_lintegral_ofReal i g0] at hfub
  exact ⟨i, (ENNReal.ofReal_le_ofReal_iff hQ).mp hfub⟩

lemma cash_limit (hJ : 0 < J) (μ : Measure ℝ) [IsFiniteMeasure μ]
    {Q : ℝ} (h : ∀ a b, a ≤ b → ∫ z, cash J a b z ∂μ ≤ Q) :
    Integrable (fun z => exp (z / J)) μ ∧ ∫ z, exp (z / J) ∂μ ≤ Q := by
  refine real_fatou μ (fun t => cash J (-t) t) (by fun_prop)
    (by unfold cash; fun_prop) (fun _ => cash_nonneg hJ) ?_ ?_
  · intro z
    have H : Tendsto (fun t => exp (-t/J)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hJ)
    rw [← sub_zero (exp (z / J))]
    refine (tendsto_const_nhds.sub H).congr' ?_
    filter_upwards [eventually_ge_atTop z, eventually_ge_atTop (-z)] with t h1 h2
    rw [cash, min_eq_left h1, max_eq_right (by linarith)]
  · exact (eventually_ge_atTop 0).frequently.mono fun _ ht =>
      ⟨cash_int hJ measurable_id, h _ _ (by linarith)⟩

end Cash

open HeckeWeil HeckeWeil.AR HeckeWeil.G HeckeWeil.G.Optics

section Prism

variable {F : Frame} {W : Web F} [Lat W] {A : F}


lemma combo_call {X : Type*} [WBT X] [LawTheory X] {J a b : ℝ}
    (hJ : 0 < J) (hab : a ≤ b) (x y : X) :
    combo J a b (call x y) = ∫ z, cash J a b z ∂displ x y := by
  rw [← combo_law hJ hab _ (displ_int x y), show call x y = _ from
    funext (displ_call x y) |>.symm]

variable [RevalAPI.{1}] [DisplAPI.{1}] {J a b : ℝ}

def tone (J a b : ℝ) (x y : Bnd (W A)) (p : prism W) :=
  combo J a b (call (see p x) (see p y))

lemma see_call (x y : Bnd (W A)) (p : prism W) (s : ℝ) :
    call (see p x) (see p y) s = p.val A y - p.val A (y ⊓ shift x s) :=
  readCall p x y s

lemma tone_cont (x y : Bnd (W A)) : Continuous (tone J a b x y) := by
  apply combo_cont
  refine continuous_prod_of_continuous_lipschitzWith' _ 1 ?_ ?_
  · intro p
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simpa [Real.dist_eq, Lat.rate_one] using call_slope (see p x) (see p y) s t
  · intro s
    simp only [see_call]
    have h (z) : Continuous (fun p : prism W => p.val A z) :=
      (continuous_apply z).comp ((continuous_apply A).comp continuous_subtype_val)
    exact (h _).sub (h _)

lemma tone_aff (x y : Bnd (W A)) {p q r : prism W} {u v : ℝ}
    (e : r.val = u • p.val + v • q.val) :
    tone J a b x y r = u * tone J a b x y p + v * tone J a b x y q := by
  refine combo_aff (by fun_prop) (by fun_prop) u v ?_
  intro s
  simp only [see_call, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma tone_orig (x y : Bnd (W A)) :
    tone J a b x y (original W) = combo J a b (call x.val y.val) :=
  congrArg _ (funext (see_call x y _))


variable [ProductDisplAPI.{1}]

/-- Squaring via Krein-Milman and convolution at extreme nodes. -/
lemma tone_square (hJ : 0 < J) (hab : a ≤ b)
    (x y : Bnd (W A)) (p : prism W) :
    tone J a b x y p ^ 2 ≤ tone J (a+a) (b+b) (cappedTen x x) (cappedTen y y) p := by
  let S := {p : prism W | tone J a b x y p ^ 2 ≤
    tone J (a+a) (b+b) (cappedTen x x) (cappedTen y y) p}
  let T := Subtype.val '' S
  have cl : IsClosed T :=
    ((isClosed_le ((tone_cont ..).pow 2) (tone_cont ..)).isCompact.image
      continuous_subtype_val).isClosed
  have cv : Convex ℝ T := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ u v hu hv h
    let r : prism W := ⟨_, convex_prism W p.prop q.prop hu hv h⟩
    refine ⟨r, ?_, rfl⟩
    have e : r.val = u • p.val + v • q.val := rfl
    simp only [S, mem_ofPred, tone_aff _ _ e]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hp hu)
      (mul_le_mul_of_nonneg_left hq hv))
    exact even_two.convexOn_pow.2 (mem_univ _) (mem_univ _) hu hv h

  have sub : prism W ⊆ T := by
    rw [← closure_convexHull_extremePoints (compact_prism W) (convex_prism W)]
    refine closure_minimal (convexHull_min ?_ cv) cl
    intro z hz
    let r : prism W := ⟨z, hz.1⟩
    have := (focused_extreme r hz).center
    refine ⟨r, ?_, rfl⟩
    simp only [S, mem_ofPred, tone]
    rw [combo_call hJ hab, combo_call hJ (add_le_add hab hab),
      seeTen, seeTen, displ_ten_pair]
    exact cash_conv hJ _
  obtain ⟨q, hq, e⟩ := sub p.prop
  rwa [← Subtype.ext e]


lemma combo_square [AllTight W] (hJ : 0 < J) (hab : a ≤ b) (x y : W A) :
    combo J a b (call x y) ^ 2 ≤ combo J (a+a) (b+b) (call (x ⊗ᵍ x) (y ⊗ᵍ y)) := by
  have d : DenseRange (fun x : Bnd (W A) => x.val) :=
    fun z => by
      refine closure_mono (s := cappedSet _) ?_ (bt_tight z)
      exact fun x hx => ⟨⟨x, hx⟩, rfl⟩
  induction x, y using d.induction_on₂ with
  | hp =>
    exact isClosed_le ((combo_cont _ (by fun_prop)).pow 2) (combo_cont _ (by fun_prop))
  | h x y =>
    have H := tone_square hJ hab x y (original W)
    rw [tone_orig, tone_orig] at H
    exact H

end Prism


lemma exponential_beats_affine {x q : ℝ} (hq : 0 ≤ q) (B C : ℝ)
    (h : ∀ n : ℕ, x ^ (2^n) ≤ (1 + 2^n * B) * (C * q ^ (2^n))) : x ≤ q := by
  by_contra! hx
  have hx0 : 0 < x := hq.trans_lt hx
  have r : |q/x| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hx0]
    exact hx
  have t : Tendsto (fun n : ℕ => (1 + n * B) * (C * (q/x)^n)) atTop (𝓝 0) := by
    have v := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 r).add
      ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 r).const_mul B)).const_mul C
    simp only [mul_zero, add_zero, pow_zero, pow_one] at v
    exact v.congr (by intro; ring)
  obtain ⟨n, hn⟩ := ((t.comp (tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (2 : ℕ) by decide))).eventually (gt_mem_nhds zero_lt_one)).exists
  change (1 + ((2^n : ℕ) : ℝ) * B) * (C * (q/x)^(2^n)) < 1 at hn
  push_cast at hn
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at hn
  exact hn.not_ge (h n)

/-- A coarse call bound for a class of priced pairs closed under
tensor squaring amplifies to the sharp exponential moment bound. -/
public lemma mgf_bound [RevalAPI.{1}] [DisplAPI.{1}] [ProductDisplAPI.{1}]
    {F : Frame} {W : Web F} [Lat W] [AllTight W] {A : F}
    {J : ℝ} (hJ : 0 < J) (C : ℝ) (P : ∀ {A : F}, W A → W A → ℝ → Prop)
    (sq : ∀ {A : F} {x y : W A} {q}, P x y q → P (x ⊗ᵍ x) (y ⊗ᵍ y) (q ^ 2))
    (rough : ∀ {A : F} {x y : W A} {q}, P x y q →
      ∀ s, exp (s / J) * call x y s ≤ J * (C * q))
    {x y : W A} {q : ℝ} (hq : 0 ≤ q) (p : P x y q) :
    Integrable (fun z => exp (z / J)) (displ x y) ∧
      ∫ z, exp (z / J) ∂displ x y ≤ q := by
  refine cash_limit hJ _ (fun a b hab => ?_)
  rw [← combo_call hJ hab]
  apply exponential_beats_affine hq ((b-a) / J) C
  clear hq
  intro n
  induction n generalizing A q a b with
  | zero =>
    simpa only [pow_zero, pow_one, one_mul] using
      combo_le hJ hab (by fun_prop) (call_nonneg ..) (rough p)
  | succ n ih =>
    rw [pow_succ' (2 : ℕ), pow_mul, pow_mul, pow_succ (2 : ℝ)]
    refine le_trans (pow_le_pow_left₀ (sq_nonneg _) (combo_square hJ hab x y) _) ?_
    refine le_trans (ih (sq p) _ _ (add_le_add hab hab)) ?_
    exact le_of_eq (by ring)

end OAI.NumberTheory.BSD.C02.Extremal
