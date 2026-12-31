module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The absorption argument for Corollary 7.9

In `hls` we split at the amplitude $r^{-1/8}$ for lag $r$. This gives
one term we can integrate over lag and a product of eighth powers.

## Integral estimates via nonnegative majorants

`Paid μ f b` means `f` is bounded above a.e. by an integrable nonnegative function
of integral ≤ `b`. It helps pass estimates through slices and changes of
variables without spelling out measurability of intermediates. When paying
for a kernel in two stages, Fubini lets us switch integration order
(`Paid.swap`).
-/

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

open Set _root_.MeasureTheory Filter

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

@[expose] def Paid (μ : Measure X) (f : X → ℝ) (b : ℝ) : Prop :=
  ∃ g, f ≤ᵐ[μ] g ∧ 0 ≤ᵐ[μ] g ∧ Integrable g μ ∧ (∫ x, g x ∂μ) ≤ b

namespace Paid

variable {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {b c : ℝ}

lemma of_integral (hi : Integrable f μ) (h0 : ∀ x, 0 ≤ f x) (he : (∫ x, f x ∂μ) ≤ b) :
    Paid μ f b :=
  ⟨f, .of_forall fun _ => le_rfl, .of_forall h0, hi, he⟩

lemma zero : Paid μ (fun _ => 0) 0 := of_integral (integrable_zero ..) (fun _ => le_rfl) (by simp)

lemma mono (h : Paid μ g b) (h' : f ≤ᵐ[μ] g) : Paid μ f b := by
  obtain ⟨a, ha, ht⟩ := h
  exact ⟨a, h'.trans ha, ht⟩

lemma trans (h : Paid μ f b) (h' : b ≤ c) : Paid μ f c := by
  obtain ⟨_, ha, h0, hi, he⟩ := h
  exact ⟨_, ha, h0, hi, he.trans h'⟩

lemma add (h : Paid μ f b) (h' : Paid μ g c) : Paid μ (fun x => f x + g x) (b + c) := by
  obtain ⟨a, ha, h0, hi, he⟩ := h
  obtain ⟨a', ha', h0', hi', he'⟩ := h'
  exact ⟨fun x => a x + a' x, (ha.and ha').mono (fun _ h => add_le_add h.1 h.2),
    (h0.and h0').mono (fun _ h => add_nonneg h.1 h.2),
    hi.add hi', (integral_add hi hi').trans_le (add_le_add he he')⟩

lemma mul (h : Paid μ f b) (hc : 0 ≤ c) : Paid μ (fun x => c * f x) (c * b) := by
  obtain ⟨a, ha, h0, hi, he⟩ := h
  exact ⟨fun x => c * a x, ha.mono (fun _ h => mul_le_mul_of_nonneg_left h hc),
    h0.mono (fun _ h => mul_nonneg hc h), hi.const_mul c,
    (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left he hc)⟩

lemma sum {ι : Type} (s : Finset ι) {f : ι → X → ℝ} {b : ι → ℝ}
    (h : ∀ i, Paid μ (f i) (b i)) :
    Paid μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma restrict {ν : Measure X} (h : Paid μ f b) (hle : ν ≤ μ) : Paid ν f b := by
  obtain ⟨a, ha, h0, hi, he⟩ := h
  exact ⟨a, ha.filter_mono (ae_mono hle), h0.filter_mono (ae_mono hle), hi.mono_measure hle,
    (integral_mono_measure hle h0 hi).trans he⟩

lemma comp (h : Paid μ f b) {r : Y → X} (hr : MeasurePreserving r ν μ) :
    Paid ν (fun y => f (r y)) b := by
  obtain ⟨a, ha, h0, hi, he⟩ := h
  refine ⟨fun y => a (r y), hr.quasiMeasurePreserving.ae ha, hr.quasiMeasurePreserving.ae h0,
    (hr.integrable_comp hi.1).mpr hi, ?_⟩
  rw [← integral_map hr.measurable.aemeasurable (hr.map_eq.symm ▸ hi.1), hr.map_eq]
  exact he

lemma integral (h : Paid μ f b) : (∫ x, f x ∂μ) ≤ b := by
  obtain ⟨a, ha, h0, hi, he⟩ := h
  refine le_trans ?_ he
  by_cases hf : Integrable f μ
  · exact integral_mono_ae hf hi ha
  · rw [integral_undef hf]
    exact integral_nonneg_of_ae h0

lemma nonneg (h : Paid μ f b) : 0 ≤ b := by
  obtain ⟨_, -, h0, -, he⟩ := h
  exact (integral_nonneg_of_ae h0).trans he

lemma integrable (h : Paid μ f b) (hm : AEMeasurable f μ) (h0 : ∀ x, 0 ≤ f x) :
    Integrable f μ := by
  obtain ⟨a, ha, -, hi, -⟩ := h
  exact hi.mono' hm.aestronglyMeasurable (ha.mono fun x hx =>
    (Real.norm_of_nonneg (h0 x)).trans_le hx)

lemma norm_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hc : 0 ≤ c) (h : Paid μ (fun x => ‖f x‖ * c) b) :
    ‖∫ x, f x ∂μ‖ * c ≤ b := by
  obtain ⟨a, ha, -, hi, he⟩ := h
  rw [mul_comm, ← Real.norm_of_nonneg hc, ← norm_smul, ← integral_smul]
  exact (norm_integral_le_of_norm_le hi (ha.mono fun _ hx => by
    rwa [norm_smul, Real.norm_of_nonneg hc, mul_comm])).trans he

lemma swap [SFinite μ] [SFinite ν] (h : Paid μ f b) (k : X → Y → ℝ) (h0 : ∀ x y, 0 ≤ k x y)
    (hm : AEMeasurable (Function.uncurry k) (μ.prod ν)) (hk : ∀ᵐ x ∂μ, Paid ν (k x) (f x)) :
    ∃ g, Paid ν g b ∧ ∀ᵐ y ∂ν, Paid μ (fun x => k x y) (g y) := by
  have hm := hm.aestronglyMeasurable
  have h' := h.mono (f := fun x => ∫ y, k x y ∂ν) (hk.mono fun _ hx => hx.integral)
  have hi : Integrable (Function.uncurry k) (μ.prod ν) := by
    rw [integrable_prod_iff hm]
    refine ⟨(hk.and hm.prodMk_left).mono (fun _ hx => hx.1.integrable hx.2.aemeasurable (h0 _)), ?_⟩
    simp only [Function.uncurry, Real.norm_of_nonneg (h0 _ _)]
    exact h'.integrable hm.integral_prod_right'.aemeasurable (fun x => integral_nonneg (h0 x))
  exact ⟨fun y => ∫ x, k x y ∂μ,
    of_integral hi.integral_prod_right (fun _ => integral_nonneg (fun _ => h0 _ _))
      ((integral_integral_swap hi).symm.trans_le h'.integral),
    hi.prod_left_ae.mono (fun _ hy => of_integral hy (fun _ => h0 _ _) le_rfl)⟩

end Paid

/-- Time measure on a prefix. -/
@[expose] def during (t : ℝ) : Measure ℝ := volume.restrict (Ioo 0 t)

instance (t : ℝ) : IsFiniteMeasure (during t) := by unfold during; infer_instance

lemma during_ae (t) : ∀ᵐ s ∂during t, s ∈ Ioo 0 t := ae_restrict_mem measurableSet_Ioo

lemma during_le (t) : during t ≤ volume := Measure.restrict_le_self

lemma during_mono : Monotone during :=
  fun _ _ h => Measure.restrict_mono (Ioo_subset_Ioo_right h) le_rfl

lemma integral_during {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (f : ℝ → E) :
    (∫ s, f s ∂during t) = ∫ s in (0 : ℝ)..t, f s := by
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
  rfl

/-- We'll estimate L⁸ norms against `x⁷` for such `x`. -/
structure Test (T : ℝ) (x : ℝ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ x t
  meas : AEMeasurable x (during T)
  paid : Paid (during T) (fun t => x t ^ 8) 1

/-!
## A two-sided bill

For amplitude `x` and lag `t > 0`, charge a power-law density that switches
regime where `x=t^(-q)`. The total charge scales like `x^(n+1)`. We use this
for both the heat estimate and the HLS estimate.
-/

@[expose] def bill (q : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  if 0 < t then t ^ (q - 1) * min (x ^ (n + 2)) ((t ^ (-q)) ^ 2 * x ^ n) else 0

lemma measurable_bill (q : ℝ) (n : ℕ) : Measurable (Function.uncurry (bill q n)) := by
  unfold Function.uncurry bill
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

variable {q x : ℝ} {n : ℕ}

lemma bill_nonneg (hx : 0 ≤ x) (t : ℝ) : 0 ≤ bill q n x t := by
  unfold bill
  split_ifs <;> positivity

lemma Paid.of_pos_mass {f : ℝ → ℝ} {b} (hb : 0 < b) (hf : ∀ t, 0 ≤ f t)
    (he : (∫ t, f t) = b) : Paid volume f b :=
  Paid.of_integral (by contrapose! hb; rw [← he, integral_undef hb]) hf he.le

lemma bill_paid (hq : 0 < q) (n : ℕ) (hx : 0 ≤ x) :
    Paid volume (bill q n x) (2 / q * x ^ (n + 1)) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_pow (by omega), mul_zero]
    refine Paid.zero.mono (.of_forall fun t => ?_)
    unfold bill
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (min_le_of_left_le (zero_pow (by omega)).le)
    · exact le_rfl
  let u := x⁻¹ ^ q⁻¹
  have hu : 0 < u := by unfold u; positivity
  have he : u ^ q = x⁻¹ := Real.rpow_inv_rpow (by positivity) hq.ne'
  have near : Paid volume ((Ioc 0 u).indicator (fun t => t ^ (q - 1))) (x⁻¹ / q) := by
    refine .of_pos_mass (by positivity) (indicator_nonneg
      (fun _ ht => Real.rpow_nonneg ht.1.le _)) ?_
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hu.le,
      integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', he, sub_zero]
  have far : Paid volume ((Ioi u).indicator (fun t => t ^ (-q - 1))) (x / q) := by
    refine .of_pos_mass (by positivity) (indicator_nonneg
      (fun _ ht => Real.rpow_nonneg (hu.trans ht).le _)) ?_
    rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by linarith) hu,
      sub_add_cancel, Real.rpow_neg hu.le, he, inv_inv, neg_div_neg_eq]
  have hm : 2 / q * x ^ (n + 1) = x ^ (n + 2) * (x⁻¹ / q) + x ^ n * (x / q) := by
    field_simp
    ring
  rw [hm]
  refine ((near.mul (by positivity)).add (far.mul (by positivity))).mono (.of_forall fun t => ?_)
  unfold bill
  rcases le_or_gt t 0 with ht | ht
  · simp [ht.not_gt, (ht.trans hu.le).not_gt]
  rw [ite_eq_left ht]
  rcases le_or_gt t u with htu | htu
  · simp only [ht, htu, not_lt.mpr htu, indicator, mem_Ioc, mem_Ioi, and_self,
      ↓reduceIte, mul_zero, add_zero]
    rw [mul_comm (x ^ _)]
    exact mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
  · simp only [htu, not_le.mpr htu, indicator, mem_Ioc, mem_Ioi, and_false,
      ↓reduceIte, mul_zero, zero_add]
    refine (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans_eq ?_
    rw [sq, ← mul_assoc, ← Real.rpow_add ht, ← Real.rpow_add ht, mul_comm]
    ring_nf

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

end

/-!
## Absorption in L⁸

Weight the scalar error, divide by a small allowance B, show the resulting
`x` never reaches L⁸ norm 1. Linear kernel: Young. Quadratic: HLS.
The HLS calculation is elementary (a pointwise splitting inequality
and Fubini). It also gives an endpoint estimate that will allow plain
L⁴-based Gronwall in the high norms.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

open Set _root_.MeasureTheory Filter
open Real (exp)

local notation "α" => (1 / 8 : ℝ)
local notation "p" => (-7 / 8 : ℝ)
local notation "γ" => (1 / 256 : ℝ)

/-- `w` (L⁴ norm of velocity error) controlled by injection `j` plus a Duhamel
term, on `[0,T]`. Time kernel `t^p`, linear rate `A`, quadratic rate `Q`.
We state this as a testing inequality to streamline integration. -/
public structure Subsolution (A Q I T : ℝ) (j w : ℝ → ℝ) : Prop where
  time : 0 ≤ T
  nonneg : ∀ t, 0 ≤ w t
  meas : AEMeasurable w (during T)
  bdd : ∃ D, ∀ t ∈ Icc 0 T, w t ≤ D
  seed_pos : ∀ t, 0 ≤ j t
  seed {t} : t ∈ Icc 0 T → ∀ {x}, Test t x → Paid (during t) (fun s => j s * x s ^ 7) I
  compare {t} : t ∈ Icc 0 T → ∀ {c b}, 0 ≤ c →
    Paid (during t) (fun s => ((t - s) ^ p * (A * w s + Q * w s ^ 2)) * c) b →
    w t * c ≤ j t * c + b

def kernel (A L : ℝ) (r : ℝ) :=
  A * (if 0 < r then r ^ p * exp (-(L * r)) else 0)

/-- After weighting by `exp(-Lt) / B`, linear (Young) and quadratic
(HLS) estimates use these charges (see `weighted_kernel`). -/
def toll (A L u r : ℝ) := u ^ 8 * kernel A L r + γ * bill α 7 u r

structure Rates (A Q L R T B : ℝ) : Prop where
  amplitude : 0 < A
  pos : 0 < L
  paid : Paid volume (kernel A L) (1 / 16)
  large : L * T ≤ R
  quadratic : 0 < Q
  small : Q * (B * exp R) ≤ γ

variable {A Q L R T B r u v : ℝ}

lemma measurable_toll (A L) : Measurable (Function.uncurry (toll A L)) := by
  have hk : Measurable (kernel A L) := by
    unfold kernel
    refine measurable_const.mul (.ite measurableSet_Ioi ?_ measurable_const)
    fun_prop
  exact ((measurable_fst.pow_const 8).mul (hk.comp measurable_snd)).add
    (measurable_const.mul (measurable_bill ..))

lemma kernel_nonneg (ha : 0 < A) (L r) : 0 ≤ kernel A L r := by
  unfold kernel; split_ifs <;> positivity

lemma toll_nonneg (ha : 0 < A) (L) (hu : 0 ≤ u) (r) : 0 ≤ toll A L u r :=
  add_nonneg (mul_nonneg (by positivity) (kernel_nonneg ha L r))
    (mul_nonneg (by positivity) (bill_nonneg hu _))

lemma Rates.toll_paid (h : Rates A Q L R T B) (hu : 0 ≤ u) :
    Paid volume (toll A L u) (α * u ^ 8) := by
  have hb := bill_paid (by norm_num : 0 < α) 7 hu
  rw [show α * u ^ 8 = u ^ 8 * (1 / 16) + γ * ((2 / α) * u ^ 8) by ring]
  exact (h.paid.mul (by positivity)).add (hb.mul (by positivity))

/-- The heart of the elementary HLS estimate. -/
lemma hls (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 < r) :
    r ^ p * (u ^ 2 * v ^ 7) ≤ bill α 7 (max u v) r + v ^ 8 * u ^ 8 := by
  have hs : 0 ≤ r ^ (-α) := by positivity
  by_cases h : r ^ (-α) ≤ u ∧ r ^ (-α) ≤ v
  · have he : r ^ p = (r ^ (-α)) ^ 7 := by rw [← Real.rpow_mul_natCast hr.le]; norm_num
    rw [he, pow_succ _ 6]
    refine le_add_of_nonneg_of_le (bill_nonneg (by positivity) _) ?_
    have hm := mul_le_mul (pow_le_pow_left₀ hs h.1 6) h.2 hs (by positivity)
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by ring)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [bill, ite_eq_left hr, show α - 1 = p by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₁ := le_max_left u v
  have h₂ := le_max_right u v
  apply le_min
  · rw [add_comm, pow_add]; gcongr
  · rcases le_total u (r ^ (-α)) with hu' | hu'
    · gcongr
    · have hv' := le_of_not_ge (fun hv' => h ⟨hu', hv'⟩)
      rw [show u ^ 2 * v ^ 7 = v ^ 2 * (u ^ 2 * v ^ 5) by ring, pow_add _ 2 5]
      gcongr

def weight (L B t : ℝ) := exp (-(L * t)) * B⁻¹

lemma weight_mul (L t) (hB : 0 < B) : (B * exp (L * t)) * weight L B t = 1 := by
  rw [weight, Real.exp_neg]; field_simp

lemma weighted_kernel (h : Rates A Q L R T B) (hB : 0 < B)
    {s t : ℝ} (hst : s < t) (ht : t ≤ T) (y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : weight L B s * y = u) :
    (t - s) ^ p * (A * y + Q * y ^ 2) * (weight L B t * v ^ 7) ≤
      toll A L (max u v) (t - s) + (γ * v ^ 8) * u ^ 8 := by
  have ha := h.amplitude
  have hq := h.quadratic
  have hl := h.pos
  have hr := sub_pos.mpr hst
  let e := exp (-(L * (t - s)))
  let D := B * exp (L * s)
  have hd : 0 ≤ D := by unfold D; positivity
  have hy : y = D * u := by rw [← he, ← mul_assoc, weight_mul L s hB, one_mul]
  have hy' : weight L B t * y = e * u := by
    rw [← he, weight, weight, show -(L * t) = -(L * (t - s)) + -(L * s) by ring, Real.exp_add]
    unfold e; ring
  have hγ : Q * D * e ≤ γ := by
    have he' : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    refine (mul_le_of_le_one_right (by positivity) he').trans (le_trans ?_ h.small)
    unfold D
    gcongr
    exact (mul_le_mul_of_nonneg_left (hst.le.trans ht) hl.le).trans h.large
  calc
    _ = (t - s) ^ p * (weight L B t * y) * (A + Q * y) * v ^ 7 := by ring
    _ = u * v ^ 7 * kernel A L (t - s) +
        (Q * D * e) * ((t - s) ^ p * (u ^ 2 * v ^ 7)) := by
      rw [hy', hy, kernel, ite_eq_left hr]
      unfold e; ring
    _ ≤ _ := by
      rw [toll, add_assoc, mul_assoc γ, ← mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (kernel_nonneg ha ..))
        (mul_le_mul hγ (hls hu hv hr) (by positivity) (by positivity))
      rw [pow_succ' (max u v)]
      exact mul_le_mul (le_max_left ..) (pow_le_pow_left₀ hv (le_max_right ..) _)
        (by positivity) (by positivity)

/-! ## Weighted test -/

variable {I t S : ℝ} {j w x : ℝ → ℝ}

structure Trial (A Q L R B I T : ℝ) (j w x : ℝ → ℝ) : Prop where
  rates : Rates A Q L R T B
  pos : 0 < B
  input : 2 * I < B
  sol : Subsolution A Q I T j w
  scaled : ∀ t, weight L B t * w t = x t

namespace Trial
variable (h : Trial A Q L R B I T j w x)
include h

lemma weight_pos (t) : 0 < weight L B t :=
  mul_pos (Real.exp_pos _) (inv_pos.mpr h.pos)

lemma weight_le (ht : 0 ≤ t) : weight L B t ≤ B⁻¹ :=
  mul_le_of_le_one_left (inv_pos.mpr h.pos).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h.rates.pos.le ht)))

lemma nonneg (t) : 0 ≤ x t :=
  (mul_nonneg (h.weight_pos t).le (h.sol.nonneg t)).trans_eq (h.scaled t)

lemma bdd : ∃ D, ∀ t ∈ Icc 0 T, x t ≤ D := by
  obtain ⟨_, hw⟩ := h.sol.bdd
  exact ⟨_, fun t ht => by
    rw [← h.scaled]
    exact mul_le_mul (h.weight_le ht.1) (hw _ ht) (h.sol.nonneg t) (inv_pos.mpr h.pos).le⟩

lemma point (ht : t ∈ Icc 0 T) (hx : Paid (during t) (fun s => x s ^ 8) 1)
    (hv : 0 ≤ v) {b}
    (hp : Paid (during t) (fun s => toll A L (max (x s) v) (t - s)) b) :
    x t * v ^ 7 ≤ B⁻¹ * (j t * v ^ 7) + (b + γ * v ^ 8) := by
  rw [← h.scaled, mul_comm (weight ..), mul_assoc]
  refine (h.sol.compare ht (mul_nonneg (h.weight_pos _).le (by positivity))
    (b := b + (γ * v ^ 8) * 1) ?_).trans ?_
  · refine (hp.add (hx.mul (by positivity))).mono ?_
    filter_upwards [during_ae t] with s hs
    exact weighted_kernel h.rates h.pos hs.2 ht.2 _ (h.nonneg _) hv (h.scaled s)
  · rw [mul_one, mul_left_comm (j t)]
    exact add_le_add (mul_le_mul_of_nonneg_right (h.weight_le ht.1)
      (mul_nonneg (h.sol.seed_pos t) (by positivity))) le_rfl

lemma row (hv : 0 ≤ v) (t) :
    Paid (during t) (fun s => toll A L v (t - s)) (α * v ^ 8) :=
  ((h.rates.toll_paid hv).comp (Measure.measurePreserving_sub_left volume t)).restrict
    (during_le t)

-- Test against x⁷ in the pointwise estimate; split the toll on the max
-- into two and integrate in different orders.
lemma drop (hS : S ∈ Icc 0 T) (hx : Test S x) :
    (∫ t, x t ^ 8 ∂during S) < 1 := by
  have hc t := toll_nonneg h.rates.amplitude L (hx.nonneg t)
  have ha : 0 ≤ α := by norm_num
  -- Abstract k here to avoid a costly defeq check involving uncurry.
  have hm {k : ℝ → ℝ → ℝ} (hk : Measurable (Function.uncurry k)) :
      AEMeasurable (Function.uncurry (fun s t => k (x s) (t - s))) ((during S).prod (during S)) :=
    hk.comp_aemeasurable (hx.meas.comp_fst.prodMk (measurable_snd.sub measurable_fst).aemeasurable)
  obtain ⟨g, hg, hcols⟩ := (hx.paid.mul ha).swap
    (fun s t => toll A L (x s) (t - s))
    (fun s _ => hc s _)
    (hm (measurable_toll A L))
    (.of_forall fun s =>
      ((h.rates.toll_paid (hx.nonneg s)).comp (measurePreserving_sub_right volume s)).restrict
        (during_le S))
  have hp := ((h.sol.seed hS hx).mul (inv_pos.mpr h.pos).le).add
    ((hg.add (hx.paid.mul ha)).add (hx.paid.mul (by norm_num : 0 ≤ γ)))
  refine ((hp.mono ?_).integral).trans_lt ?_
  · filter_upwards [during_ae S, hcols] with t ht ht'
    have hm := during_mono ht.2.le
    refine (pow_succ' (x t) 7).trans_le ?_
    refine h.point ⟨ht.1.le, ht.2.le.trans hS.2⟩ (hx.paid.restrict hm) (hx.nonneg t)
      (((ht'.restrict hm).add (h.row (hx.nonneg t) t)).mono (.of_forall fun s => ?_))
    dsimp only
    rcases max_choice (x s) (x t) with he | he
    · rw [he]; exact le_add_of_nonneg_right (hc t _)
    · rw [he]; exact le_add_of_nonneg_left (hc s _)
  · have : B⁻¹ * I < 1 / 2 := (inv_mul_lt_iff₀ h.pos).mpr (by linarith only [h.input])
    linarith only [this]

-- Thus the L⁸ mass can't reach 1.
lemma small : Paid (during T) (fun t => x t ^ 8) 1 := by
  have hm : AEMeasurable x (during T) := by
    have hc : Continuous (weight L B) := by unfold weight; fun_prop
    rw [← funext h.scaled]
    exact hc.aemeasurable.mul h.sol.meas
  let f := fun t => x t ^ 8
  have hn t : 0 ≤ f t := pow_nonneg (h.nonneg t) _
  have hi : Integrable f (during T) := by
    obtain ⟨D, hD⟩ := h.bdd
    refine (integrable_const (D ^ 8)).mono' (hm.pow_const 8).aestronglyMeasurable ?_
    filter_upwards [during_ae T] with t ht
    rw [Real.norm_of_nonneg (hn t)]
    exact pow_le_pow_left₀ (h.nonneg t) (hD t (Ioo_subset_Icc_self ht)) _
  have hc : ContinuousOn (fun s => ∫ t, f t ∂during s) (Icc 0 T) := by
    simp only [during, ← integral_Ioc_eq_integral_Ioo]
    apply intervalIntegral.continuousOn_primitive
    exact (integrableOn_Icc_iff_integrableOn_Ioo ..).mpr hi
  refine .of_integral hi hn ?_
  by_contra! he
  obtain ⟨s, hs, he'⟩ := intermediate_value_Icc h.sol.time hc
    ⟨by simp [during], he.le⟩
  have hlt := during_mono hs.2
  exact (h.drop hs ⟨h.nonneg, hm.mono_measure hlt,
    .of_integral (hi.mono_measure hlt) hn he'.le⟩).ne he'

-- Now we can also get sup control, from the same pointwise
-- estimate with `v = sup x`.
lemma sup {D} (hb : ∀ s ∈ Icc 0 T, j s ≤ D) (ht : t ∈ Icc 0 T) :
    x t ≤ 2 * (B⁻¹ * D) := by
  let M := sSup (x '' Icc 0 T)
  have hx : ∀ s ∈ Icc 0 T, x s ≤ M := by
    obtain ⟨_, hd⟩ := h.bdd
    exact fun s hs => le_csSup ⟨_, forall_mem_image.mpr hd⟩ (mem_image_of_mem _ hs)
  have hb0 : 0 ≤ B⁻¹ := (inv_pos.mpr h.pos).le
  have hD0 := mul_nonneg hb0 ((h.sol.seed_pos t).trans (hb t ht))
  refine (hx t ht).trans ?_
  rcases le_or_gt M 0 with hM | hM
  · linarith
  have bound : M ≤ B⁻¹ * D + (α + γ) * M := by
    refine csSup_le ⟨_, mem_image_of_mem x ht⟩ (forall_mem_image.mpr fun s hs => ?_)
    refine le_of_mul_le_mul_right ?_ (show 0 < M ^ 7 from by positivity)
    refine (h.point hs (h.small.restrict (during_mono hs.2)) hM.le
      ((h.row hM.le s).mono ?_)).trans ?_
    · filter_upwards [during_ae s] with r hr
      rw [max_eq_right (hx r ⟨hr.1.le, hr.2.le.trans hs.2⟩)]
    · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb s hs) hb0)
        (show 0 ≤ M ^ 7 from by positivity)]
  linarith only [hM, bound]

lemma recover (ht : t ∈ Icc 0 T) : w t ≤ exp R * B * x t := by
  have him := mul_le_mul_of_nonneg_left ht.2 h.rates.pos.le
  have him := him.trans h.rates.large
  have he : B * exp (L * t) * x t = w t := by
    rw [← h.scaled, ← mul_assoc, weight_mul _ _ h.pos, one_mul]
  rw [← he, mul_comm (exp R)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr him) h.pos.le) (h.nonneg _)

lemma paid : Paid (during T) (fun t => w t ^ 8) ((exp R * B) ^ 8) := by
  rw [← mul_one ((exp R * B) ^ 8)]
  refine (h.small.mul (by positivity)).mono ?_
  filter_upwards [during_ae T] with t ht
  rw [← mul_pow]
  exact pow_le_pow_left₀ (h.sol.nonneg t) (h.recover (Ioo_subset_Icc_self ht)) _

end Trial

/-- Uniform absorption on solution prefixes: spacetime control by the small
input cost, and sup control by an individual bound for the injection. -/
public lemma absorption (ha : 0 < A) (hq : 0 < Q) :
    ∃ ε > 0, ∃ C > 0, ∀ {d I T j w}, 0 < d → T ≤ d → I ∈ Ico (0 : ℝ) ε →
      Subsolution (A / d ^ α) Q I T j w →
      Paid (during T) (fun t => w t ^ 8) ((C * I) ^ 8) ∧
      ∀ {D}, (∀ t ∈ Icc 0 T, j t ≤ D) → ∀ t ∈ Icc 0 T, w t ≤ C * D := by
  let R := (16 * A * Real.Gamma α) ^ α⁻¹
  have hr : 0 < R := by unfold R; positivity
  let δ := γ / Q / exp R
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ / 2, by positivity, exp R * 2, by positivity, ?_⟩
  intro d I T j w hd hT hI hw
  let L := R / d
  have hl : 0 < L := by unfold L; positivity
  have ha' : 0 < A / d ^ α := by positivity
  have h (B) (hB : B ≤ δ) : Rates (A / d ^ α) Q L R T B := by
    have hmax : L * T ≤ R :=
      (mul_le_mul_of_nonneg_left hT hl.le).trans_eq (div_mul_cancel₀ _ hd.ne')
    refine ⟨ha', hl, ?_, hmax, hq, (le_div_iff₀' hq).mp ((le_div_iff₀ (by positivity)).mp hB)⟩
    refine .of_pos_mass (by norm_num) (kernel_nonneg ha' L) ?_
    change (∫ r, _ * (Ioi 0).indicator (fun r => r ^ p * exp (-(L * r))) r) = _
    rw [integral_const_mul, integral_indicator measurableSet_Ioi, show p = α - 1 by norm_num,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hl,
      one_div L, Real.inv_rpow hl.le]
    unfold L
    have he : R ^ α = 16 * A * Real.Gamma α := Real.rpow_inv_rpow (by positivity) (by norm_num)
    rw [Real.div_rpow hr.le hd.le, he]
    have : 0 < Real.Gamma α := by positivity
    field_simp
  have hlt : 2 * I < δ := by linarith only [hI.2]
  have trial {B} (hb : B ∈ Ioc (2 * I) δ) :
      Trial (A / d ^ α) Q L R B I T j w (fun t => weight L B t * w t) :=
    ⟨h B hb.2, by linarith only [hb.1, hI.1], hb.1, hw, fun _ => rfl⟩
  have tδ := trial ⟨hlt, le_rfl⟩
  constructor
  · have hn t := pow_nonneg (hw.nonneg t) 8
    refine .of_integral (tδ.paid.integrable (hw.meas.pow_const _) hn) hn ?_
    rw [mul_assoc]
    exact ContinuousWithinAt.closure_le (g := fun B => (exp R * B) ^ 8)
      (by rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hlt.le⟩)
      continuousWithinAt_const (by fun_prop) (fun _ h => (trial h).paid.integral)
  · intro D hD t ht
    refine (tδ.recover ht).trans ((mul_le_mul_of_nonneg_left (tδ.sup hD ht)
      (by positivity)).trans_eq ?_)
    field_simp

/-- Take the visit, by averaging. -/
public lemma Subsolution.visit {d D} (hd : 0 < d) (h : Subsolution A Q I (3 * d / 4) j w)
    (hD : 0 ≤ D) (hp : Paid (during (3 * d / 4)) (fun t => w t ^ 8) (D ^ 8)) :
    ∃ t ∈ Ioo (d / 2) (3 * d / 4), d ^ α * w t ≤ 2 * D := by
  let s := Ioo (d / 2) (3 * d / 4)
  have hm : volume.restrict s ≤ during (3 * d / 4) :=
    Measure.restrict_mono (Ioo_subset_Ioo_left (by positivity)) le_rfl
  have hi := hp.integrable (h.meas.pow_const _) (fun t => pow_nonneg (h.nonneg t) 8)
  have hsub : 3 * d / 4 - d / 2 = d / 4 := by ring
  obtain ⟨t, ht, he⟩ :=
    exists_le_setAverage (by simp [s, hsub, hd]) (by simp [s]) (hi.mono_measure hm)
  have hn := h.nonneg t
  refine ⟨t, ht, (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp ?_⟩
  have heq : (d ^ α) ^ 8 = d := by rw [← Real.rpow_mul_natCast hd.le]; norm_num
  rw [mul_pow, heq, mul_pow]
  refine (mul_le_mul_of_nonneg_left he hd.le).trans ?_
  have hv : d * ((volume.restrict s).real univ)⁻¹ = 4 := by
    simp [s, hsub, max_eq_left (by positivity : 0 ≤ d / 4)]; field_simp
  rw [average_eq, smul_eq_mul, ← mul_assoc, hv]
  exact (mul_le_mul_of_nonneg_left (hp.restrict hm).integral (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick
