module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Norm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.PowerLog

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

namespace Cut

/-! ### Lˢ and ℓˢ, strength of a cumulative error -/

variable {s p t C : ℝ}

lemma scale_pow {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ C) (hp : 0 ≤ p) (hle : p ≤ s) :
    x^s ≤ C^(s-p) * x^p := by
  have h := sub_nonneg.mpr hle
  calc x^s = x^(s-p) * x^p := by rw [← rpow_add_of_nonneg hx h hp, sub_add_cancel]
       _ ≤ _ := by gcongr

section

def scalar (s : ℝ) (f : ℝ → ℂ) (I : Set ℝ) :=
  (∫ x in I, ‖f x‖ ^ s) ^ (1/s)

variable {f g : ℝ → ℂ} {I : Set ℝ}

lemma scalar_nn : 0 ≤ scalar s f I := by unfold scalar; positivity

lemma scalar_pow (hs : 0 < s) :
    scalar s f I ^ s = ∫ x in I, ‖f x‖ ^ s := by
  unfold scalar; rw [one_div, rpow_inv_rpow (by positivity) hs.ne']

lemma scalar_lpNorm (hs : 0 < s) (hf : Measurable f) :
    scalar s f I = lpNorm f (.ofReal s) (volume.restrict I) := by
  unfold scalar
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le, one_div]

variable {a b : ℝ}

lemma scalar_add (hs : 1 ≤ s) (hf : Measurable f) (hg : Measurable g)
    (hc : ∀ x, ‖f x‖ ≤ C) :
    scalar s (fun x => f x + g x) (Ioc a b) ≤ scalar s f (Ioc a b) + scalar s g (Ioc a b) := by
  have h : 0 < s := by positivity
  change scalar s (f+g) _ ≤ _
  rw [scalar_lpNorm h (hf.add hg), scalar_lpNorm h hf, scalar_lpNorm h hg]
  exact lpNorm_add_le (.of_bound hf.aestronglyMeasurable _ (.of_forall hc))
    (by simpa using ENNReal.ofReal_le_ofReal hs)

lemma scalar_congr (he : ∀ᵐ x ∂(volume.restrict I), ‖f x‖ = ‖g x‖) :
    scalar s f I = scalar s g I := by
  unfold scalar
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

lemma scalar_mul (hs : 0 < s) (c : ℂ) :
    scalar s (fun x => c * f x) I = ‖c‖ * scalar s f I := by
  unfold scalar
  simp_rw [norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _), integral_const_mul]
  rw [mul_rpow (by positivity) (by positivity), one_div, rpow_rpow_inv (norm_nonneg _) hs.ne']

lemma scalar_bound (hs : 0 < s) (hC : 0 ≤ C)
    (hb : b-a ≤ 1) (hc : ∀ x ∈ Ioc a b, ‖f x‖ ≤ C) :
    scalar s f (Ioc a b) ≤ C := by
  apply (rpow_le_rpow_iff scalar_nn hC hs).mp
  rw [scalar_pow hs]
  calc
    _ ≤ ∫ _x in Ioc a b, C ^ s := integral_mono_of_nonneg
      (.of_forall fun _ => rpow_nonneg (norm_nonneg _) _) (integrable_const _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact rpow_le_rpow (norm_nonneg _) (hc _ hx) hs.le)
    _ ≤ _ := by
      rw [setIntegral_const, volume_real_Ioc, smul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (max_le hb zero_le_one)

lemma scalar_l2 (hs : 2 ≤ s) (hf : MemLp f 2 volume)
    (hc : ∀ x, ‖f x‖ ≤ C) :
    scalar s f I ^ s ≤ C^(s-2) * l2 f ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  rw [scalar_pow (by linarith), l2_sq, ← integral_const_mul]
  have hi := (l2_integrable hf).const_mul (C^(s-2))
  exact le_trans (integral_mono_of_nonneg
      (.of_forall fun _ => rpow_nonneg (norm_nonneg _) _) hi.integrableOn
      (.of_forall fun x => by simpa using scale_pow (norm_nonneg _) (hc x) (by norm_num) hs))
    (setIntegral_le_integral hi (.of_forall fun _ => mul_nonneg (by positivity) (sq_nonneg _)))

end

section

variable {ι : Type*} [Fintype ι] {u v : ι → ℂ}

def size (s : ℝ) (u : ι → ℂ) := (∑ i, ‖u i‖ ^ s) ^ (1/s)

lemma size_nn : 0 ≤ size s u := by unfold size; positivity

lemma size_pow (hs : 0 < s) : size s u ^ s = ∑ i, ‖u i‖ ^ s := by
  unfold size; rw [one_div, rpow_inv_rpow (by positivity) hs.ne']

lemma size_one : size 1 u = ∑ i, ‖u i‖ := by simp [size]
lemma size_two : size 2 u = √(∑ i, ‖u i‖^2) := by simp [size,sqrt_eq_rpow]
lemma size_sq : size 2 u ^ 2 = ∑ i, ‖u i‖ ^ 2 := by rw [size_two, sq_sqrt (by positivity)]

lemma size_congr (h : ∀ i, ‖u i‖ = ‖v i‖) : size s u = size s v := by
  unfold size; simp_rw [h]

lemma size_add (u v : ι → ℂ) (hs : 1 ≤ s) :
    size s (fun i => u i + v i) ≤ size s u + size s v := by
  unfold size
  refine le_trans ?_ (Lp_add_le_of_nonneg _ hs (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
  gcongr
  exact norm_add_le _ _

lemma size_sub (u v : ι → ℂ) (hs : 1 ≤ s) :
    size s (fun i => u i - v i) ≤ size s u + size s v :=
  (size_add u (fun i => -v i) hs).trans (by
    rw [size_congr (u := fun i => -v i) (fun i => norm_neg _)])

lemma size_mul (hs : 0 < s) (c : ℂ) :
    size s (fun i => c * u i) = ‖c‖ * size s u := by
  unfold size
  simp_rw [norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _), ← Finset.mul_sum]
  rw [mul_rpow (by positivity) (by positivity), one_div, rpow_rpow_inv (norm_nonneg _) hs.ne']

lemma size_sum {J : Type*} (g : J → ι → ℂ) (hs : 1 ≤ s) (j : Finset J) :
    size s (fun i => ∑ t ∈ j, g t i) ≤ ∑ t ∈ j, size s (g t) := by
  classical
  induction j using Finset.induction_on with
  | empty =>
    have h : 0 < s := by positivity
    simp [size, zero_rpow h.ne', zero_rpow (inv_pos.mpr h).ne']
  | @insert t j h ih =>
    simp_rw [Finset.sum_insert h]
    exact (size_add _ _ hs).trans (by gcongr)

lemma size_sup (hp : 0 < p) (hs : p ≤ s) (hu : ∀ i, ‖u i‖ ≤ C) :
    size s u ^ s ≤ C^(s-p) * size p u ^ p := by
  rw [size_pow hp, size_pow (hp.trans_le hs), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => scale_pow (norm_nonneg _) (hu i) hp.le hs

end

lemma size_uniform {k : ℕ} {u : Fin k → ℂ} (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ C) :
    size 2 u ≤ √k * C := by
  rw [size_two]
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt (by positivity)]
  exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hu i) 2).trans (by simp)

variable {Z β X W : ℝ}

structure Range (Z β : ℝ) : Prop where
  hz : 0 ≤ Z
  hb : 0 ≤ β
  hmax : β ≤ maxBeta Z

lemma Range.two_P (h : Range Z β) : 2 ≤ P Z := by unfold P; linarith [h.hz]
lemma Range.beta_one (h : Range Z β) : β ≤ 1 := (le_min_iff.mp h.hmax).2
lemma Range.two_U (h : Range Z β) : 2 ≤ U Z β := by
  unfold U P; linarith [(le_min_iff.mp h.hmax).1,h.hb]

lemma gamma_half (Z β s : ℝ) : gamma Z β s ≤ 1/2 := min_le_left ..

lemma budget_nn (Z β : ℝ) (hX : 0 ≤ X) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ oscBudget Z β X k := by
  unfold oscBudget; positivity

def inc {ι : Type*} (g : ℝ → ℂ) (a b : ι → ℝ) (i : ι) := g (b i) - g (a i)

lemma inc_add {ι : Type*} (g h : ℝ → ℂ) (a b : ι → ℝ) :
    inc (fun x => g x + h x) a b = fun i => inc g a b i + inc h a b i := by
  funext i; unfold inc; ring

structure Grid (k : ℕ) (a b : Fin k → ℝ) : Prop where
  pos : 0 < k
  order : ∀ i, a i ≤ b i
  cells : ∃ l r : Fin k → ℝ, Apart l r ∧ (∀ i, 1/(2*k) ≤ r i - l i) ∧
          (∀ i, a i ∈ Icc (l i) (r i)) ∧ (∀ i, b i ∈ Icc (l i) (r i))
  narrow : ∀ i, b i - a i ≤ 1/k

lemma Grid.apart {k : ℕ} {a b : Fin k → ℝ} (h : Grid k a b) : Apart a b := by
  obtain ⟨l,r,hlr,_,ha,hb⟩ := h.cells
  have hs (i) := Ioc_subset_Ioc (ha i).1 (hb i).2
  exact ⟨h.order, fun i j hij => (hlr.2 hij).mono (hs i) (hs j)⟩

/-- Estimates with the final savings, for an individual component of
a cumulative error in log coordinates. -/
structure Strength (Z β X : ℝ) (g : ℝ → ℂ) (W : ℝ) : Prop where
  meas : Measurable g
  point : ∀ x, ‖g x‖ ≤ W * X ^ (-1/U Z β) / 2
  moment : ∀ s : ℝ, 2 ≤ s → ∀ a b : ℝ, b-a ≤ 1 →
    scalar s g (Ioc a b) ≤ W * X ^ (-gamma Z β s)
  variation : ∀ k (a b : Fin k → ℝ), Apart a b →
    size (P Z) (inc g a b) ≤ W * X ^ (-1/P Z)
  osc : ∀ k (a b : Fin k → ℝ), Grid k a b →
    size 2 (inc g a b) ≤ √k * (W * oscBudget Z β X k)

variable {g h : ℝ → ℂ}

lemma Strength.mono (hg : Strength Z β X g W) (hX : 0 ≤ X) (hc : W ≤ C) :
    Strength Z β X g C where
  meas := hg.meas
  point x := (hg.point x).trans (by gcongr)
  moment s hs a b hab := (hg.moment s hs a b hab).trans (by gcongr)
  variation k a b ha := (hg.variation k a b ha).trans (by gcongr)
  osc k a b ha := (hg.osc k a b ha).trans (by gcongr; exact budget_nn _ _ hX (by positivity))

lemma Strength.add (hg : Strength Z β X g W) (hh : Strength Z β X h C) (hr : Range Z β) :
    Strength Z β X (fun x => g x + h x) (W+C) where
  meas := hg.meas.add hh.meas
  point x := by rw [add_mul, add_div]; exact (norm_add_le ..).trans (add_le_add (hg.point x) (hh.point x))
  moment s hs a b hab := by
    rw [add_mul]
    exact (scalar_add (by linarith) hg.meas hh.meas hg.point).trans
      (add_le_add (hg.moment s hs a b hab) (hh.moment s hs a b hab))
  variation k a b ha := by
    rw [add_mul, inc_add]
    exact (size_add _ _ (by linarith [hr.two_P])).trans
      (add_le_add (hg.variation k a b ha) (hh.variation k a b ha))
  osc k a b ha := by
    rw [add_mul, mul_add, inc_add]
    exact (size_add _ _ (by norm_num)).trans
      (add_le_add (hg.osc k a b ha) (hh.osc k a b ha))

open scoped ComplexConjugate

lemma Strength.conjugate (hg : Strength Z β X g W) :
    Strength Z β X (fun x => conj (g x)) W := by
  have e (k) (a b : Fin k → ℝ) (i) :
      ‖inc (fun x => conj (g x)) a b i‖ = ‖inc g a b i‖ := by
    unfold inc; rw [← map_sub, Complex.norm_conj]
  refine ⟨?_,fun x => ?_,fun s hs a b hab => ?_,fun k a b ha => ?_,fun k a b ha => ?_⟩
  · exact Complex.continuous_conj.measurable.comp hg.meas
  · rw [Complex.norm_conj]; exact hg.point x
  · exact le_trans (scalar_congr (.of_forall fun x => Complex.norm_conj (g x))).le
      (hg.moment s hs a b hab)
  · rw [size_congr (e k a b)]; exact hg.variation k a b ha
  · rw [size_congr (e k a b)]; exact hg.osc k a b ha

def Total (g : ℝ → ℂ) (W : ℝ) : Prop :=
  ∀ k (a b : Fin k → ℝ), Apart a b → ∑ i, ‖inc g a b i‖ ≤ W

lemma Total.mono (h : Total g W) (hc : W ≤ C) : Total g C :=
  fun k a b ha => (h k a b ha).trans hc

lemma Total.sub (hg : Total g W) (hh : Total h C) : Total (fun x => g x - h x) (W+C) := by
  intro k a b ha
  refine le_trans ?_ (add_le_add (hg k a b ha) (hh k a b ha))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold inc
  rw [sub_sub_sub_comm]
  exact norm_sub_le ..

lemma inc_le {ι : Type*} {a b : ι → ℝ} (hc : ∀ x, ‖g x‖ ≤ C/2) (i : ι) :
    ‖inc g a b i‖ ≤ C := by
  unfold inc
  exact (norm_sub_le ..).trans (by linarith [hc (a i),hc (b i)])

lemma trivial_exp (hX : 1 ≤ X) (hW : 0 ≤ W) (hs : -1 ≤ s) : W/X ≤ W * X ^ s := by
  rw [div_eq_mul_inv, ← rpow_neg_one]
  gcongr

lemma residue (hr : Range Z β) (hX : 1 ≤ X) (hW : 0 < W)
    (hm : Measurable g) (hc : ∀ x, ‖g x‖ ≤ W/X/2) (ht : Total g W) :
    Strength Z β X g W := by
  have hu := hr.two_U
  have hp := hr.two_P
  have hp0 : 0 < P Z := by linarith
  have hx : 0 < X := by positivity
  refine ⟨hm,fun x => ?_,fun s hs a b hab => ?_,fun k a b ha => ?_,fun k a b _ => ?_⟩
  · apply (hc x).trans
    gcongr
    exact trivial_exp hX hW.le ((le_div_iff₀ (by linarith)).mpr (by linarith))
  · refine (scalar_bound (by linarith) (by positivity) hab (fun x _ => hc x)).trans ?_
    exact (half_le_self (by positivity)).trans
      (trivial_exp hX hW.le (by linarith [gamma_half Z β s]))
  · apply (rpow_le_rpow_iff size_nn (by positivity) hp0).mp
    refine (size_sup zero_lt_one (by linarith) (inc_le hc)).trans ?_
    rw [rpow_one,size_one]
    apply (mul_le_mul_of_nonneg_left (ht k a b ha) (by positivity)).trans
    rw [mul_rpow hW.le (by positivity), ← rpow_mul hx.le, div_mul_cancel₀ _ hp0.ne',
      rpow_neg_one, div_rpow hW.le hx.le, div_mul_eq_mul_div,
      rpow_sub_one hW.ne', div_mul_cancel₀ _ hW.ne', ← div_eq_mul_inv]
    gcongr
    simpa using rpow_le_rpow_of_exponent_le hX (show 1 ≤ P Z - 1 by linarith)
  · refine (size_uniform (by positivity) (inc_le hc)).trans ?_
    gcongr
    apply (trivial_exp (s := -1 / (P Z - 1)) hX hW.le
      ((le_div_iff₀ (by linarith)).mpr (by linarith))).trans
    gcongr
    unfold oscBudget
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))

open scoped BSD.H.Restrict

private lemma size_interp {ι : Type*} [Fintype ι] {u : ι → ℂ}
    (hW : 0 < W) (hC : 0 < C) (hs : 0 < s) (hp : 0 < p)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : s = 1-t + p*t)
    (h₁ : ∑ i, ‖u i‖ ≤ W) (h₂ : size p u ≤ C) :
    size s u ^ s ≤ W^(1-t) * (C^p)^t := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr ht'
  rw [size_pow hs, ← div_le_one (by positivity), Finset.sum_div]
  calc
    _ ≤ ∑ i, ((1-t) * (‖u i‖ / W) + t * (‖u i‖^p / C^p)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine le_trans ?_ (geom_mean_le_arith_mean2_weighted h ht
        (by positivity) (by positivity) (by ring))
      rw [div_rpow (by positivity) hW.le, div_rpow (by positivity) (by positivity),
        div_mul_div_comm, ← rpow_mul (norm_nonneg _), he,
        rpow_add_of_nonneg (norm_nonneg _) h (by positivity)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, ← Finset.sum_div, ← size_pow hp]
      calc
        _ ≤ (1-t) * 1 + t * 1 := by
          gcongr ?_ * ?_ + ?_ * ?_
          · exact (div_le_one hW).mpr h₁
          · exact (div_le_one (by positivity)).mpr (rpow_le_rpow size_nn h₂ hp.le)
        _ = 1 := by ring

lemma Strength.all_variation (hg : Strength Z β X g W) (htot : Total g W)
    (hr : Range Z β) (hX : 1 ≤ X) (hW : 0 < W) (hs : 1 ≤ s)
    (k : ℕ) (a b : Fin k → ℝ) (ha : Apart a b) :
    size s (inc g a b) ≤ W * X^(-delta Z β s) := by
  have hp := hr.two_P
  have hp1 : 0 < P Z - 1 := by linarith
  have hp0 : 0 < P Z := by linarith
  have hv := hg.variation k a b ha
  apply (rpow_le_rpow_iff size_nn (by positivity) (show 0 < s by positivity)).mp
  rcases le_total s (P Z) with h|h
  · refine (size_interp hW (by positivity) (by positivity) hp0
      (div_nonneg (sub_nonneg.mpr hs) hp1.le)
      ((div_le_one hp1).mpr (by linarith)) (by field_simp; ring)
      (htot k a b ha) hv).trans ?_
    calc
      _ = (W * X^(-((1-1/s)/(P Z - 1))))^s := by powerlog; field_simp; ring
      _ ≤ _ := by gcongr; exact min_le_right ..
  · apply (size_sup hp0 h (inc_le hg.point)).trans
    apply (mul_le_mul_of_nonneg_left (rpow_le_rpow size_nn hv hp0.le)
      (by positivity)).trans
    calc
      _ = (W * X^(-((1-β/s) / U Z β)))^s := by
        powerlog
        have hu : 0 < U Z β := by linarith [hr.two_U]
        field_simp; unfold U; ring
      _ ≤ _ := by gcongr; exact min_le_left ..

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
