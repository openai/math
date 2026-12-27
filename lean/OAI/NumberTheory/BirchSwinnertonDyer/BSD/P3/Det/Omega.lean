module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Nuclear


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open CategoryTheory Filter Real
open scoped ENNReal Topology
open BSD.P3.Vol

noncomputable section

namespace Radius

-- Fourth root, for finiteness and growth estimates.

def root (x : ℝ) := √(√x)

lemma root_nonneg (x : ℝ) : 0 ≤ root x := sqrt_nonneg _
lemma root_pos {x : ℝ} (h : 0 < x) : 0 < root x := sqrt_pos.mpr (sqrt_pos.mpr h)
lemma root_mono : Monotone root := fun _ _ h => sqrt_le_sqrt (sqrt_le_sqrt h)

lemma root_mul {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : root (x*y) = root x * root y := by
  simp [root, sqrt_mul hx, sqrt_mul (sqrt_nonneg _)]

lemma root_sq (x : ℝ) : root x ^ 2 = √x := sq_sqrt (sqrt_nonneg _)

@[simp] lemma root_one : root 1 = 1 := by simp [root]

lemma root_exp (x : ℝ) : root (exp x) = exp (x / 4) := by
  unfold root
  rw [← exp_half, ← exp_half]
  ring_nf

lemma tendsto_root : Tendsto root atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_sqrt_atTop

lemma root_sixteen : root 16 = 2 := by
  unfold root
  rw [show (16:ℝ) = 4^2 by norm_num, sqrt_sq (by norm_num)]
  rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]

end Radius
open Radius

/-- Sum on dyadic multiplicative scales `x = 2 ^ n`, weighted by `1 / √x`. -/
def dyadicSum (a : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((√2)⁻¹ ^ n) * a (2 ^ n)

theorem dyadicSum_mono {a b : ℝ → ℝ≥0∞} (h : ∀ x, 1 ≤ x → a x ≤ b x) :
    dyadicSum a ≤ dyadicSum b :=
  ENNReal.tsum_le_tsum (fun _ => mul_le_mul_right (h _ (one_le_pow₀ (by norm_num))) _)

theorem dyadicSum_congr {a b : ℝ → ℝ≥0∞} (h : ∀ x, 1 ≤ x → a x = b x) :
    dyadicSum a = dyadicSum b :=
  tsum_congr (fun _ => congrArg (_ * ·) (h _ (one_le_pow₀ (by norm_num))))

theorem dyadicSum_add (a b : ℝ → ℝ≥0∞) :
    dyadicSum (fun x => a x + b x) = dyadicSum a + dyadicSum b := by
  simp [dyadicSum, mul_add, ENNReal.tsum_add]

theorem dyadicSum_tsum {ι : Type*} (a : ι → ℝ → ℝ≥0∞) :
    dyadicSum (fun x => ∑' i, a i x) = ∑' i, dyadicSum (a i) := by
  simp only [dyadicSum, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]

theorem dyadicSum_split (a : ℝ → ℝ≥0∞) :
    dyadicSum a = a 1 + ENNReal.ofReal ((√2)⁻¹) * dyadicSum (fun x => a (2 * x)) := by
  unfold dyadicSum
  rw [tsum_eq_zero_add' ENNReal.summable, ← ENNReal.tsum_mul_left]
  simp [pow_succ', ENNReal.ofReal_mul (show 0 ≤ (√2)⁻¹ by positivity), mul_assoc]

theorem dyadicSum_shift (a : ℝ → ℝ≥0∞) :
    dyadicSum (fun x => a (2 * x)) ≤ ENNReal.ofReal (√2) * dyadicSum a := by
  rw [dyadicSum_split a, mul_add, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]
  exact le_add_self

theorem le_dyadicSum (a : ℝ → ℝ≥0∞) : a 1 ≤ dyadicSum a := by
  rw [dyadicSum_split]
  exact le_self_add

private theorem geometric_bound {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 1 ≤ b * (1 - a)) :
    (∑' n : ℕ, ENNReal.ofReal (a ^ n)) ≤ ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_of_lt_one ha ha'), tsum_geometric_of_lt_one ha ha', ← one_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by linarith)).mpr hb)

private theorem invsqrt2 : (√2)⁻¹ ≤ (5 : ℝ) / 7 := by
  rw [← one_div, div_le_iff₀ (by positivity)]
  have : 7/5 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

theorem dyadicSum_const_le (c : ℝ≥0∞) : dyadicSum (fun _ => c) ≤ 4 * c := by
  rw [dyadicSum, ENNReal.tsum_mul_right]
  gcongr
  simpa using geometric_bound (b := 4) (a := (√2)⁻¹) (by positivity)
    (by linarith [invsqrt2]) (by linarith [invsqrt2])

private theorem root_two : root 2 ≤ 6 / 5 :=
  (sqrt_le_left (by norm_num)).mpr ((sqrt_le_left (by norm_num)).mpr (by norm_num))

private theorem root_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : root (x ^ n) = root x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', root_mul hx, ih, pow_succ']

theorem dyadicSum_growth_le {a : ℝ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ x, 1 ≤ x → a x ≤ ENNReal.ofReal (root x) * c) :
    dyadicSum a ≤ 7 * c := by
  refine le_trans (dyadicSum_mono h) ?_
  unfold dyadicSum
  simp only [root_pow (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg (by positivity : 0 ≤ (√2)⁻¹) _),
    ← mul_pow, ENNReal.tsum_mul_right]
  gcongr
  have hb : (√2)⁻¹ * root 2 ≤ 5 / 7 * (6 / 5) :=
    mul_le_mul invsqrt2 root_two (root_nonneg _) (by positivity)
  simpa using geometric_bound (b := 7)
    (mul_nonneg (by positivity : 0 ≤ (√2)⁻¹) (root_nonneg 2)) (by linarith) (by linarith)

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [CostCat C]
  {X Y Z : C}

def omegaCost (f : X ⟶ Y) (t : ℝ) : ℝ≥0∞ :=
  dyadicSum (fun x => ocost f (-(t + log x)))

theorem omegaCost_mono (f : X ⟶ Y) : Monotone (omegaCost f) := fun _ _ h =>
  dyadicSum_mono (fun _ _ => ocost_mono _ (by linarith))

theorem ocost_le_omegaCost (f : X ⟶ Y) (t : ℝ) : ocost f (-t) ≤ omegaCost f t := by
  simpa [omegaCost] using le_dyadicSum (fun x => ocost f (-(t + log x)))

@[simp] theorem omegaCost_neg (f : X ⟶ Y) (t : ℝ) : omegaCost (-f) t = omegaCost f t := by
  simp [omegaCost]

theorem omegaCost_double (f : X ⟶ Y) (t : ℝ) :
    omegaCost f (t + log 2) ≤ ENNReal.ofReal (√2) * omegaCost f t := by
  unfold omegaCost
  refine le_of_eq_of_le (dyadicSum_congr ?_) (dyadicSum_shift _)
  intro x hx
  rw [log_mul (by norm_num) (by linarith), add_assoc]

theorem omegaCost_pow (f : X ⟶ Y) (t : ℝ) (n : ℕ) :
    omegaCost f (t + log (2 ^ n)) ≤ ENNReal.ofReal (√(2 ^ n)) * omegaCost f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, log_mul (by positivity) (by positivity), ← add_assoc]
    refine le_trans (omegaCost_double _ _) (le_trans (mul_le_mul_right ih _) ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (√2),
      sqrt_mul (by positivity)]

theorem omegaCost_shift (f : X ⟶ Y) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    omegaCost f (t + s) ≤ ENNReal.ofReal (√(2 * exp s)) * omegaCost f t := by
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (one_le_exp hs) (by norm_num : (1 : ℝ) < 2)
  calc
    _ ≤ omegaCost f (t + log (2 ^ (n+1))) :=
      omegaCost_mono _ (by gcongr; exact (le_log_iff_exp_le (by positivity)).mpr hn'.le)
    _ ≤ _ := omegaCost_pow _ _ _
    _ ≤ _ := by rw [pow_succ']; gcongr

theorem omegaCost_sixteen (f : X ⟶ Y) (t : ℝ) :
    omegaCost f (t + log 16) ≤ 4 * omegaCost f t := by
  have h := omegaCost_pow f t 4
  rw [show (2 : ℝ)^4 = 16 by norm_num,
    show √16 = 4 by rw [show (16 : ℝ) = 4^2 by norm_num, sqrt_sq (by norm_num)]] at h
  simpa using h

theorem omegaCost_add (f g : X ⟶ Y) (t : ℝ) :
    omegaCost (f + g) t ≤ 2 * (omegaCost f t + omegaCost g t) := by
  calc
    _ ≤ omegaCost f (t + log 2) + omegaCost g (t + log 2) := by
      unfold omegaCost
      rw [← dyadicSum_add]
      refine dyadicSum_mono (fun x _ => ocost_add _ _ ?_)
      rw [← two_mul, show -(t + log 2 + log x) = -(t + log x) - log 2 by ring,
        exp_sub, exp_log (by norm_num)]
      linarith
    _ ≤ _ := add_le_add (omegaCost_double ..) (omegaCost_double ..)
    _ ≤ _ := by
      rw [← mul_add]; gcongr
      simp

theorem omegaCost_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) (t v : ℝ) :
    omegaCost (f ≫ g) t ≤ omegaCost f (t + v) + 4 * ocost g v := by
  refine le_trans ?_ (add_le_add le_rfl (dyadicSum_const_le _))
  unfold omegaCost
  rw [← dyadicSum_add]
  refine dyadicSum_mono (fun x _ => ?_)
  rw [show -(t + log x) = -(t + v + log x) + v by ring]
  exact ocost_comp ..

theorem omegaCost_le_massCost (f : X ⟶ Y) (t : ℝ) :
    omegaCost f t ≤ 7 * massCost f t := by
  refine dyadicSum_growth_le (fun x hx => ?_)
  convert massCost_le_iff.mp (le_refl (massCost f t)) (log x) (log_nonneg hx) using 1
  rw [← root_exp, exp_log (by linarith)]

theorem Nuclear.omegaCost_ne_top {f : X ⟶ Y} (hf : Nuclear f) (t : ℝ) :
    omegaCost f t ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (hf.massCost_ne_top t)) (omegaCost_le_massCost ..)

variable {ι : Type*} {F : ι → (X ⟶ Y)} {l : Filter ι}

private theorem squeeze_mul_zero {f g : ι → ℝ≥0∞} (h : Tendsto g l (𝓝 0)) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hfg : ∀ i, f i ≤ c * g i) :
    Tendsto f l (𝓝 0) := by
  have ht : Tendsto (fun i => c * g i) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hc)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hfg

theorem tendsto_omegaCost_of_massCost
    (h : Tendsto (fun i => massCost (F i) 0) l (𝓝 0)) :
    Tendsto (fun i => omegaCost (F i) 0) l (𝓝 0) :=
  squeeze_mul_zero h (by simp) (fun _ => omegaCost_le_massCost ..)

theorem tendsto_omegaCost_of_zero
    (h : Tendsto (fun i => omegaCost (F i) 0) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => omegaCost (F i) t) l (𝓝 0) :=
  squeeze_mul_zero h ENNReal.ofReal_ne_top (fun _ =>
    (omegaCost_mono _ (show t ≤ 0 + max t 0 by simp)).trans
      (omegaCost_shift _ _ (le_max_right ..)))

theorem tendsto_ocost_of_omegaCost
    (h : Tendsto (fun i => omegaCost (F i) 0) l (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => ocost (F i) t) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_omegaCost_of_zero h (-t)) (fun _ => zero_le) (fun i => by
      simpa using ocost_le_omegaCost (F i) (-t))

theorem Nuclear.tendsto_omegaCost {f : X ⟶ Y} (hf : Nuclear f) :
    Tendsto (omegaCost f) atBot (𝓝 0) := by
  let r := ENNReal.ofReal ((√2)⁻¹)
  let c := ⨅ t, omegaCost f t
  have hr : r < 1 := ENNReal.ofReal_lt_one.mpr (by linarith [invsqrt2])
  have hc : c ≠ ⊤ :=
    ne_top_of_le_ne_top (hf.omegaCost_ne_top 0) (iInf_le _ 0)
  have h := tendsto_atBot_iInf (omegaCost_mono f)
  have eq : c = 0 + r * c := by
    have hw := h.comp (tendsto_atBot_add_const_right atBot (log 2) tendsto_id)
    refine tendsto_nhds_unique h (Tendsto.congr' ?_
      (((ocost_tendsto f).comp tendsto_neg_atBot_atTop).add
        (ENNReal.Tendsto.const_mul hw (Or.inr ENNReal.ofReal_ne_top))))
    refine Eventually.of_forall (fun t => Eq.symm ?_)
    change omegaCost f t = ocost f (-t) + r * omegaCost f (t + log 2)
    unfold omegaCost
    rw [dyadicSum_split, log_one, add_zero]
    refine congrArg (fun u => _ + r * u) (dyadicSum_congr (fun x hx => ?_))
    rw [log_mul (by norm_num) (by linarith), add_assoc]
  have hz : c = 0 := by
    by_contra hn
    have : r * c < c := by simpa using ENNReal.mul_lt_mul_left hn hc hr
    exact this.ne' (by simpa using eq)
  rwa [← hz]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
