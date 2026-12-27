module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Net


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open ProbabilityTheory
open scoped ComplexConjugate RealInnerProductSpace

namespace Duo

variable {J : Type} [Fintype J] [DecidableEq J]


private lemma axis_small (i : J) : ∑ j, |axis i j| ≤ 1 := by
  simp [axis, PiLp.single_apply, apply_ite abs]

private lemma cross {M : Matrix J J ℝ} (hm : M.PosSemidef) (i j : J) :
    ∫ x, x i * x j ∂multivariateGaussian 0 M = M i j := by
  have zero (k : J) : ∫ x, x k ∂multivariateGaussian 0 M = (0:ℝ) := by
    rw [← EuclideanSpace.coe_proj,
      ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id]
    simp
  simpa [covariance, zero] using covariance_eval_multivariateGaussian (μ := 0) hm i j

private lemma fourth {M : Matrix J J ℝ} (hm : M.PosSemidef) (i : J) :
    ∫ x, x i ^ 4 ∂multivariateGaussian 0 M = 3 * M i i ^ 2 := by
  convert moment hm 2 (axis i) using 1 <;> norm_num [axis_inner,axis_var,pairs]

variable {I : Type} [Fintype I] (P : Profile) (X : I → Voice)
variable (q : Pitch) (u : ℝ)
abbrev signal (a : I → ℂ) := Z P q (mix X a) u

structure Matches (A T H ε : ℝ) : Prop where
  moments {a b : I → ℂ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
    |(∫ y, (signal P X q u a y).re * (signal P X q u b y).re ∂ordinates T H) -
      (pairing X a b).re / 2 * (u/q.L)| ≤ ε ∧
    |(∫ y, (signal P X q u a y).re ^ 4 ∂ordinates T H) -
      3 * ((pairing X a a).re / 2 * (u/q.L)) ^ 2| ≤ ε

theorem matches_at (A θ : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧
      ∀ T : ℝ, 0 < T → ∀ q : Pitch, q.Valid → q.L = lengthAt θ 1 T →
      ∀ u ∈ q.range, Matches P X q u A T (T^θ) (K * Real.exp (-c*q.D)) := by
  have g := gaussian.realized P I X
  obtain ⟨c,K,hc,hK,r⟩ := g.mixed 4 A
  refine ⟨c,K,hc,hK,fun T hT q hq hl u hu => ⟨?_⟩⟩
  intro a b ha hb
  let v : Bool → I → ℂ := fun i => if i then a else b
  have bound : ∀ j i, ‖v j i‖ ≤ A := by
    intro j i
    refine (norm_le_pi_norm _ _).trans ?_
    cases j
    · exact hb
    · exact ha
  have len : Real.exp (5 * (4:ℕ) * q.L) = T ^ θ := by
    rw [hl]
    exact length_order Nat.one_pos hT
  have val : ∀ _ : Bool, u ∈ q.range := fun _ => hu
  have pos := g.positive_shift Bool v q hq _ val
  have repr (i j) : S P X v q (fun _ => u) i j =
      (pairing X (v i) (v j)).re / 2 * (u/q.L) := by
    simp [S,G,overlap_diag P hq]
  specialize r q hq T _ len.le Bool v bound _ val
  have err (n : ℕ) : K * 1^n * Real.exp (-c*q.L) ≤ K * Real.exp (-c*q.D) := by
    rw [one_pow,mul_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hq.D_le (neg_nonpos.mpr hc.le))) hK
  constructor
  · have s := (r 2 (by decide) 1 le_rfl
      (fun i => axis (![true,false] i)) (fun _ => axis_small _)).trans (err _)
    simp only [monomial,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      axis_inner,cross pos,repr] at s
    exact s
  · have s := (r 4 le_rfl 1 le_rfl
      (fun _ => axis true) (fun _ => axis_small _)).trans (err _)
    simp only [monomial,axis_inner,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,fourth pos,repr] at s
    exact s

def product (a b : I → ℂ) (y : ℝ) :=
  (q.L/u : ℝ) * (signal P X q u a y * conj (signal P X q u b y))

variable {P X q u} {A T H ε : ℝ} {a b : I → ℂ}

private lemma continuous_product (hq : q.Valid) (hu : u ∈ q.range) :
    Continuous (product P X q u a b) :=
  continuous_const.mul ((Z_continuous _ _ _ _ hq hu).mul (Z_continuous _ _ _ _ hq hu).star)

private lemma turn (ha : ‖a‖ ≤ A) : ‖(-Complex.I) • a‖ ≤ A := by
  simpa [norm_smul] using ha

private lemma turned (hq : q.Valid) (hu : u ∈ q.range) (y : ℝ) :
    (signal P X q u ((-Complex.I) • a) y).re = (signal P X q u a y).im := by
  simp [signal,Z_smul P X hq hu,-neg_smul]

private lemma turned_pair :
    pairing X ((-Complex.I) • a) ((-Complex.I) • b) = pairing X a b := by
  rw [pairing_smul]; simp

private lemma Matches.real_part (m : Matches P X q u A T H ε) (hq : q.Valid)
    (hu : u ∈ q.range) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
    |((∫ y, product P X q u a b y ∂ordinates T H) - pairing X a b).re| ≤ 2 * ε := by
  have c : Continuous (signal P X q u a) := Z_continuous _ _ _ _ hq hu
  have d : Continuous (signal P X q u b) := Z_continuous _ _ _ _ hq hu
  have g := (m.moments (turn ha) (turn hb)).1
  simp only [turned hq hu,turned_pair] at g
  have l := hq.L_pos
  have up := l.trans_le hu.1
  have aux {x y z : ℝ} (hx : |x - z/2 * (u/q.L)| ≤ ε) (hy : |y - z/2 * (u/q.L)| ≤ ε) :
      |q.L/u * (x+y) - z| ≤ 2*ε := by
    rw [show q.L/u * (x+y) - z = q.L/u * ((x-z/2*(u/q.L)) + (y-z/2*(u/q.L))) by
          field_simp; ring,abs_mul, abs_of_pos (div_pos l up)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one up).mpr hu.1)).trans
      ((abs_add_le ..).trans ((add_le_add hx hy).trans (two_mul ε).symm.le))
  rw [Complex.sub_re, ← RCLike.re_to_complex,
    ← integral_re (int_ord (continuous_product hq hu))]
  simp only [product,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im, zero_mul,sub_zero,mul_neg,sub_neg_eq_add,integral_const_mul]
  rw [integral_add]
  · exact aux (m.moments ha hb).1 g
  · exact int_ord (by fun_prop)
  · exact int_ord (by fun_prop)

theorem Matches.second (m : Matches P X q u A T H ε) (hq : q.Valid)
    (hu : u ∈ q.range) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
    ‖(∫ y, product P X q u a b y ∂ordinates T H) - pairing X a b‖ ≤ 4 * ε := by
  rw [show 4*ε = 2*ε+2*ε by ring]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (m.real_part hq hu ha hb) ?_)
  have g := m.real_part hq hu (turn ha) hb
  have f : pairing X ((-Complex.I) • a) b = -Complex.I * pairing X a b := by
    simpa using pairing_smul X a b (-Complex.I) 1
  have s (y) : product P X q u ((-Complex.I) • a) b y =
      -Complex.I * product P X q u a b y := by
    unfold product signal
    rw [Z_smul P X hq hu]
    ring
  simp only [s,f,integral_const_mul, ← mul_sub] at g
  simpa using g

def fourthCost (X : I → Voice) (a : I → ℂ) (ε : ℝ) := 4 * (ε + 3 * (pairing X a a).re ^ 2)


theorem Matches.fourth_cost (m : Matches P X q u A T H ε) (hq : q.Valid)
    (hu : u ∈ q.range) (ha : ‖a‖ ≤ A) {C} (hC : ε ≤ C) :
    ∫ y, ‖signal P X q u a y‖ ^ 4 ∂ordinates T H ≤ fourthCost X a C := by
  have c : Continuous (signal P X q u a) := Z_continuous _ _ _ _ hq hu
  have s (z : ℂ) : ‖z‖ ^ 4 ≤ 2 * (z.re^4 + z.im^4) := by
    rw [show (4:ℕ)=2*2 by decide] -- also RHS
    simp only [pow_mul,Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re^2 - z.im^2)]
  refine (integral_mono (int_ord (c.norm.pow 4)) ?_ (fun y => s _)).trans ?_
  · exact int_ord (by fun_prop)
  rw [integral_const_mul,integral_add]
  swap; · exact int_ord (by fun_prop)
  swap; · exact int_ord (by fun_prop)
  have g := (abs_le.mp (m.moments (turn ha) (turn ha)).2).2
  simp only [turned hq hu,turned_pair] at g
  have t : (u/q.L)^2 ≤ (2:ℝ)^2 := by
    refine pow_le_pow_left₀ (div_nonneg (hq.L_pos.le.trans hu.1) hq.L_pos.le)
      ((div_le_iff₀ hq.L_pos).mpr hu.2) _
  unfold fourthCost
  linarith only [hC,g,(abs_le.mp (m.moments ha ha).2).2,
    mul_le_mul_of_nonneg_left t (sq_nonneg (pairing X a a).re)]


/-! ### Paying for the cap -/

variable {r : ℝ}

theorem clip_eq {z : ℂ} (hz : ‖z‖ ≤ r) : clip r z = z := ite_eq_left hz

private lemma scaled {z : ℂ} (hz : r < ‖z‖) :
    clip r z = (r/‖z‖) • z := ite_eq_right hz.not_ge

private lemma radius (hr : 0 < r) {z : ℂ} (hz : r < ‖z‖) :
    ‖clip r z‖ = r := by
  rw [scaled hz,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (hr.trans hz)),
    div_mul_cancel₀ _ (hr.trans hz).ne']

theorem cap (hr : 0 < r) (z : ℂ) : ‖clip r z‖ ≤ r := by
  rcases le_or_gt ‖z‖ r with h|h
  · rwa [clip_eq h]
  exact (radius hr h).le

private lemma cone (hr : 0 < r) (z : ℂ) {v : ℂ} (hv : ‖v‖ ≤ r) :
    ⟪z - clip r z, v - clip r z⟫ ≤ 0 := by
  rcases le_or_gt ‖z‖ r with h|h
  · simp [clip_eq h]
  have eq : z - clip r z = ((‖z‖-r)/r) • clip r z := by
    rw [scaled h, smul_smul]
    nth_rw 1 [← one_smul ℝ z]
    rw [← sub_smul]
    congr 1
    have := hr.trans h
    field_simp
  rw [eq, real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,radius hr h]
  refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hr.le)
    (sub_nonpos.mpr ((real_inner_le_norm _ _).trans ?_))
  rw [radius hr h,sq]; gcongr

theorem clip_contracts (hr : 0 < r) (z v : ℂ) :
    ‖clip r z - clip r v‖ ≤ ‖z - v‖ := by
  have main : ⟪clip r z - clip r v, clip r z - clip r v⟫ ≤
      ⟪z - v, clip r z - clip r v⟫ := by
    have h := cone hr z (cap hr v)
    have k := cone hr v (cap hr z)
    simp only [inner_sub_left,inner_sub_right] at *
    linarith
  rw [real_inner_self_eq_norm_sq] at main
  nlinarith [main.trans (real_inner_le_norm ..), norm_nonneg (z-v)]

private theorem clip_cost (hr : 0 < r) (z v : ℂ) :
    ‖clip r z * conj (clip r v) - z * conj v‖ ≤
      2 * (‖z‖^4 + ‖v‖^4) / r^2 := by
  let t := max ‖z‖ ‖v‖
  have a : ‖z‖ ≤ t := le_max_left ..
  have b : ‖v‖ ≤ t := le_max_right ..
  rcases le_or_gt t r with h|h
  · rw [clip_eq (a.trans h),clip_eq (b.trans h),sub_self,norm_zero]
    positivity
  have := hr.trans h
  refine le_trans (b := t*t+t*t) ?_ ?_
  · refine (norm_sub_le ..).trans ?_
    simp only [norm_mul,Complex.norm_conj]
    have z' := (cap hr z).trans h.le
    have v' := (cap hr v).trans h.le
    gcongr
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (t*t+t*t)*t^2 := by gcongr
      _ = 2*t^4 := by ring
      _ ≤ _ := by
        gcongr
        rcases max_choice ‖z‖ ‖v‖ with e | e
        · change t = _ at e; rw [e]; exact le_add_of_nonneg_right (by positivity)
        · change t = _ at e; rw [e]; exact le_add_of_nonneg_left (by positivity)


section
variable {z v x y : ℂ} {a b k l : ℝ}

def fee (k l r a b : ℝ) (z v : ℂ) :=
  r*(a+b) + (k^2+l^2+1 + 2*(‖z‖^4 + ‖v‖^4))/r^2

theorem cropped (k l : ℝ) (hr : 0 < r) (ha : ‖x-z‖ ≤ a) (hb : ‖y-v‖ ≤ b) :
    ‖clip r x * conj (clip r y) - z * conj v‖ ≤ fee k l r a b z v := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (clip r z * conj (clip r v)) _).trans
    (add_le_add ?_ ?_)
  · refine (product_error ..).trans ?_
    rw [← map_sub,Complex.norm_conj,Complex.norm_conj,mul_add,mul_comm r a]
    exact add_le_add
      (mul_le_mul ((clip_contracts hr x z).trans ha) (cap hr y)
        (norm_nonneg _) ((norm_nonneg _).trans ha))
      (mul_le_mul (cap hr z) ((clip_contracts hr y v).trans hb)
        (norm_nonneg _) hr.le)
  · refine (clip_cost hr z v).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)


theorem uncropped (hr : 1 ≤ r) (ha : ‖x-z‖ ≤ a) (hb : ‖y-v‖ ≤ b)
    (hk : a ≤ k/r^2) (hl : b ≤ l/r^2) :
    ‖x * conj y - z * conj v‖ ≤ fee k l r a b z v := by
  have rr := one_le_pow₀ (n := 2) hr
  have pa := (norm_nonneg _).trans ha
  have pb := (norm_nonneg _).trans hb
  have bl := hl.trans (div_le_self (by
    rw [le_div_iff₀ (by positivity)] at hl; exact le_trans (by positivity) hl) rr)
  have py : ‖y‖ ≤ l+‖v‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add_left (hb.trans bl) _)
  refine (product_error ..).trans ?_
  rw [← map_sub, Complex.norm_conj,Complex.norm_conj]
  calc
    _ ≤ (k/r^2)*(l+‖v‖)+‖z‖*(l/r^2) := add_le_add
      (mul_le_mul (ha.trans hk) py (norm_nonneg _) (pa.trans hk))
      (mul_le_mul_of_nonneg_left (hb.trans hl) (norm_nonneg _))
    _ = (k*(l+‖v‖) + ‖z‖*l)/r^2 := by ring
    _ ≤ _ := by
      refine le_add_of_nonneg_of_le (by positivity) ?_
      gcongr 1
      linarith only [sq_nonneg (k-l),sq_nonneg (k-‖v‖),sq_nonneg (‖z‖-l),
        sq_nonneg (‖v‖^2 - 1/8),sq_nonneg (‖z‖^2 - 1/8)]
end

/-! ### Paying for the discarded spectrum -/

def rim (q : Pitch) := Real.exp (rate*q.D/4)

theorem rim_pos : 0 < rim q := Real.exp_pos _

theorem rim_one (hq : q.Valid) : 1 ≤ rim q :=
  Real.one_le_exp (by have := rate_pos; have := hq.D_pos; positivity)

theorem rim_four : Real.exp (-rate*q.D) = (rim q ^ 4)⁻¹ := by
  rw [rim, ← Real.exp_nat_mul,← Real.exp_neg]
  congr 1; push_cast; ring

private theorem expense (hq : q.Valid) : Real.sqrt q.D ≤ 4000000 * rim q := by
  have s := Real.add_one_le_exp (rate*q.D/4)
  have m : q.D ≤ 4000000 * rim q := by
    unfold rim; unfold rate at *
    linarith
  exact (Real.sqrt_le_left hq.D_pos.le |>.mpr (by nlinarith [hq.large])).trans m

def Wide (T : ℝ) (q : Pitch) := 4 * Real.log (Real.log T) ≤ rate * q.D

private theorem log_le (hT : 1 < T) (w : Wide T q) :
    Real.log T ≤ rim q := by
  unfold Wide at w
  rw [rim, ← Real.log_le_iff_le_exp (Real.log_pos hT)]
  linarith

structure Tap (P : Profile) (ρ : ℂ → ℂ) (q : Pitch) (T H k : ℝ) where
  bill : ℝ → ℝ
  meas : Measurable bill
  int : Integrable bill (ordinates T H)
  le : rim q * (∫ y, bill y ∂ordinates T H) ≤ k / rim q ^ 2
  per_point : Wide T q → ∀ y ∈ Icc T (T+H), bill y ≤ k / rim q ^ 2
  delta {y χ u} : y ∈ Icc T (T+H) → q.Taper q.D χ → u ∈ q.range →
    ‖Choir.read P q ρ χ u y - Z P q ρ u y‖ ≤ bill y

variable {θ : ℝ}

theorem tap (P : Profile) (X : I → Voice) (a : I → ℂ) (ht : θ ∈ Ioc (0:ℝ) 1) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ᶠ T in atTop, ∀ q : Pitch, q.Valid → q.L = lengthAt θ 1 T →
      Nonempty (Tap P (mix X a) q T (T^θ) k) := by
  have := ht.1
  obtain ⟨C,e⟩ := ((gaussian.realized P I X).localized a).estimate
  let s : ℝ := 20*↑(1:ℕ) / θ
  have ps : 1 ≤ s := (one_le_div this).mpr (ht.2.trans (by norm_num))
  refine ⟨|C| * s*(2*4000000),by positivity,?_⟩
  filter_upwards [e,span_height ht,eventually_gt_atTop 1] with T loc hm hT q hq hl
  have d : 1 ≤ q.D := (by norm_num : (1:ℝ) ≤ 60000).trans hq.large
  have := rim_pos (q := q)
  obtain ⟨A,m,i,e,y⟩ := loc _ hm q hq q.D d
  rw [hl,length_ratio ht.1 Nat.one_pos hT,rim_four] at e
  rw [rim_four] at y
  refine ⟨⟨A,m,i,?_,?_,?_⟩⟩
  · calc
      _ ≤ rim q * (|C| * s*(4000000*rim q)*((rim q ^ 4)⁻¹ + (rim q ^ 4)⁻¹)) := by
        refine mul_le_mul_of_nonneg_left (e.trans ?_) this.le
        have := expense hq
        have := le_abs_self C
        gcongr
      _ = _ := by field_simp; ring
  · intro w t h
    have crude : (Real.log T)^2 / Real.sqrt q.D ≤ rim q ^ 2 :=
      (div_le_self (sq_nonneg _) (Real.one_le_sqrt.mpr d)).trans
        (pow_le_pow_left₀ (Real.log_pos hT).le (log_le hT w) _)
    refine (y t h).1.trans ?_
    calc
      _ ≤ |C| * rim q ^ 2 * ((rim q ^ 4)⁻¹ + (rim q ^ 4)⁻¹) := by
          have := le_abs_self C
          gcongr 2
      _ = |C| * 2 / rim q ^ 2 := by field_simp; ring
      _ ≤ _ := by
        have f := le_mul_of_one_le_right (abs_nonneg C) ps
        gcongr
        norm_num
  · intro t χ u h hp hu
    rw [← dist_eq_norm_sub,dist_comm]
    exact dist_Z_read P q X a hq hu hp (fun S => (y t h).2 χ hp S _ (fun _ => hu))

variable {k l : ℝ}

def charge (ta : Tap P (mix X a) q T H k) (tb : Tap P (mix X b) q T H l) (u y : ℝ) :=
  fee k l (rim q) (ta.bill y) (tb.bill y) (signal P X q u a y) (signal P X q u b y)

def penalty (k l f g : ℝ) :=
  (k+l) + (k^2+l^2+1 + 2*(f+g))

theorem Matches.pay (m : Matches P X q u A T H ε) (hq : q.Valid)
    (hu : u ∈ q.range) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A)
    [IsProbabilityMeasure (ordinates T H)]
    (ta : Tap P (mix X a) q T H k) (tb : Tap P (mix X b) q T H l)
    {C} (he : ε ≤ C) :
    Measurable (charge ta tb u) ∧ Integrable (charge ta tb u) (ordinates T H) ∧
    ∫ y, charge ta tb u y ∂ordinates T H ≤
      penalty k l (fourthCost X a C) (fourthCost X b C) / rim q ^ 2 := by
  have fa : Continuous (signal P X q u a) := Z_continuous _ _ _ _ hq hu
  have fb : Continuous (signal P X q u b) := Z_continuous _ _ _ _ hq hu
  unfold charge fee
  have i := (ta.int.add tb.int).const_mul (rim q)
  refine ⟨?_,i.add (int_ord (by fun_prop)),?_⟩
  · have := ta.meas; have := tb.meas
    fun_prop
  rw [integral_add,integral_const_mul,integral_add ta.int tb.int, mul_add, integral_div,
    integral_add,integral_const,integral_const_mul,integral_add]
  · rw [probReal_univ,one_smul,penalty,add_div (k+l),add_div k]
    refine add_le_add (add_le_add ta.le tb.le) ?_
    have := m.fourth_cost hq hu ha he
    have := m.fourth_cost hq hu hb he
    gcongr
  all_goals first | exact i | exact int_ord (by fun_prop)

private theorem envelope_rate (hq : q.Valid) {F C : ℝ} (hF : 0 ≤ F) (hC : 0 ≤ C) (c : ℝ) :
    F / rim q ^ 2 + 4 * (C * Real.exp (-c*q.D)) ≤
      (F + 4*C) * Real.exp (-(min c (rate/2)) * q.D) := by
  have : (rim q ^ 2)⁻¹ = Real.exp (-(rate/2)*q.D) := by
    rw [rim, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [div_eq_mul_inv,this, ← mul_assoc,add_mul]
  have := hq.D_pos
  gcongr
  · exact min_le_right ..
  · exact min_le_left ..

/-- Corollary (Hom from a pair correlation). -/
theorem corollary : PairCorrelation := by
  intro P I _ X a b θ ht
  obtain ⟨k,hk,ha⟩ := tap P X a ht
  obtain ⟨l,hl,hb⟩ := tap P X b ht
  obtain ⟨c,C,hc,hC,m⟩ := matches_at P X (max ‖a‖ ‖b‖) θ
  let F := penalty k l (fourthCost X a C) (fourthCost X b C)
  have hF : 0 ≤ F := by
    unfold F penalty fourthCost
    positivity
  have := rate_pos
  refine ⟨min c (rate/2), F+4*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,ha,hb] with T hT ta tb q hq v u hu
  have := prob_ord T (Real.rpow_pos_of_pos hT θ)
  have len : q.L = lengthAt θ 1 T := by simp [lengthAt,v]
  obtain ⟨ta⟩ := ta q hq len
  obtain ⟨tb⟩ := tb q hq len
  specialize m T hT q hq len u hu
  have he : C*Real.exp (-c*q.D) ≤ C :=
    mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hq.D_pos.le))
  obtain ⟨mp,ip,cost⟩ := m.pay hq hu (le_max_left ..) (le_max_right ..) ta tb he
  have cf : Continuous (product P X q u a b) := continuous_product hq hu
  let d := (∫ y, product P X q u a b y ∂ordinates T (T^θ)) - pairing X a b
  have hd : ‖d‖ ≤ 4*(C*Real.exp (-c*q.D)) :=
    m.second hq hu (le_max_left ..) (le_max_right ..)
  refine ⟨fun y => product P X q u a b y - d, fun y => charge ta tb u y + ‖d‖,
    cf.measurable.sub_const _,int_ord (cf.sub continuous_const), mp.add_const _,
    ip.add (integrable_const _),?_,?_,?_⟩
  · rw [integral_sub (int_ord cf) (integrable_const _),integral_const,probReal_univ,
      one_smul]
    exact sub_sub_cancel _ _
  · rw [integral_add ip (integrable_const _),integral_const,probReal_univ,one_smul]
    exact (add_le_add cost hd).trans (envelope_rate hq hF hC c)
  intro y hy χ χ' p p'
  have final (w : ℂ) (h : ‖w - signal P X q u a y * conj (signal P X q u b y)‖ ≤
      charge ta tb u y) :
      ‖(q.L/u : ℝ) * w - (product P X q u a b y - d)‖ ≤ charge ta tb u y + ‖d‖ := by
    rw [sub_sub_eq_add_sub,add_sub_right_comm,product,← mul_sub]
    refine (norm_add_le ..).trans (add_le_add_left (le_trans ?_ h) _)
    have up := hq.L_pos.trans_le hu.1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hq.L_pos up)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one up).mpr hu.1)
  have a' := ta.delta hy p hu
  have b' := tb.delta hy p' hu
  exact ⟨final _ (cropped k l rim_pos a' b'), fun wide => final _
    (uncropped (rim_one hq) a' b' (ta.per_point wide y hy) (tb.per_point wide y hy))⟩

end Duo

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
