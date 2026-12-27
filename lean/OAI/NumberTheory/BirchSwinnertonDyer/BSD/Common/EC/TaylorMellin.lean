module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open P6.Three89.Split Complex Filter Topology Set MeasureTheory
open Nat (Primes)

variable (E : EC ℚ)

private theorem ap_le (q : Primes) : |E.ap q| ≤ q.val := by
  nlinarith [sq_abs (E.ap q), E.ap_sq_lt q, sq_nonneg ((q.val : ℤ)-1)]

private theorem disc_le (q : Primes) : 3 ≤ 4*(q.val : ℤ) - E.ap q ^ 2 := by
  have h : E.ap q ^ 2 % 4 < 2 := by
    rw [sq, Int.mul_emod]
    have hlo := Int.emod_nonneg (E.ap q) (show (4 : ℤ) ≠ 0 by decide)
    have hhi := Int.emod_lt_of_pos (E.ap q) (show (0 : ℤ) < 4 by decide)
    interval_cases E.ap q % 4 <;> decide
  have := E.ap_sq_lt q
  omega

-- Equivalent to bounding the geometric sum in Frobenius roots
-- by its numerator bound divided by the absolute value of their difference:
-- same norm calculation in real coordinates via the recurrence.
private theorem discr_identity (q : Primes) (hq : E.degree q = 2) (j : ℕ) :
    (4*(q.val : ℤ)-E.ap q ^ 2) * (E.an (q.val ^ j))^2 +
      (2*E.an (q.val ^ (j+1)) - E.ap q * E.an (q.val ^ j))^2 =
    4*(q.val : ℤ)^(j+1) := by
  induction j with
  | zero =>
    rw [pow_zero, an_one, pow_one, pow_one, an_prime]
    ring
  | succ j ih =>
    rw [pow_succ' q.val (j+1), E.an_mul, _root_.ite_eq_left (dvd_pow_self _ (by omega)),
      pow_succ' q.val, Nat.mul_div_cancel_left _ q.prop.pos, ← pow_succ',
      detCoeff, _root_.ite_eq_left hq, pow_succ' (q.val : ℤ) (j+1)]
    linear_combination q.val * ih

private theorem an_prime_pow_le (q : Primes) (j : ℕ) :
    |E.an (q.val ^ j)| ≤ (q.val : ℤ)^j := by
  have hq : 2 ≤ (q.val : ℤ) := by exact_mod_cast q.prop.two_le
  by_cases hg : E.degree q = 2
  case neg =>
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', E.an_mul, detCoeff, _root_.ite_eq_right hg, zero_mul, ite_self, sub_zero, abs_mul,
        pow_succ']
      exact mul_le_mul (E.ap_le q) ih (abs_nonneg _) (by omega)
  match j with
  | 0 => simp
  | 1 => rw [pow_one, pow_one, an_prime]; exact E.ap_le q
  | j+2 =>
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, ← mul_le_mul_iff_right₀
      (show (0:ℤ) < 3 by decide)]
    calc
      _ ≤ 4*(q.val : ℤ)^(j+2+1) := by
          rw [← E.discr_identity q hg]
          exact (mul_le_mul_of_nonneg_right (E.disc_le q) (sq_nonneg _)).trans
            (le_add_of_nonneg_right (sq_nonneg _))
      _ ≤ _ := by
          rw [← pow_mul, show (j+2)*2 = (j+1)+(j+2+1) by ring, pow_add _ (j+1), ← mul_assoc]
          gcongr
          have : (q.val : ℤ) ≤ (q.val : ℤ)^(j+1) := le_self_pow₀ (by omega) (by omega)
          omega

theorem abs_an_le (n : ℕ) : |E.an n| ≤ n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p j hp => rw [Nat.cast_pow]; exact E.an_prime_pow_le ⟨p,hp⟩ j
  | coprime a b _ _ h ih ih' =>
    rw [an_mul_coprime _ h, abs_mul, Nat.cast_mul]
    exact mul_le_mul ih ih' (abs_nonneg _) (by positivity)

theorem degree_zero (q : Primes) : E.degree q = 0 ↔ q.val^2 ∣ E.conductor := by
  rw [q.prop.pow_dvd_iff_le_factorization E.conductor_pos.ne']
  have h1 := E.degree_one q
  have h2 := E.degree_two_iff q
  rw [← E.factorization_conductor, Nat.cast_eq_zero] at h2
  have h3 := E.degree_le q
  omega

private theorem an_even (h : 4 ∣ E.conductor) (n : ℕ) : E.an (2*n) = 0 := by
  let q : Primes := ⟨2, by decide⟩
  have he := (E.degree_zero q).mpr h
  rw [show 2=q.val from rfl, E.an_mul, E.ap_of_zero he, detCoeff, he]
  simp

-- Save the exact second summand for the coefficient calculation on F₀.
private lemma pair {f : ℕ → ℂ} {x : ℂ} {g : ℕ → ℝ} {y b : ℝ}
    (h : HasSum f x) (h' : HasSum g y)
    (dom : ∀ n, ‖f n‖ ≤ g n)
    (start : ‖f 0 + f 1‖ + b ≤ g 0 + g 1) :
    ‖x‖ + b ≤ y := by
  rw [← hasSum_nat_add_iff' 2, Finset.sum_range_succ, Finset.sum_range_one] at h h'
  have hh := norm_add_le (x-(f 0+f 1)) (f 0+f 1)
  rw [sub_add_cancel] at hh
  linarith [h.norm_le_of_bounded h' (fun n => dom _)]

private lemma frac_le (d : ℕ) : |E.an (d+1)/(d+1:ℝ)| ≤ 1 := by
  rw [abs_div,abs_of_pos (show 0 < (d+1:ℝ) by positivity),div_le_one (by positivity)]
  exact_mod_cast E.abs_an_le (d+1)

private lemma drop (d : ℕ) (u : ℝ) :
    ‖F E u‖ ≤ ‖F E u‖ + (1-E.an (d+1)/(d+1:ℝ))*q E u^(d+1) :=
  le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (abs_le.mp (E.frac_le d)).2)
    (pow_nonneg (qpos E u).le _))

private theorem norm_F_bound_aux (d : ℕ) (hd : 0 < d)
    (he : ∀ n ∉ range (fun k => d*k+1), E.an n = 0)
    (u : ℝ) (hu : 0 < u) :
    ‖F E u‖ + (1-E.an (d+1)/(d+1:ℝ))*q E u^(d+1)
      < Real.exp ((d/2-1)*(u/A E)) / (d*(u/A E)) := by
  let v := u/A E
  have ha := Apos E
  have hv : 0 < v := div_pos hu ha
  have hp := qpos E u
  have hn : q E u ^ d < 1 := pow_lt_one₀ hp.le
      (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) ha)) hd.ne'
  have hg := (hasSum_geometric_of_lt_one (by positivity) hn).mul_right (q E u)
  have hi : Function.Injective (fun k => d*k+1) := by intro i j; simp [hd.ne']
  refine lt_of_le_of_lt (pair ((hi.hasSum_iff ?_).mpr (series_F E hu)) hg ?_ ?_) ?_
  · intro n h; rw [he n h]; simp
  · intro k
    simp only [Function.comp_apply, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hp.le, norm_natCast]
    rw [← pow_mul, ← pow_succ]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr ?_)
    exact_mod_cast E.abs_an_le _
  · have hh : 0 ≤ (E.an (d+1)/(d+1:ℝ)) + 1 := by
      rw [←neg_le_iff_add_nonneg]
      exact (abs_le.mp (E.frac_le d)).1
    have pos : 0 ≤ q E u + (E.an (d+1)/(d+1:ℝ))*q E u^(d+1) := by
      linear_combination q E u * hn + q E u^(d+1)*hh
    rw [Function.comp_apply, Function.comp_apply,mul_zero,mul_one,zero_add,E.an_one]
    have hn' : ‖(↑(q E u + (E.an (d+1)/(d+1:ℝ))*q E u^(d+1)) : ℂ)‖ = _ :=
      norm_real _ |>.trans (Real.norm_of_nonneg pos)
    push_cast at hn' ⊢
    rw [pow_one, div_self one_ne_zero, one_mul, hn']
    apply le_of_eq; ring
  let x := d*v/2
  have hx : 0 < x := by positivity
  have hs := Real.self_lt_sinh_iff.mpr hx
  have heq : Real.exp x * q E u^d = Real.exp (-x) := by
    rw [q, ←Real.exp_nat_mul, ←Real.exp_add]
    congr 1
    dsimp [x,v]
    ring
  have heq' : Real.exp ((d/2-1)*(u/A E)) = Real.exp x * q E u := by
    rw [q, ←Real.exp_add]
    congr 1
    dsimp [x,v]
    ring
  rw [heq', mul_div_right_comm, mul_lt_mul_iff_left₀ hp, inv_eq_one_div,
    div_lt_div_iff₀ (sub_pos.mpr hn) (by positivity)]
  rw [Real.sinh_eq, ←heq] at hs
  dsimp [x,v] at hs ⊢
  linarith

private theorem norm_F_bound (u : ℝ) (hu : 0 < u) :
    ‖F E u‖ < (2*A E^2 / Real.exp 1) / u^(2:ℝ) := by
  have ha := Apos E
  refine lt_of_le_of_lt (E.drop 1 u) ((E.norm_F_bound_aux 1 (by decide) ?_ u hu).trans_le ?_)
  · norm_num
  · norm_num
    rw [show -(1/2*(u/A E)) = -(u/(2*A E)) by ring, Real.exp_neg]
    have h : (u/(2*A E)) ≤ Real.exp (u/(2*A E)-1) := by
      linarith [Real.add_one_le_exp (u/(2*A E)-1)]
    rw [Real.exp_sub] at h
    field_simp at h ⊢
    exact h

private theorem norm_F_additive (h : 4 ∣ E.conductor) (u : ℝ) (hu : 0 < u) :
    ‖F E u‖ + (1-E.an (2+1) / (2+1:ℝ))*q E u^(2+1) < (A E/2) / u^(1:ℝ) := by
  have ha := Apos E
  refine (E.norm_F_bound_aux 2 (by decide) ?_ u hu).trans_le ?_
  swap
  · norm_num
    field_simp; rfl
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := by
      use n/2
      by_contra hv
      exact hn ⟨n/2,by dsimp; omega⟩
    exact E.an_even h k

/-! A tail integral with log powers. -/
private noncomputable def tailExp (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), x^i/i.factorial

private theorem deriv_tailExp (n : ℕ) (x : ℝ) :
    HasDerivAt (tailExp n) (tailExp n x - x^n/n.factorial) x := by
  induction n with
  | zero => unfold tailExp; simp; exact hasDerivAt_const _ _
  | succ n ih =>
    rw [show tailExp (n+1) = fun x => tailExp n x + x^(n+1)/(n+1).factorial from
      funext fun x => Finset.sum_range_succ ..]
    convert! ih.add ((hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ)) using 1
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

theorem log_tail {b X : ℝ} (hb : 0 < b) (hX : 1 ≤ X) (n : ℕ) :
    IntegrableOn (fun u => Real.log u ^ n / u^(b+1)) (Ioi X) ∧
      (∫ u in Ioi X, Real.log u ^ n / u^(b+1)) =
        n.factorial / b^(n+1) * ((∑ i ∈ Finset.range (n+1),
          (b * Real.log X)^i / i.factorial) / X^b) := by
  let f (u : ℝ) := -(n.factorial / b^(n+1)) * (tailExp n (b*Real.log u) / u^b)
  have h (u : ℝ) (hu : 0 < u) :
      HasDerivAt f (Real.log u ^ n / u^(b+1)) u := by
    have ht := (deriv_tailExp n _).comp u ((Real.hasDerivAt_log hu.ne').const_mul b)
    convert! (ht.div (Real.hasDerivAt_rpow_const (p:=b) (Or.inl hu.ne'))
      (by positivity)).const_mul (-(n.factorial / b^(n+1))) using 1
    simp only [Function.comp_apply, Real.rpow_add hu, Real.rpow_sub hu, Real.rpow_one]
    field_simp
    ring
  have hh : Tendsto f atTop (𝓝 0) := by
    have he (i : ℕ) : Tendsto (fun u =>
        (b * Real.log u)^i / i.factorial / u^b) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_rpow_atTop (i : ℝ) hb).tendsto_div_nhds_zero
      simpa [mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        this.const_mul (b^i/i.factorial)
    simpa [f,tailExp, Finset.sum_div] using
      (tendsto_finsetSum (Finset.range (n+1)) (fun i _ => he i)).const_mul
        (-(n.factorial / b^(n+1)))
  have hp := zero_lt_one.trans_le hX
  have hc := (h X hp).continuousAt.continuousWithinAt (s:=Ici X)
  have hd (u : ℝ) (hu : u ∈ Ioi X) := h u (hp.trans hu)
  have hn (u : ℝ) (hu : u ∈ Ioi X) : 0 ≤ Real.log u ^ n / u^(b+1) := by
    have := Real.log_pos (hX.trans_lt hu)
    have := hp.trans hu
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hn hh, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hn hh]
  simp [f,tailExp]

private noncomputable def kl (n : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  (Real.log u:ℂ)^n * (u:ℂ)^(z-1) * F E u

private theorem norm_kl (n : ℕ) (z : ℂ) {u : ℝ} (hu : 1 < u) :
    ‖E.kl n z u‖ = Real.log u ^ n * u^(z.re-1) * ‖F E u‖ := by
  rw [kl, norm_mul, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg (Real.log_pos hu).le,
    norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu), sub_re, one_re]

private theorem iteratedDeriv_K (n : ℕ) (z : ℂ) :
    IntegrableOn (E.kl n z) (Ioi 1) ∧
      iteratedDeriv n (K E) z = ∫ u in Ioi 1, E.kl n z u := by
  induction n generalizing z with
  | zero =>
    unfold kl
    simp only [pow_zero,one_mul]
    exact ⟨(conv_K E z).1, by rw [iteratedDeriv_zero, K]⟩
  | succ n ih =>
    let v := z+1
    have hi := (ih (v+1)).1.norm
    let s := {x : ℂ | x.re < v.re}
    have hs : s ∈ 𝓝 z := continuous_re.continuousAt.eventually
      (gt_mem_nhds (by simp [v]))
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Eventually.of_forall fun x => (ih x).1.aestronglyMeasurable)
      (ih z).1 (F' := E.kl (n+1)) ?_ ?_ hi ?_
    · rw [iteratedDeriv_succ, funext fun x => (ih x).2]
      exact ⟨hd.1, hd.2.deriv⟩
    · rw [show E.kl (n+1) z = fun u => (Real.log u:ℂ) * E.kl n z u from
        funext fun u => by unfold kl; ring]
      refine AEStronglyMeasurable.mul ?_ (ih z).1.aestronglyMeasurable
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      intro x (hx : x.re < v.re)
      have hp := zero_lt_one.trans hu
      have hl := Real.log_pos hu
      rw [norm_kl _ _ _ hu, norm_kl _ _ _ hu, pow_succ, add_re, one_re,
        show v.re+1-1 = 1+(v.re-1) by ring, Real.rpow_add hp 1,
        Real.rpow_one, ← mul_assoc _ u]
      gcongr
      exact Real.log_le_self hp.le
      exact hu.le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
      intro x _
      have hp := zero_lt_one.trans hu
      have hn := ofReal_ne_zero.mpr hp.ne'
      unfold kl
      convert! ((((hasDerivAt_id' x).sub_const 1).const_cpow (Or.inl hn)).const_mul
        ((Real.log u:ℂ)^n)).mul_const (F E u) using 1
      rw [ofReal_log hp.le]
      ring

private theorem norm_iteratedDeriv_K (n : ℕ) {c b : ℝ} (hb : 0 < b)
    (h : ∀ u : ℝ, 0 < u → ‖F E u‖ < c / u ^ b) :
    ‖iteratedDeriv n (K E) 0‖ < c * (n.factorial / b^(n+1)) := by
  obtain ⟨hi,hv⟩ := E.iteratedDeriv_K n 0
  obtain ⟨hj,hw⟩ := log_tail hb le_rfl n
  rw [Finset.sum_eq_single_of_mem 0 (by simp)] at hw
  · simp at hw
    rw [hv, ←hw, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    rw [← sub_pos, ← integral_sub (hj.const_mul c) hi.norm]
    have hp (u : ℝ) (hu : 1 < u) :
        0 < c * (Real.log u ^ n / u ^ (b+1)) - ‖E.kl n 0 u‖ := by
      have hp := zero_lt_one.trans hu
      have := Real.log_pos hu
      rw [sub_pos, norm_kl _ _ _ hu, Real.rpow_add hp, Real.rpow_one, zero_re, zero_sub,
        Real.rpow_neg hp.le, Real.rpow_one]
      refine (mul_lt_mul_of_pos_left (h u hp) (by positivity)).trans_le ?_
      exact le_of_eq (by ring)
    apply (integral_pos_iff_support_of_nonneg_ae _ ((hj.const_mul c).sub hi.norm)).mpr
    · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (1:ℝ)) (fun u hu => (hp u hu).ne'))
      simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hp u hu).le
  · intro i _ hi
    simp [hi]

private theorem iterated_G (n : ℕ) (he : E.rootNumber = (-1)^(n+1)) :
    iteratedDeriv (n+1) (G E) 0 =
      (n+1) * (2 * iteratedDeriv n (K E) 0) := by
  have hd : Differentiable ℂ (K E) := fun z => (conv_K E z).2
  have ha (n : ℕ) : ContDiffAt ℂ (n:WithTop ℕ∞) (K E) 0 :=
    (hd.analyticAt 0).contDiffAt
  have hb (n : ℕ) : ContDiffAt ℂ (n:WithTop ℕ∞) (fun z => K E (-z)) 0 :=
    ((hd.comp differentiable_id.neg).analyticAt 0).contDiffAt
  rw [funext (G_ibp E), iteratedDeriv_const_add (by omega)]
  have hc (n : ℕ) : ContDiffAt ℂ (n:WithTop ℕ∞) (fun z => E.rootNumber * K E (-z)) 0 :=
    contDiffAt_const.mul (hb n)
  refine (iteratedDeriv_mul (f:=id) (g:=fun z => K E z - E.rootNumber * K E (-z))
    contDiffAt_id ((ha _).sub (hc _))).trans ?_
  rw [Finset.sum_eq_single_of_mem 1 (by simp)]
  · rw [Nat.add_sub_cancel, iteratedDeriv_fun_sub (ha _) (hc _),
      iteratedDeriv_const_mul _ (hb _), iteratedDeriv_comp_neg, neg_zero, smul_eq_mul,
      he, iteratedDeriv_id, Nat.choose_one_right]
    norm_num
    left
    rw [←mul_assoc, pow_succ', mul_assoc (-1) _ ((-1)^n), ←mul_pow]
    norm_num
    ring
  · intro i _ hi
    simp [iteratedDeriv_id, hi]

private lemma lead_eq :
    E.leadingCoeff = iteratedDeriv E.analyticRank (G E) 0 / E.analyticRank.factorial := by
  rw [← page_H_zero, ← page_G]
  exact (HasLead.iteratedDeriv_lead (E.page_H_entire _) EventuallyEq.rfl).symm

private theorem norm_lead (b c : ℝ) (hb : 0 < b)
    (h : ∀ u : ℝ, 0 < u → ‖F E u‖ < c / u ^ b) :
    ‖E.leadingCoeff‖ < 2*c/b^E.analyticRank := by
  rw [E.lead_eq]
  have he : E.rootNumber = (-1)^E.analyticRank := E.page_rootNumber
  generalize E.analyticRank = n at he ⊢
  cases n with
  | zero =>
    rw [iteratedDeriv_zero, G_ibp, he]
    have := h 1 one_pos
    norm_num at this ⊢
    exact this
  | succ n =>
    rw [iterated_G E n he, Nat.factorial_succ]
    push_cast
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [mul_div_mul_left _ _ hn, norm_div, norm_mul, norm_ofNat, Complex.norm_natCast,
      mul_div_assoc, mul_div_assoc, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2),
      div_lt_iff₀ (by positivity)]
    exact (E.norm_iteratedDeriv_K n hb h).trans_eq (by ring)

theorem norm_leadingCoeff_bound :
    ‖E.leadingCoeff‖ < 4*(A E)^2 / (2^E.analyticRank * Real.exp 1) :=
  (E.norm_lead _ _ (by norm_num) E.norm_F_bound).trans_eq (by ring)

theorem norm_leadingCoeff_additive (h : 4 ∣ E.conductor) :
    ‖E.leadingCoeff‖ < A E :=
  (E.norm_lead _ _ one_pos (fun x hx =>
    lt_of_le_of_lt (E.drop _ x) (E.norm_F_additive h x hx))).trans_eq (by rw [one_pow]; ring)

theorem norm_leadingCoeff_additive_three (h : 4 ∣ E.conductor) (hr : E.analyticRank = 0) :
    ‖E.leadingCoeff‖ + 2*(1-E.ap ⟨3,by decide⟩ / 3) * Real.exp (-3 / A E) < A E := by
  have he : E.rootNumber = (-1)^E.analyticRank := E.page_rootNumber
  rw [E.lead_eq, hr, iteratedDeriv_zero, G_ibp, he,hr]
  have := E.norm_F_additive h 1 one_pos
  norm_num [q,←Real.exp_nat_mul] at this ⊢
  rw [show 3 = (⟨3,by decide⟩ : Primes).val by rfl, an_prime,
    show 3 * (-1/A E) = -3 / A E by ring] at this
  linear_combination 2*this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
