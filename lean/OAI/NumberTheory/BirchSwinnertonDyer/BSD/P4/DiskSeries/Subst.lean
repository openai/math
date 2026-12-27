module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Bound
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-! # Substitution and disk size -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset PowerSeries

namespace BSD.P4.DiskSeries

variable {K : Type*} [NormedField K]

variable {f g : K⟦X⟧} {r s A B : ℝ} {i n : ℕ}

lemma size_mul (hf : size f r n ≤ A) (hg : size g r n ≤ B) :
    size (f * g) r n ≤ A * B :=
  (size_mul_le ..).trans (mul_le_mul hf hg (size_nonneg ..) ((size_nonneg ..).trans hf))

lemma size_pow (hf : size f r n ≤ A) (m : ℕ) :
    size (f^m) r n ≤ A^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ]; exact size_mul ih hf

lemma size_add (h : 1 ≤ B) (ha : ¬ IsUltrametricDist K → 2 ≤ B)
    (hf : size f r n ≤ A) (hg : size g r n ≤ A) :
    size (f+g) r n ≤ B * A := by
  have := (size_nonneg ..).trans hf
  by_cases hu : IsUltrametricDist K
  · exact (size_add_le_max ..).trans ((max_le hf hg).trans (le_mul_of_one_le_left this h))
  apply (size_add_le ..).trans ((add_le_add hf hg).trans ?_)
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (ha hu) this

lemma size_sub (h : 1 ≤ B) (ha : ¬ IsUltrametricDist K → 2 ≤ B)
    (hf : size f r n ≤ A) (hg : size g r n ≤ A) :
    size (f-g) r n ≤ B * A := by
  rw [sub_eq_add_neg]; exact size_add h ha hf (by rwa [size_neg])

@[simp] lemma size_C_mul (a : K) (f : K⟦X⟧) (r : ℝ) (n : ℕ) :
    size (C a * f) r n = ‖a‖ * size f r n := by
  apply le_antisymm (size_mul (size_C ..).le le_rfl)
  by_cases h : a = 0
  · simp [h]
  have := size_mul (size_C a⁻¹ r n).le (le_refl (size (C a * f) r n))
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul, norm_inv] at this
  rwa [le_inv_mul_iff₀ (by positivity)] at this

lemma size_full_subst (f : K⟦X⟧) (hg : size g r n ≤ s) (m : ℕ) :
    size (∑ i ∈ range (m+1), C (f.coeff i) * g^i) r n ≤ size f s m := by
  let p i := C (f.coeff i) * g^i
  have H i : size (p i) r n ≤ ‖f.coeff i‖ * max 0 s ^ i :=
    size_mul (size_C ..).le (size_pow (hg.trans (le_max_right ..)) i)
  induction m with
  | zero => simpa only [Nat.zero_add, sum_range_one] using (H 0).trans (le_size _ _ le_rfl)
  | succ m ih =>
    rw [sum_range_succ]
    by_cases hu : IsUltrametricDist K
    · exact (size_add_le_max ..).trans (max_le
        (ih.trans (size_mono _ le_rfl m.le_succ)) ((H _).trans (le_size _ _ le_rfl)))
    apply (size_add_le ..).trans ((add_le_add ih (H _)).trans ?_)
    rw [size_arch hu, size_arch hu, sum_range_succ _ (m+1)]

lemma size_subst (f : K⟦X⟧) (hg : constantCoeff g = 0) (hg' : size g r n ≤ s) :
    size (subst g f) r n ≤ size f s n := by
  refine le_trans ?_ (size_full_subst f hg' n)
  apply le_of_eq
  apply size_congr
  intro i hi
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg),
    finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · simp [coeff_C_mul]
  intro j hj
  simp
  by_contra! hj'
  exact hj (by beta_reduce; rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) j)
    i (by omega), smul_zero])

lemma Bound.subst (hf : Bound f s A) (hg : constantCoeff g = 0) (hg' : Bound g r s) :
    Bound (subst g f) r A :=
  fun n => (size_subst f hg (hg' n)).trans (hf n)

lemma size_radius_continuous (f : K⟦X⟧) (n : ℕ) : Continuous fun r => size f r n := by
  unfold size
  split
  · exact Continuous.finset_sup'_apply (f := fun i r => ‖f.coeff i‖ * max 0 r ^ i) _
      (by intros; fun_prop)
  · fun_prop

lemma bound_ivt (hr : 0 ≤ r) (hA : 0 ≤ A) (hf : constantCoeff f = 0)
    (h : ∀ s, 0 ≤ s → s ≤ r → ∀ n, size f s n ≠ A) : Bound f r A := by
  intro n
  have : size f 0 n ≤ A := by
    apply (size_le_sum ..).trans (le_trans ?_ hA)
    rw [sum_eq_zero]
    intro i _
    cases i <;> simp [hf]
  by_contra! hn
  obtain ⟨s,hs,e⟩ := intermediate_value_Icc hr (size_radius_continuous f n).continuousOn ⟨this,hn.le⟩
  exact h s hs.1 hs.2 n e

lemma Bound.cancel_pow {e : ℕ} (h : Bound (PowerSeries.X ^ e * f) r A) (hr : 0 < r) :
    Bound f r (A / r ^ e) := by
  have h0 := pow_pos hr e
  intro n
  by_cases hu : IsUltrametricDist K
  · rw [size_le_nonarch_iff]
    intro i _
    rw [max_eq_right hr.le, le_div_iff₀ h0, mul_assoc, ← pow_add, ← coeff_X_pow_mul f e i]
    exact h.norm_coeff_le_mul hr.le _
  rw [le_div_iff₀ h0, size_arch hu, sum_mul]
  apply le_trans _ (h (n + e))
  rw [size_arch hu, show n+e+1 = e + (n+1) by omega, sum_range_add _ e]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => by positivity) (sum_le_sum fun i _ => ?_)
  rw [add_comm e, coeff_X_pow_mul, max_eq_right hr.le, pow_add, mul_assoc]

lemma Bound.shrink (h : Bound f r A) (hf : constantCoeff f = 0) (hr : 0 ≤ r)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : Bound f (u*r) (u*A) := by
  simpa only [pow_one] using h.smul_radius_pow hr hu hu' (m := 1) (by simpa using hf)

open Real

section radical

variable {b : ℝ} (hb : 0 < b) (ha : ¬ IsUltrametricDist K → 2 ≤ exp b)

include hb ha in
private lemma size_taylor (hh : size f r n ≤ A) (hA : A ≤ 1) (e : ℕ) :
    size ((1+f)^e - 1) r n ≤ exp (2*e*b)*A ∧
    size ((1+f)^e - 1 - C (e:K)*f) r n ≤ exp (2*e*b)* (A*A) := by
  have h1 := Real.one_le_exp hb.le
  have h2 : size (1+f) r n ≤ exp b := by
    simpa using size_add h1 ha (size_one ..).le (hh.trans hA)
  have hA0 := (size_nonneg ..).trans hh
  induction e with
  | zero => simp [hA0, mul_nonneg]
  | succ e ih =>
    have he : exp b * exp (2*e*b) ≤ exp (2*(e+1:ℕ)*b) := by
      rw [← exp_add, exp_le_exp]; push_cast; linarith
    constructor
    · rw [pow_succ, mul_add, mul_one, add_sub_right_comm]
      have he' : size ((1+f)^e) r n ≤ exp (2*e*b) :=
        (size_pow h2 e).trans (by rw [← Real.exp_nat_mul, exp_le_exp]; nlinarith)
      apply (size_add h1 ha ih.1 (size_mul he' hh)).trans
      rw [← mul_assoc]; gcongr
    · rw [show (1+f)^(e+1)-1-C ((e+1:ℕ):K)*f =
        ((1+f)^e-1-C (e:K)*f) + ((1+f)^e-1)*f by
          rw [pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one]
          ring]
      have := size_mul ih.1 hh
      rw [mul_assoc] at this
      apply (size_add h1 ha ih.2 this).trans
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he (by positivity)

include hb ha in
private lemma shrink_root (e : ℕ) (he : exp (-b) ≤ ‖(e:K)‖) (hf : constantCoeff f = 0)
    (h : Bound ((1+f)^e) (exp (-b)) (exp ((e+2)*b))) :
    Bound f (exp (-100*(e+1)*b)) (exp (-10*(e+1)*b)) := by
  have h1 := Real.one_le_exp hb.le
  have ep : 0 ≤ e*b := by positivity
  let g := (1+f)^e - 1
  have hg : Bound g (exp (-b)) (exp b * exp ((e+2)*b)) :=
    fun n => size_sub h1 ha (h n) (by rw [size_one]; exact one_le_exp (by positivity))
  have hg0 : constantCoeff g = 0 := by simp [g,hf]
  have ht : Bound g (exp (-100*(e+1)*b)) (exp (-13*(e+1)*b)) := by
    have := hg.shrink hg0 (exp_pos _).le (exp_pos (-100*(e+1)*b+b)).le
      (exp_le_one_iff.mpr (by linarith))
    rw [← exp_add, add_neg_cancel_right, ← exp_add, ← exp_add] at this
    exact this.of_le (exp_le_exp.mpr (by linarith))
  apply bound_ivt (exp_pos _).le (exp_pos _).le hf
  intro s _ hs n hn
  have hrem : size (g - C (e:K)*f) s n ≤ exp (-13*(e+1)*b) :=
    (size_taylor hb ha hn.le (exp_le_one_iff.mpr (by linarith)) e).2.trans
      (by rw [← exp_add, ← exp_add, exp_le_exp]; linarith)
  have hbad := size_sub h1 ha (ht.mono hs n) hrem
  rw [sub_sub_cancel, size_C_mul, hn] at hbad
  have := (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans hbad
  rw [← exp_add, ← exp_add, exp_le_exp] at this
  linarith

include hb ha in
/-- Reverse the parameter if its e-th power is analytic with good estimates. -/
lemma reverse_root (e : ℕ) (he0 : 0 < e) (he : exp (-b) ≤ ‖(e:K)‖) (hf : constantCoeff f = 0)
    (hu : Bound (f^e) (exp (-b)) (exp b))
    (hl : exp (-b) ≤ ‖(f^e).coeff e‖) :
    ∃ θ : K⟦X⟧, constantCoeff θ = 0 ∧ subst θ f = PowerSeries.X ∧
      Bound θ (exp (-200*(e+1)*b)) (exp (-b)) := by
  obtain ⟨g,hfg⟩ := X_dvd_iff.mpr hf
  let l := constantCoeff g
  have hc : f.coeff 1 = l := by
    simp [hfg,l]
  have hlp : exp (-b) ≤ ‖l^e‖ := by
    have ee := coeff_X_pow_mul (g^e) e 0
    rw [zero_add, coeff_zero_eq_constantCoeff, map_pow] at ee
    rw [hfg, mul_pow, ee] at hl
    exact hl
  have hl' : exp (-b) ≤ ‖l‖ := by
    rw [norm_pow] at hlp
    rcases le_total 1 ‖l‖ with h|h
    · exact (exp_le_one_iff.mpr (by linarith)).trans h
    exact hlp.trans (pow_le_of_le_one (norm_nonneg _) h he0.ne')
  have hl0 : l ≠ 0 := norm_pos_iff.mp ((exp_pos _).trans_le hl')
  let h := C l⁻¹ * g - 1
  have hh0 : constantCoeff h = 0 := by simp [h, show constantCoeff g = l from rfl, hl0]
  have hhp : Bound ((1+h)^e) (exp (-b)) (exp ((e+2)*b)) := by
    rw [show 1+h = C l⁻¹*g by simp [h], mul_pow, ← map_pow, inv_pow]
    rw [hfg, mul_pow] at hu
    refine ((bound_C _ _).mul (hu.cancel_pow (exp_pos _))).of_le ?_
    rw [norm_inv]
    apply (mul_le_mul_of_nonneg_right (inv_anti₀ (exp_pos _) hlp) (by positivity)).trans
    rw [← exp_neg, ← Real.exp_nat_mul, ← exp_sub, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have HH := shrink_root hb ha e he hh0 hhp
  have hf1 : IsUnit (f.coeff 1) := by rw [hc]; exact hl0.isUnit
  let θ := f.substInvOfIsUnit hf1
  have hθ : constantCoeff θ = 0 := constantCoeff_substInvOfIsUnit ..
  have hs : subst θ f = PowerSeries.X := subst_substInvOfIsUnit_right _ hf _
  refine ⟨θ, hθ, hs, ?_⟩
  have hsubst := HasSubst.of_constantCoeff_zero' hθ
  have hθeq : θ = C l⁻¹ * PowerSeries.X - θ * (subst θ h : K⟦X⟧) := by
    have ee : PowerSeries.X + PowerSeries.X * h = C l⁻¹ * f := by
      unfold h; rw [hfg]; ring
    have ee' := congrArg (subst θ) ee
    rw [subst_add hsubst, subst_mul hsubst, subst_X hsubst,
      subst_mul hsubst, hs, subst_C] at ee'
    exact eq_sub_of_add_eq ee'
  have ep : 0 ≤ e*b := by positivity
  refine Bound.of_le (A := exp (-100*(e+1)*b)) ?_ (exp_le_exp.mpr (by linarith))
  apply bound_ivt (exp_pos _).le (exp_pos _).le hθ
  intro s h0 hs' n hn
  have hr := size_mul hn.le ((size_subst h hθ hn.le).trans (HH n))
  have hi : ‖l⁻¹‖ ≤ exp b := by
    rw [norm_inv]
    simpa [exp_neg] using inv_anti₀ (exp_pos _) hl'
  have hx := size_mul ((size_C l⁻¹ s n).le.trans hi)
    ((size_X_le (K := K) h0 n).trans hs')
  have hf' := size_sub (one_le_exp hb.le) ha (hx.trans ?_) hr
  · rw [← hθeq, hn, ← exp_add, ← exp_add, exp_le_exp] at hf'
    linarith
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith

end radical
end BSD.P4.DiskSeries

end OAI.NumberTheory.BirchSwinnertonDyer
