module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-!
Majorization on the initial half-plane by ζ.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Zeta

open Common Euler Filter Set Real Polynomial
open scoped Topology

variable {z : ℂ} {E : Euler Nat.Primes} {n : ℕ} {x : ℝ} {ℓ : Nat.Primes}

def Z : Euler Nat.Primes := fun _ => X - C 1

lemma good : Z.Good 0 where
  monic _ := monic_X_sub_C _
  root_le p w hw := by
    have : w = 1 := by simpa only [Z,roots_X_sub_C,Multiset.mem_singleton] using hw
    simp [this]
  degree_bdd := ⟨1,fun _ => (natDegree_X_sub_C ..).le⟩

lemma Z_eq (hz : 1 < z.re) : Z.L z = riemannZeta z := by
  rw [← riemannZeta_eulerProduct_tprod hz]
  apply tprod_congr
  intro p
  rw [D,Z,reverse_X_sub_C]
  simp

lemma tr_one (p m) : Z.tr p m = 1 := by
  simp only [tr,Z,roots_X_sub_C,Multiset.map_singleton,Multiset.sum_singleton,one_pow]

def cost (p : Nat.Primes) (m : ℕ) (x : ℝ) := ((q p : ℝ)^(-x))^(m+1)

lemma cost_nonneg (p m x) : 0 ≤ cost p m x := by unfold cost; positivity

lemma term (p m) (x : ℝ) : (Z.logTerm p m x).re = cost p m x / (m+1) ∧
    (Z.negDerivTerm p m x).re = cost p m x * log (q p) := by
  constructor <;> refine Eq.trans ?_ (Complex.ofReal_re _)
  · congr 1
    simp only [logTerm,tr_one,one_mul,cost,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_cpow (q_pos p).le]
    push_cast
    rfl
  · congr 1
    simp only [negDerivTerm,tr_one,one_mul,cost,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_cpow (q_pos p).le]
    push_cast
    rfl

lemma normDeriv (h : E.Good (-1/2)) (hd : ∀ p, (E p).natDegree ≤ n)
    (hx : 1 < x) (hz : -1/2 + x ≤ z.re) :
    ‖deriv E.logL z‖ ≤ n * (-deriv Z.logL x).re := by
  rw [← norm_neg]
  refine (h.hasSum_negDerivTerm (by linarith)).norm_le_of_bounded
    ((Complex.hasSum_re (good.hasSum_negDerivTerm (by simpa))).mul_left _) ?_
  rintro ⟨p,m⟩
  rw [negDerivTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (log_q_pos p).le,
    (term ..).2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.norm_tr_mul_le hz p (m+1) (hd p)) (log_q_pos p).le

lemma extra (ℓ : Nat.Primes) :
    HasSum (fun i : Nat.Primes × ℕ => if i.1 = ℓ then (1/2 : ℝ)^i.2 else 0) 2 := by
  have g : Function.Injective (Prod.mk ℓ (β := ℕ)) := fun _ _ e => congrArg Prod.snd e
  apply (g.hasSum_iff _).mp
  · convert hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
    · simp
    norm_num
  rintro ⟨p,m⟩ h
  exact _root_.ite_eq_right (by rintro (e : p = ℓ); exact h ⟨m,by simp [e]⟩)

lemma cheap (hx : 1 < x) (p m) : cost p m x ≤ (1/2)^m := by
  have hb : (q p : ℝ)^(-x) ≤ 1/2 := by
    calc
      _ ≤ (q p : ℝ)^(-1:ℝ) := rpow_le_rpow_of_exponent_le (one_lt_q p).le (by linarith)
      _ ≤ _ := by rw [rpow_neg_one, ← one_div]; gcongr; exact two_le_q p
  unfold cost
  calc
    _ ≤ (1/2:ℝ)^(m+1) := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith [show (0:ℝ) < (1/2)^m by positivity]

lemma normLog (h : E.Good (-1/2)) (hd : ∀ p, ℓ ≠ p → (E p).natDegree ≤ n)
    (hx : 1 < x) (hz : -1/2 + x ≤ z.re) :
    ‖E.logL z‖ ≤ n * (Z.logL x).re + (E ℓ).natDegree * 2 := by
  refine (h.hasSum_logTerm (by linarith)).norm_le_of_bounded
    (((Complex.hasSum_re (good.hasSum_logTerm (by simpa))).mul_left _).add
      ((extra ℓ).mul_left _)) ?_
  rintro ⟨p,m⟩
  rw [logTerm,norm_div, show ‖(m:ℂ)+1‖ = (m:ℝ)+1 by simpa using Complex.norm_natCast (m+1),
    (term ..).1]
  split
  · rename_i e
    change p = ℓ at e
    subst p
    refine le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (div_nonneg (cost_nonneg ..) (by positivity))) ?_
    refine (div_le_self (norm_nonneg _) (by simp)).trans
      ((h.norm_tr_mul_le hz _ _ le_rfl).trans ?_)
    exact mul_le_mul_of_nonneg_left (cheap hx _ _) (by positivity)
  · rename_i e
    rw [mul_zero,add_zero,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.norm_tr_mul_le hz p _ (hd p (Ne.symm e)))
      (by positivity)

lemma zeta_bounds :
    ∃ B > 0, ∀ U : ℝ, 1 ≤ U →
      let x := (↑(1 + 1/U) : ℂ)
      (-deriv Z.logL x).re ≤ B * U ∧ (Z.logL x).re ≤ log U + B := by
  have ne (x : ℝ) (hx : x ∈ Icc (1:ℝ) 2) : riemannZeta₁ x ≠ 0 := by
    rcases eq_or_lt_of_le hx.1 with e|e
    · simp [← e]
    · intro h
      have hp : 0+1 < (x:ℂ).re := by simpa
      apply good.L_ne_zero hp
      rw [Z_eq e,riemannZeta_eq_inv_sub_mul (by exact_mod_cast e.ne'),h,mul_zero]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : ℝ => deriv riemannZeta₁ x / riemannZeta₁ x) (Icc 1 2) from
      (differentiable_riemannZeta₁.deriv.continuous.comp Complex.continuous_ofReal).continuousOn.div
        (differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal).continuousOn ne)
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : ℝ => riemannZeta₁ x) (Icc 1 2) from
      (differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal).continuousOn)
  refine ⟨1+|C|+|D|, by positivity,fun U hu => ?_⟩
  let x := 1 + 1/U
  have hx : 1 < x := by simp [x]; linarith
  have hm : x ∈ Icc (1:ℝ) 2 := ⟨hx.le,by
    unfold x
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hu]⟩
  have up : 0 < U := by linarith
  have e : ((x:ℂ) - 1)⁻¹ = U := by simp [x]
  have h1 : (x:ℂ) ≠ 1 := by exact_mod_cast hx.ne'
  have hp : 0+1 < (x:ℂ).re := by simpa
  have he : Z.L =ᶠ[𝓝 (x:ℂ)] riemannZeta :=
    (Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (show 1 < (x:ℂ).re from hx))).mono fun _ => Z_eq
  have hz := ne x hm
  constructor
  · have eq : -deriv Z.logL x = U - deriv riemannZeta₁ x / riemannZeta₁ x := by
      rw [← good.logDeriv_L hp,logDeriv,Pi.div_apply,he.deriv_eq,he.eq_of_nhds,
        deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add h1,riemannZeta_eq_inv_sub_mul h1,e]
      have : (U:ℂ) ≠ 0 := by exact_mod_cast up.ne'
      field_simp
      ring
    change (-deriv Z.logL x).re ≤ _
    rw [eq, Complex.sub_re,Complex.ofReal_re]
    nlinarith [hC x hm,(abs_le.mp (Complex.abs_re_le_norm
      (deriv riemannZeta₁ x / riemannZeta₁ x))).1,
      le_abs_self C,abs_nonneg D,abs_nonneg C]
  · change (Z.logL x).re ≤ _
    rw [← good.log_norm_L hp,he.eq_of_nhds,riemannZeta_eq_inv_sub_mul h1,e,
      norm_mul,Complex.norm_real,norm_of_nonneg up.le,
      log_mul up.ne' (norm_ne_zero_iff.mpr hz)]
    linarith [log_le_sub_one_of_pos (norm_pos_iff.mpr hz),hD x hm,le_abs_self D,abs_nonneg C]

lemma bounds (h : E.Good (-1/2)) (hd : ∀ p, ℓ ≠ p → (E p).natDegree ≤ n) :
    ∃ C > 0, ∀ U : ℝ, 1 ≤ U → ∀ z : ℂ, 1/2+1/U ≤ z.re →
      ‖deriv E.logL z‖ ≤ C * U ∧ ‖E.logL z‖ ≤ C + n * log U := by
  obtain ⟨d,h'⟩ := h.degree_bdd
  obtain ⟨B,hb,hB⟩ := zeta_bounds
  refine ⟨(d+1)*B + n*B + (E ℓ).natDegree * 2,by positivity,?_⟩
  intro U hu z hz
  have hx : 1 < 1 + 1/U := by simp; linarith
  have hz' : -1/2 + (1 + 1/U) ≤ z.re := by linarith
  have db : 0 ≤ (d:ℝ)*B := by positivity
  have nb : 0 ≤ (n:ℝ)*B := by positivity
  have nt : 0 ≤ ((E ℓ).natDegree:ℝ) := by positivity
  refine ⟨(normDeriv h h' hx hz').trans ?_,(normLog h hd hx hz').trans ?_⟩
  · apply (mul_le_mul_of_nonneg_left (hB U hu).1 (by positivity)).trans
    rw [← mul_assoc]
    gcongr
    linarith
  · have := mul_le_mul_of_nonneg_left (hB U hu).2 (Nat.cast_nonneg n)
    linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Zeta
