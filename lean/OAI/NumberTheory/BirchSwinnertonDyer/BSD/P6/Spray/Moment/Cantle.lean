module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment.Cake
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Y.Fleece.Brocade
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# Theta orders

Calculate winding via q expansion on the open unit disc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment

open BSD.Modular GF Ell.Tate UpperHalfPlane

variable {D c : ℕ}

local notation "disc" => Metric.ball (0:ℂ) 1

/-- `F` is a power of the parameter times a holomorphic unit on the disc. -/
def Cantle (D : ℕ) (F : ℍ → ℂ) (order : ℚ) : Prop :=
  ∃ n : ℤ, order = n ∧ ∃ u : ℂ → ℂ,
    AnalyticOnNhd ℂ u disc ∧
    (∀ x ∈ disc, u x ≠ 0) ∧
    ∀ τ, F τ = qp D τ ^ n * u (qp D τ)

section
variable {F G : ℍ → ℂ} {x y : ℚ}

private lemma Cantle.mul (h : Cantle D F x) (g : Cantle D G y) :
    Cantle D (fun τ => F τ * G τ) (x+y) := by
  obtain ⟨i,rfl,u,du,nu,hu⟩ := h
  obtain ⟨j,rfl,t,dt,nt,ht⟩ := g
  refine ⟨i+j,by simp,_,du.mul dt, fun z hz => mul_ne_zero (nu z hz) (nt z hz), fun τ => ?_⟩
  dsimp only
  rw [hu,ht,zpow_add₀ (qp_ne _)]
  ring

private lemma Cantle.inv (h : Cantle D F x) : Cantle D (fun τ => (F τ)⁻¹) (-x) := by
  obtain ⟨i,rfl,u,du,nu,hu⟩ := h
  exact ⟨-i,by simp,_,du.inv nu,fun z hz => inv_ne_zero (nu z hz),by simp [hu,mul_comm]⟩

private lemma Cantle.div (h : Cantle D F x) (g : Cantle D G y) :
    Cantle D (fun τ => F τ / G τ) (x-y) := by
  simpa [div_eq_mul_inv, sub_eq_add_neg] using h.mul g.inv

private lemma Cantle.monomial (n : ℕ) (a : ℂ) (ha : a ≠ 0) :
    Cantle D (fun τ => qp D τ ^ n * a) n :=
  ⟨n,by simp, _,analyticOnNhd_const,fun _ _ => ha,by simp⟩

private lemma Cantle.const (a : ℂ) (ha : a ≠ 0) : Cantle D (fun _ => a) 0 := by
  simpa using Cantle.monomial (D:=D) 0 a ha

private lemma Cantle.neg (h : Cantle D F x) : Cantle D (fun τ => -F τ) x := by
  simpa using (Cantle.const (-1) (by norm_num)).mul h

private lemma Cantle.pow (h : Cantle D F x) (n : ℕ) : Cantle D (fun τ => F τ ^ n) (n*x) := by
  induction n with
  | zero => simpa using Cantle.const (D:=D) 1 one_ne_zero
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul h

end

variable [NeZero D]

lemma Cantle.log {F : ℍ → ℂ} {x : ℚ} (h : Cantle D F x) :
    ∃ f : ℍ → ℂ, Continuous f ∧ (∀ τ, F τ = Complex.exp (f τ)) ∧
      ∀ τ υ : ℍ, (υ:ℂ) = (τ:ℂ)+D → f υ - f τ = rho*x := by
  obtain ⟨i,rfl,u,du,nu,hu⟩ := h
  have hd : IsSimplyConnected disc := by
    have := (convex_ball (0:ℂ) 1).contractibleSpace (by simp)
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨g,hg,eg⟩ := Complex.exists_continuousOn_eqOn_exp_comp hd Metric.isOpen_ball
    du.continuousOn (by rintro ⟨z,hz,e⟩; exact nu z hz e)
  have hs (τ : ℍ) : qp D τ ∈ disc := by
    rw [Metric.mem_ball, dist_zero_right]
    exact Function.Periodic.norm_qParam_lt_one (by exact_mod_cast NeZero.pos D) τ.im_pos
  refine ⟨fun τ => i * (rho*τ/D) + g (qp D τ), ?_, fun τ => ?_, fun τ υ e => ?_⟩
  · refine Continuous.add (by fun_prop) (hg.comp_continuous ?_ hs)
    unfold qp Function.Periodic.qParam
    fun_prop
  · rw [hu,Complex.exp_add,Complex.exp_int_mul]
    simp only [Set.EqOn, Function.comp_apply] at eg
    rw [eg (hs τ)]
    simp [qp,Function.Periodic.qParam,rho]
  · dsimp only
    rw [e, qp_add, qp_self (NeZero.pos D), mul_one, add_sub_add_right_eq_sub]
    push_cast
    have : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
    field_simp
    ring

private lemma qpn (τ : ℍ) : q τ = qp D τ ^ D := by
  have : (D:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [q,v,qp,Function.Periodic.qParam,rho,← Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp

private lemma cantle_q : Cantle D q D := by
  rw [show q = fun τ : ℍ => qp D τ ^ D from funext qpn]
  simpa using Cantle.monomial (D:=D) D 1 one_ne_zero

private lemma root_smul (b : ZMod D) (c : ℕ) :
    root D (c • b) = root D b ^ c := by
  induction c with
  | zero => simp
  | succ c ih => rw [succ_nsmul,root_add,ih,pow_succ]

private lemma norm_root (b : ZMod D) : ‖root D b‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne D) |>.mp
  rw [← norm_pow,← root_smul]
  simp

private lemma root_ne' (b : ZMod D) : root D b ≠ 0 :=
  norm_pos_iff.mp ((norm_root b).symm ▸ (by norm_num : (0:ℝ) < 1))

omit [NeZero D] in
private lemma monomial (P : Mark D) (τ : ℍ) :
    v (Ell.loc P τ) = qp D τ ^ (P 0).val * root D (P 1) := by
  simp only [v,Ell.loc,rho,root,qp,Function.Periodic.qParam,
    ← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma cantle_v (P : Mark D) :
    Cantle D (fun τ => v (Ell.loc P τ)) (P 0).val := by
  simp_rw [monomial]
  exact Cantle.monomial _ _ (root_ne' _)

private lemma power_v (P : Mark D) (c : ℕ) (τ : ℍ) :
    v (Ell.loc P τ)^c = v (Ell.loc (c • P) τ) * q τ ^ carry c (P 0) := by
  rw [monomial,monomial,qpn (D:=D),mul_pow,← pow_mul',carry_spec c,pow_add,pow_mul,
    Pi.smul_apply,Pi.smul_apply,root_smul]
  ring

private lemma crumb_zero (x : ℚ) :
    crumb 0 D x = x^2 / (2*D) - x / 2 + D/12 := by
  have hb : bernoulli 2 = 1/6 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide),bernoulli'_two]
  norm_num [crumb,Polynomial.bernoulli,Polynomial.eval_monomial,Finset.sum_range_succ,
    hb,Nat.choose]
  have : (D:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne D
  field_simp
  ring

private lemma disc_ok (k : ℕ) (b : ZMod D) (hb : k = 0 → b ≠ 0) {x : ℂ} (hx : x ∈ disc) :
    OK (x^D) (x^k * root D b) := by
  have h : ‖x‖ < 1 := by simpa using hx
  refine ⟨by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h (NeZero.ne D), fun n hn => ?_⟩
  rw [← mul_assoc, ← pow_mul, ← pow_add] at hn
  by_cases j : D*n+k=0
  · rw [j,pow_zero,one_mul] at hn
    exact hb (by omega) (root_injective D (hn.trans (root_zero D).symm))
  · have z := congrArg norm hn
    rw [norm_mul,norm_root,mul_one,norm_pow,norm_one] at z
    exact (pow_lt_one₀ (norm_nonneg _) h j).ne z

open Tinsel

-- Analytic variant of Tinsel.continuousAt_veil
private lemma analytic_veil {q x : ℂ → ℂ} (dq : Differentiable ℂ q)
    (dx : Differentiable ℂ x) {y : ℂ} (hq : ‖q y‖ < 1) :
    AnalyticAt ℂ (fun z => veil (q z) (x z)) y := by
  obtain ⟨r,rq,r1⟩ := exists_between hq
  let R := ‖x y‖ + 1
  have hp := ((summable_geometric_of_lt_one ((norm_nonneg _).trans rq.le) r1).mul_right R)
  have hs : IsOpen {z | ‖q z‖ < r ∧ ‖x z‖ < R} :=
    (isOpen_lt dq.continuous.norm continuous_const).inter
      (isOpen_lt dx.continuous.norm continuous_const)
  have h := hp.hasProdLocallyUniformlyOn_one_add (f := fun n z => -(q z^n * x z)) hs
    (.of_forall fun n z hz => by
      rw [norm_neg,norm_mul,norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.1.le n)
        hz.2.le (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hz.1.le) n))
    (fun _ => (((dq.continuous.pow _).mul dx.continuous).neg.continuousOn))
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  exact (h.differentiableOn (.of_forall fun _ => by fun_prop) hs).analyticAt
    (hs.mem_nhds ⟨rq,lt_add_one _⟩)

private lemma cantle_veil (k : ℕ) (b : ZMod D) (hb : k = 0 → b ≠ 0) :
    Cantle D (fun τ => veil (q τ) (qp D τ ^ k * root D b)) 0 := by
  refine ⟨0,by simp,fun x => veil (x^D) (x^k * root D b),
    fun x hx => ?_,fun x hx => veil_ne (disc_ok k b hb hx),fun τ => by simp [qpn (D:=D)]⟩
  exact analytic_veil (by fun_prop) (by fun_prop) (disc_ok k b hb hx).1

private lemma cantle_fan {P : Mark D} (hP : P ≠ 0) :
    Cantle D (fun τ => fan (q τ) (v (Ell.loc P τ))) 0 := by
  have hb : (P 0).val = 0 → P 1 ≠ 0 := by
    intro h h'
    apply hP
    funext i
    fin_cases i
    · exact ZMod.val_injective D (by simp [h])
    · exact h'
  have lt := ZMod.val_lt (P 0)
  have e (τ : ℍ) : q τ * (qp D τ ^ (P 0).val * root D (P 1))⁻¹ =
      qp D τ ^ (D-(P 0).val) * root D (-P 1) := by
    rw [qpn (D:=D),pow_sub₀ _ (qp_ne _) lt.le, root_neg, mul_inv]
    ring
  simp_rw [fan,monomial,e]
  simpa only [add_zero] using (cantle_veil _ _ hb).mul
    (cantle_veil (D-(P 0).val) (-P 1) (by omega))

private lemma cantle_fan_shift {P : Mark D} (hP : P ≠ 0) (m : ℕ) :
    Cantle D (fun τ => fan (q τ) (v (Ell.loc P τ) * q τ ^ m))
      (crumb 0 D (P 0).val - crumb 0 D ((P 0).val + D*m)) := by
  induction m with
  | zero => simpa using cantle_fan hP
  | succ m ih =>
    have e (τ : ℍ) : fan (q τ) (v (Ell.loc P τ) * q τ ^ (m+1)) =
        -(v (Ell.loc P τ) * q τ ^ m)⁻¹ * fan (q τ) (v (Ell.loc P τ) * q τ ^ m) := by
      rw [pow_succ,← mul_assoc]
      rw [mul_comm _ (q τ),fan_step (qnorm τ) (v_ne _),div_eq_mul_inv,inv_neg,mul_comm]
      exact mul_ne_zero (v_ne _) (pow_ne_zero _ (v_ne _))
    simp_rw [e]
    convert! (((cantle_v P).mul (cantle_q.pow m)).inv.neg).mul ih using 1
    push_cast
    rw [mul_add (D:ℚ),mul_one,← add_assoc]
    have h := crumb_add (D:=D) 0 ((P 0).val + D*m)
    rw [zero_add,pow_one] at h
    linarith

private lemma cantle_fan_pow {P : Mark D} (hP : c • P ≠ 0) :
    Cantle D (fun τ => fan (q τ) (v (Ell.loc P τ)^c))
      (crumb 0 D (c • P 0).val - crumb 0 D (c*(P 0).val)) := by
  simp_rw [power_v]
  have h := congrArg (Nat.cast (R:=ℚ)) (carry_spec c (P 0))
  push_cast at h
  rw [h]
  exact cantle_fan_shift hP _

open Esis.Y.Fleece in
lemma cantle_tinsel {P : Mark D} (hc : c.Coprime 6) (hP : c • P ≠ 0) :
    Cantle D (fun τ => tinsel c (q τ) (v (Ell.loc P τ))) (cake 0 c (P 0)) := by
  have h0 : P ≠ 0 := by rintro rfl; simp at hP
  convert! (((cantle_q.pow ((c^2-1)/12)).mul ((cantle_fan h0).pow (c^2))).div
    (((cantle_v P).pow c).neg.pow ((c-1)/2))).div (cantle_fan_pow hP) using 1
  rw [cake,crumb_zero,crumb_zero,crumb_zero,pow_zero,inv_one]
  have hp : 0 < c := by
    contrapose! hc
    rw [Nat.eq_zero_of_le_zero hc]; decide
  have hmod : (c % 12).Coprime 6 := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec, Nat.mod_mod_of_dvd _ (by decide : 6∣12),
      ← Nat.gcd_rec]
    exact hc.symm
  have both : c^2 % 12 = 1 ∧ c % 2 = 1 := by
    rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd c (by decide : 2∣12)]
    have := Nat.mod_lt c (by decide : 0<12)
    generalize c % 12 = i at *
    interval_cases i <;> revert hmod <;> decide
  rw [Nat.cast_div (by omega) (by norm_num),Nat.cast_div (by omega) (by norm_num),
    Nat.cast_sub (by omega),Nat.cast_sub hp]
  push_cast
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Moment
