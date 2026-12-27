module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Beta

/-!
# Comparing branches through an echo

In a crossing we compare a condition on one β to a deeper one
on a Frobenius-turned branch at different log frequency. Here we
verify the single-step ideal comparison using the mod-p congruence
of evaluations and the single-β property of the kernel.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open NumberField Twist Real

namespace Echo

variable {p : Nat.Primes} {K : Type} [Field K]

variable {σ σ' : K →+* CPlus p}

@[expose] def Small (σ : K →+* CPlus p) : Prop := ∀ x : 𝓞 K, ‖σ x‖ ≤ 1

theorem eval_small (hs : Small σ) (j : ℤ) (x : Twist (Ink p) K) :
    ‖eval j σ x‖ ≤ 1 := by
  induction x using Twist.induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  | simple r x =>
    rw [eval_smul,eval_inc,Algebra.algebraMap_self_apply,norm_mul]
    exact _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)) (hs x)

def ball (hs : Small σ) (j : ℤ) : Twist (Ink p) K →+* BallRing (CPlus p) :=
  (eval j σ).codRestrict _ (eval_small hs j)

theorem ball_left (hs : Small σ) (j) (r : Ink p) :
    ball hs j (algebraMap _ (Twist (Ink p) K) r) = Font.ghostPlus j r :=
  Subtype.ext (eval_left ..)

open WittVector hiding eval

def cast : BallRing (CPlus p) →+* ModP (BallRing (CPlus p)) p := Ideal.Quotient.mk _

theorem cast_eq {x y : BallRing (CPlus p)} :
    cast x = cast y ↔ ‖(x : CPlus p) - y‖ ≤ (p : ℝ)⁻¹ := by
  rw [cast, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  simpa only [pow_one] using! (BallRing.p_pow_dvd p (x-y) 1)

open Font in
theorem cast_ghost (r : Ink p) (j : ℤ) :
    cast (ghostPlus j r) = Tilt.stage 0 (Tilt.phi j (digit 0 r)) := by
  change Ideal.Quotient.mk _ (Tilt.eval (witt (phi j r))) = _
  rw [Tilt.mk_eval, coeff_witt, Nat.cast_zero, Tilt.phi_zero, digit_phi]

/-- Advancing branch. -/
@[expose] def Advance (σ σ' : K →+* CPlus p) (i : ℕ) : Prop :=
  ∀ x : 𝓞 K, ‖σ' x - σ x ^ (p:ℕ)^i‖ ≤ (p:ℝ)⁻¹

theorem echo (hs : Small σ) (hs' : Small σ') {i : ℕ}
    (h : Advance σ σ' i) (j : ℤ) (x : Twist (Ink p) K) :
    ‖eval (j+i) σ' x - eval j σ x ^ (p:ℕ)^i‖ ≤ (p:ℝ)⁻¹ := by
  suffices cast (ball hs' (j+i) x) = cast (ball hs j x) ^ (p:ℕ)^i by
    rw [← map_pow,cast_eq] at this
    exact this
  induction x using Twist.induction with
  | zero => simp [p.2.ne_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,add_pow_char_pow,hx,hy]
  | simple r x =>
    rw [Twist.smul_eq,map_mul,map_mul,map_mul,map_mul,mul_pow]
    congr 1
    · rw [ball_left,ball_left,cast_ghost,cast_ghost,add_comm j,
        Tilt.phi_add,Tilt.phi_nat,map_pow]
    · rw [← map_pow,cast_eq]
      change ‖eval (j+i) σ' (inc (Ink p) x) - eval j σ (inc (Ink p) x) ^ (p:ℕ)^i‖ ≤ _
      rw [eval_inc,eval_inc]
      exact h x

variable [NumberField K]

theorem span_of_eval (j : ℤ) (σ : K →+* CPlus p) {x y : Twist (Ink p) K}
    (h : ‖eval j σ x‖ ≤ ‖eval j σ y‖) :
    ∃ r s, x = Ink.beta j σ * r + y * s := by
  let a := eval j σ x / eval j σ y
  have ha : ‖a‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  have he : eval j σ x = eval j σ y * a := by
    by_cases hy : eval j σ y = 0
    · rw [hy,norm_zero] at h
      rw [hy,zero_mul,norm_le_zero_iff.mp h]
    · exact (mul_div_cancel₀ _ hy).symm
  obtain ⟨s,hs⟩ := Ink.ghost_surj j a ha
  let t := algebraMap (Ink p) (Twist (Ink p) K) s
  have hq : eval j σ (x-y*t) = 0 := by
    rw [map_sub,map_mul,eval_left,hs,he,sub_self]
  obtain ⟨r,hr⟩ := (Ink.beta_dvd ..).mpr hq
  exact ⟨r,t,sub_eq_iff_eq_add.mp hr⟩

theorem coprime_of_eval (j : ℤ) (σ : K →+* CPlus p) {x : Twist (Ink p) K}
    (h : 1 ≤ ‖eval j σ x‖) : IsCoprime (Ink.beta j σ) x := by
  obtain ⟨r,s,e⟩ := span_of_eval (x := 1) (y := x) j σ (by simpa)
  exact ⟨r,s,by rw [mul_comm r,mul_comm s]; exact e.symm⟩

theorem coprime_inc (j : ℤ) (σ : K →+* CPlus p) {x : 𝓞 K} (h : 1 ≤ ‖σ x‖) :
    IsCoprime (Ink.beta j σ) (inc (Ink p) x) :=
  coprime_of_eval j σ (by rw [eval_inc]; exact h)

theorem coprime_beta (j : ℤ) (hs' : Small σ') {x : 𝓞 K} (h : 1 ≤ ‖σ x - σ' x‖) :
    IsCoprime (Ink.beta j σ) (Ink.beta j σ') := by
  obtain ⟨s,hs⟩ := Ink.ghost_surj j _ (hs' x)
  let y := inc (Ink p) x - algebraMap (Ink p) (Twist (Ink p) K) s
  have hy (τ) : eval j τ y = τ x - σ' x := by rw [map_sub,eval_inc,eval_left,hs]; rfl
  have he := coprime_of_eval (x := y) j σ (by rwa [hy])
  exact he.of_isCoprime_of_dvd_right ((Ink.beta_dvd ..).mpr (by rw [hy,sub_self]))

theorem span_shade (j : ℤ) (σ : K →+* CPlus p) {x : Twist (Ink p) K}
    {t : ℝ} (ht : 0 ≤ t)
    (h : ‖eval j σ x‖ ≤ exp (-((p:ℝ)^j * t))) :
    ∃ r s, x = Ink.beta j σ * r + algebraMap _ _ (Ink.shade p t) * s :=
  span_of_eval j σ (by rw [eval_left,Ink.norm_ghost_shade,posPart_of_nonneg ht]; exact h)

theorem span_p (j : ℤ) (σ : K →+* CPlus p) {t : ℝ} (ht : 0 ≤ t)
    (h : (p:ℝ)^j * t ≤ log p) :
    ∃ r s, (p : Twist (Ink p) K) = Ink.beta j σ * r + algebraMap _ _ (Ink.shade p t) * s := by
  apply span_shade j σ ht
  have hnorm : ‖(p : CPlus p)‖ = (p:ℝ)⁻¹ := by
    simpa using WPrime.norm_mul_p (p := p) (1 : CPlus p)
  rw [map_natCast,hnorm]
  exact le_trans (by rw [exp_neg,exp_log (Ink.p_pos p)]) (exp_le_exp.mpr (neg_le_neg h))

/-- One forward or backward echo. -/
@[expose] def Pair (j : ℤ) (σ : K →+* CPlus p) (j' : ℤ) (σ' : K →+* CPlus p) : Prop :=
  (∃ i : ℕ, j' = j + i ∧ Advance σ σ' i) ∨
  (∃ i : ℕ, j = j' + i ∧ Advance σ' σ i)

theorem span_echo {j j' : ℤ} (hs : Small σ) (hs' : Small σ') (he : Pair j σ j' σ')
    {t : ℝ} (ht : 0 ≤ t) (h : (p:ℝ)^j * t ≤ log p) (h' : (p:ℝ)^j' * t ≤ log p) :
    ∃ r s, Ink.beta j' σ' =
      Ink.beta j σ * r + algebraMap _ _ (Ink.shade p t) * s := by
  apply span_shade j σ ht
  have hh {u : ℝ} (hu : u ≤ log p) : (p:ℝ)⁻¹ ≤ exp (-u) :=
    le_trans (by rw [exp_neg,exp_log (Ink.p_pos p)]) (exp_le_exp.mpr (neg_le_neg hu))
  rcases he with ⟨i,rfl,hi⟩ | ⟨i,rfl,hi⟩
  · have he := echo hs hs' hi j (Ink.beta (j+i) σ')
    rw [Ink.eval_beta,zero_sub,norm_neg,norm_pow] at he
    have hp := pow_ne_zero i p.2.ne_zero
    apply le_of_pow_le_pow_left₀ hp (exp_pos _).le
    rw [← exp_nat_mul, Nat.cast_pow,mul_neg,← mul_assoc,mul_comm ((p:ℝ)^i)]
    rw [zpow_add₀ (Ink.p_pos p).ne',zpow_natCast] at h'
    exact he.trans (hh h')
  · have he := echo hs' hs hi j' (Ink.beta j' σ')
    rw [Ink.eval_beta,zero_pow (pow_ne_zero i p.2.ne_zero),sub_zero] at he
    exact he.trans (hh h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Echo
