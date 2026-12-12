module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Detection
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Separation

/-! High beams near normalized parameters. -/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds Nonstandard.RealAPI

private theorem overtakes [M : World] [Arith M] {v B t : ★ ℝ}
    (hv : Huge v) (p : Poly v B) (ht : Huge t) : B < v^t := by
  obtain ⟨n,le⟩ := p
  rw [← rpow_natCast] at le
  exact le.trans_lt (rpow_lt_rpow_of_exponent_lt hv.one_lt (ht n))

/-- Underspill from huge t to a limited t for a separation exponent. -/
private theorem spark :
    ∀ᵂ M, ∀ {v : ★ ℝ}, Huge v → ∀ {i : Ix} {a : Space i}, Lit v a →
      ∀ D, Poly v D →
      ∃ t : ★ ℝ, Limited t ∧ 2 ≤ t ∧ D ≤ v^t ∧ ☆(Separates a ((t^2)⁻¹) (v^t)) := by
  eventually M =>
  intro v hv i a lit D hD
  by_contra fail
  obtain ⟨t,ht⟩ : ∃ t : ★ ℝ, ∀ n : ℕ, n < t ∧
      ¬ (2 ≤ t ∧ D ≤ v^t ∧ ☆(Separates a ((t^2)⁻¹) (v^t))) := by
    saturate
    intro s
    exact ⟨(s.sup id + 1 : ℕ), fun n hn => ⟨Nat.cast_lt.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn)),
      fun h => fail ⟨_,Limited.natCast _,h⟩⟩⟩
  have h : Huge t := fun n => (ht n).1
  refine (ht 0).2 ⟨((Limited.ofNat 2).lt h).le,(overtakes hv hD h).le,?_⟩
  suffices ∀ p : ZPoly i, ☆(p ≠ 0 ∧ SizeBound ((v^t)^((t^2)⁻¹)) p) →
      sExp (-((v^t)^(1-(t^2)⁻¹))) < ☆(‖MvPolynomial.aeval a p‖) by
    transfer [this]
    exact fun p ne size => this p ⟨ne,size⟩
  intro p hp
  have nt := h.ne_zero
  have ew : t*(t^2)⁻¹ = t⁻¹ := by field_simp
  have high : Huge (t*(1-(t^2)⁻¹)) := by
    rw [mul_sub,mul_one,ew]
    exact h.sub_limited h.inv.limited
  let T := (v^t)^((t^2)⁻¹)
  have e : T = v^(t⁻¹) := by rw [← ew,rpow_mul hv.nonneg]
  obtain ⟨B,b,hb⟩ := lit (T:=T)
    (e.symm ▸ h.inv.subpower_rpow hv)
    (by rw [e]; simpa [rpow_zero] using rpow_le_rpow_of_exponent_le hv.one_le
                              (inv_nonneg.mpr h.nonneg)) p (by unfold T; transfer [hp]; exact hp)
  rw [← rpow_mul hv.nonneg]
  exact lt_of_lt_of_le (exp_lt_exp.mpr (neg_lt_neg (overtakes hv b high))) hb

private theorem compress :
    ∀ᵂ M, ∀ {K ξ D H ρ C : ★ ℝ},
      Huge K → D^2 ≤ K → st ξ ∈ Set.Ioo 0 1 →
      1 ≤ H → 0 < ρ → SafeBill C → H ≤ C*K^(1-ξ)*ρ →
      ∃ k η, D ≤ k ∧ RadiusBounds k η K H ρ := by
  eventually M =>
  rintro K ξ D H ρ C big d ⟨pos,lt⟩ hH hρ c bound
  let η := ξ/4
  have s4 : 0 < st (4:★ ℝ) := by norm_num
  have lx := limited_of_st_ne_zero pos.ne'
  have sy : st η = st ξ/4 := by
    simpa using lx.st_div (not_tiny_of_st_ne_zero s4.ne')
  have sp : 0 < st η := sy.trans_gt (by positivity)
  have l := limited_of_st_ne_zero sp.ne'
  have yp := pos_of_st_pos sp
  have xl : ξ < 1 := by
    by_contra! ge
    exact not_le.mpr lt (by simpa using Limited.one.st_mono lx ge)
  let k := K^(1-η)
  have g : Huge (K^η) := big.rpow_of_st sp
  have hk : Huge k := big.rpow_of_st (by rw [Limited.one.st_sub l,st_one,sy]; linarith)
  have kp := hk.pos
  have b := big.one_le
  refine ⟨k,η,?_,hk,l,⟨sp, by rw [sy]; linarith⟩,fun n => ?_,hH,hρ,?_⟩
  · apply le_of_sq_le_sq _ kp.le
    refine d.trans ?_
    unfold k
    rw [← rpow_natCast, ← rpow_mul big.nonneg]
    simpa [rpow_one] using rpow_le_rpow_of_exponent_le b
      (show 1 ≤ (1-η)*(2 : ℕ) by unfold η; push_cast; linarith)
  · refine (mul_le_mul_of_nonneg_right (g n).le kp.le).trans ?_
    unfold k; rw [← rpow_add big.pos,add_sub_cancel,rpow_one]
  · intro A h
    by_cases hp : 0 ≤ A
    · have poly : Poly K k :=
        Poly.self.rpow (Limited.one.sub l) big.nonneg (by unfold η; linarith) big
      have le := ((h.trans poly hk.nonneg big).mul (c.limited.subpower big) hp big).lt_rpow big sp
      calc
        _ ≤ A*(C*K^(1-ξ)*ρ) := mul_le_mul_of_nonneg_left bound hp
        _ = ρ*((A*C)*K^(1-ξ)) := by ring
        _ ≤ ρ*((K^η)*K^(1-ξ)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right le.le (rpow_nonneg big.nonneg _)) hρ.le
        _ ≤ _ := by
          unfold k
          rw [← rpow_add big.pos,← rpow_mul big.nonneg]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le b
            (by unfold η at *; nlinarith only [yp])) hρ.le
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hp).le
        (zero_le_one.trans hH)) (mul_nonneg hρ.le (rpow_nonneg kp.le _))

public theorem shining : ∀ᵂ M, ProbeEstimates := by
  eventually M =>
  intro v hv i hi a ha lit D hD
  obtain ⟨t,lt,t2,d,sep⟩ := ‡spark hv lit _
    ((Poly.self.max hD).pow (hv.nonneg.trans (le_max_left ..)) 2 hv)
  let K := v^t
  let n := ☆(Fintype.card i.α)
  let E := ☆(drag n)
  let κ := (t^2)⁻¹
  let ξ := κ/E
  have e : SafeBill E := ‡budget_drag n hi
  have e1 : 1 ≤ E := by unfold E; transfer; exact drag_ge _
  have se : 1 ≤ st E := by simpa using Limited.one.st_mono e.limited e1
  have t' : 2 ≤ st t := by simpa using (Limited.ofNat 2).st_mono lt t2
  have big : Huge K := hv.rpow_of_st (by linarith)
  have sk : st κ = (st t ^ 2)⁻¹ := by rw [st_inv, lt.st_pow]
  have skp : 0 < st κ := sk.trans_gt (by positivity)
  have sx : st ξ ∈ Set.Ioo 0 1 := by
    rw [(limited_of_st_ne_zero skp.ne').st_div
      (not_tiny_of_st_ne_zero (by positivity : st E ≠ 0))]
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr
      (sk.trans_lt ((inv_lt_one_of_one_lt₀ (by nlinarith only [t'])).trans_le se))⟩
  have c : SafeBill ☆(overhead n) := ‡budget_overhead n hi
  obtain ⟨H,hH,ρ,hρ,w,b⟩ : ∃ H ≥ (1 : ★ ℝ), ∃ ρ > (0 : ★ ℝ),
      ☆(Packets (omega a (2*K)) H ρ) ∧ H ≤ ☆(overhead n) * K^(1-ξ) * ρ := by
    have h := big.one_le
    have xp := pos_of_st_pos sx.1
    have kl : κ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith only [t2])
    have high := (c.limited.lt (big.rpow_of_st sx.1)).le
    revert h xp kl high
    unfold ξ K E n κ
    transfer [ha,sep]
    exact fun h xp kl high => focusHead ha sep h xp rfl kl high
  obtain ⟨k,η,both,f⟩ := ‡compress big d sx hH hρ c b
  exact ⟨k,η,K,H,ρ,(max_le_iff.mp both).1,(max_le_iff.mp both).2,f,w⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
