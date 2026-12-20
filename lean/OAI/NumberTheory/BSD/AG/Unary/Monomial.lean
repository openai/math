module

public import OAI.NumberTheory.ShaFiniteness.Section.Operations
public import OAI.NumberTheory.RankCircuits.EC.Weierstrass
import OAI.NumberTheory.RankCircuits.EC.Coefficient

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open RankCircuits RankCircuits.EC Module

variable (E : Geo)

open Classical in
/-- Y-coordinate section in the same frame as `xS`. -/
@[expose] def yS (P : Pt) : ℂ := if P = 0 then -1 else E.T.y P

-- For sigmaS and xS these are as in SF.Sects_sigmaS / SF.Sects_xS.
theorem sigmaS_raise : raiseS E 1 1 sigmaS = E.T.sigma := by
  funext x
  rcases eq_or_ne (pr x) 0 with h | h
  · symm
    simp [raiseS_apply, sigmaS, h]
  · simp [raiseS_apply, sigmaS, h, E.T.lead_of_ne h]

theorem xS_raise : raiseS E 1 2 (xS E) = E.T.X := by
  funext x
  rcases eq_or_ne (pr x) 0 with h | h
  · rw [raiseS_apply, one_smul, E.T.lead_of_period h, E.T.X_period h, eps_sq h]
    simp [xS, h]
  · rw [raiseS_apply, one_smul, E.T.lead_of_ne h, E.T.X_of_ne h]
    simp [xS, h, mul_comm]

theorem yS_raise : raiseS E 1 3 (yS E) = E.T.Y := by
  funext x
  rcases eq_or_ne (pr x) 0 with h | h
  · rw [raiseS_apply, one_smul, E.T.lead_of_period h, E.T.Y_period h, pow_succ, eps_sq h]
    simp [yS, h]
  · rw [raiseS_apply, one_smul, E.T.lead_of_ne h, E.T.Y_of_ne h]
    simp [yS, h, mul_comm]

theorem Sects_yS : yS E ∈ Sects E 1 3 := by
  rw [mem_Sects, yS_raise]
  exact E.T.sec_Y

theorem covariant_yS (K) : Covariant (fun g => E.auto g) K (yS E) := by
  intro g hg P
  by_cases h : P = 0 <;>
    simp [yS, E.auto_y, map_eq_zero_iff _ (E.auto g).injective, h]

theorem feeS_yS (w P) : feeS E 1 3 w (yS E) P ≤ E.slack w ^ 5 := by
  rcases eq_or_ne P 0 with rfl | h
  · simpa [feeS, yS] using one_le_pow₀ (n := 5) (E.one_le_slack w)
  · rw [feeS, one_smul, yS, ite_eq_right h, green_of_ne E w h, mul_comm]
    exact (E.delta_xy ..).2

theorem yS_sq (P) :
    yS E P ^ 2 = xS E P ^ 3 + E.a * xS E P * sigmaS P ^ 4 + E.b * sigmaS P ^ 6 := by
  rcases eq_or_ne P 0 with rfl | h
  · simp [xS, yS, sigmaS]
  · simp [xS, yS, sigmaS, h]
    exact E.on h

private theorem pow_raise (m d : ℕ) (f) :
    raiseS E 1 (m*d) (f^m) = raiseS E 1 d f ^ m := by
  funext x
  simp [raiseS_apply, pow_mul', mul_pow]

variable (n : ℕ)

private def viaSect : Sects E 1 n ≃ₗ[ℂ] E.T.space n 0 :=
  (sectsEquiv E 1 n).trans (LinearEquiv.ofEq _ _ (by simp))

/-- The unary Weierstrass monomial basis (see `basisS_apply`). -/
def basisS : Basis (Weight n) ℂ (Sects E 1 n) :=
  Basis.ofEquivFun ((viaSect E n).trans (E.T.coeff n))

theorem basisS_expansion (f : Sects E 1 n) (x) :
    raiseS E 1 n f x = ∑ i, (basisS E n).repr f i * E.T.mon n i x := by
  rw [← Basis.equivFun_apply, basisS, Basis.equivFun_ofEquivFun]
  exact E.T.coeff_expansion (viaSect E n f) x

theorem basisS_raise (i) : raiseS E 1 n (basisS E n i).val = E.T.mon n i := by
  funext x
  rw [basisS_expansion, Basis.repr_self]
  simp [Finsupp.single_apply]

theorem basisS_apply (i) :
    (basisS E n i).val = sigmaS ^ (n-i.val) * xS E ^ xpow i * yS E ^ ypow i := by
  apply raiseS_injective E 1 n
  rw [basisS_raise]
  obtain ⟨le, ne⟩ := mem_weights.mp i.property
  have hw := weight_eq ne
  have : (n-i.val) * 1 + xpow i * 2 + ypow i * 3 = n := by omega
  conv_rhs =>
    arg 1
    arg 3
    rw [← this]
  rw [raiseS_mul, raiseS_mul, pow_raise, pow_raise, pow_raise, sigmaS_raise, xS_raise, yS_raise]
  rfl

theorem basisS_covariant (K i) : Covariant (fun g => E.auto g) K (basisS E n i).val := by
  rw [basisS_apply]
  intro g hg x
  simp only [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow,
    covariant_sigmaS E K g hg, covariant_xS E K g hg, covariant_yS E K g hg]

theorem basisS_covariant_iff (K) (f : Sects E 1 n) :
    Covariant (fun g => E.auto g) K f.val ↔ ∀ i, (basisS E n).repr f i ∈ K := by
  rw [← Basis.equivFun_apply, ← covariant_iff _ (basisS_covariant E n K)]
  simp only [LinearEquiv.symm_apply_apply]

theorem basisS_feeS (w i P) :
    feeS E 1 n w (basisS E n i).val P ≤ E.slack w ^ (2*n) := by
  obtain ⟨x, rfl⟩ := pr_surjective P
  rw [feeS_pr, basisS_raise, div_le_iff₀ (E.weight_pos ..), one_pow, one_mul]
  exact E.mon_bound w i.property x

theorem basisS_coeff_bound (w : World) (f : Sects E 1 n) {A : ℝ}
    (h : ∀ P, feeS E 1 n w f P ≤ A) (i) :
    w.v ((basisS E n).repr f i) ≤ E.slack w ^ (4*n+2) * A := by
  apply E.coeff_bound w ((basisS E n).repr f) _ i
  intro x
  have := h (pr x)
  rwa [feeS_pr, one_pow, one_mul, basisS_expansion] at this

end OAI.NumberTheory.ShaFiniteness
