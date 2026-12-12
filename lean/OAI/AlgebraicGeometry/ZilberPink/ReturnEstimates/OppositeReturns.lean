module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Opposite
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.TwoSided
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.DepthBound
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ProbeOutput
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.DetectionProof

/-! Opposite packets conclusion. -/

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard

open Real in
private lemma squeeze {D k : ℝ} (high : D^2 ≤ k)
    {z w : ℂ} (either : z = w ∨ z = w⁻¹)
    (gap : exp (-D) ≤ ‖w‖) (small : ‖w‖ ≤ 1) :
    exp (-√k) ≤ ‖z‖ ∧ ‖z‖ ≤ exp (√k) := by
  have l : D ≤ √k := le_sqrt_of_sq_le high
  have lo := (exp_le_exp.mpr (neg_le_neg l)).trans gap
  have hi := one_le_exp (sqrt_nonneg k)
  rcases either with rfl|rfl
  · exact ⟨lo,small.trans hi⟩
  rw [norm_inv]
  exact ⟨(lo.trans small).trans
      ((one_le_inv₀ ((exp_pos _).trans_le gap)).mpr small),
    by simpa [exp_neg] using one_div_le_one_div_of_le (exp_pos _) lo⟩

public theorem opposite : Opposite := by
  unfold Opposite
  eventually M =>
  have := ‡book
  intro u hu z hz
  obtain ⟨w,small,e⟩ : ∃ w : ★ ℂ, cnorm w ≤ 1 ∧ (z = w ∨ z = w⁻¹) := by
    transfer
    rcases le_total ‖z‖ 1 with h|h
    exacts [⟨z,h,.inl rfl⟩,⟨z⁻¹,by rw [norm_inv]; exact inv_le_one_of_one_le₀ h,.inr (inv_inv _).symm⟩]
  have no : ¬ PolyCost u w := by
    intro pay
    apply hz
    rcases e with rfl|rfl
    exacts [pay, pay.inv (soundPoly hu)]
  have ne : w ≠ 0 := fun h => no (h.symm ▸ Paid.zero (soundPoly hu))
  obtain ⟨v,D,hv,uv,lit,pd,one,gap⟩ : FlagInterpolation u w :=
    by_cases (‡beacon hu no ne) (‡signal hu ne)
  have hi : StdArity rayIx := standard_one.of_le (by transfer; exact Fintype.card_fin 1 |>.le)
  have norm : ☆(‖ray w‖ ≤ 3 ∧ ∀ j, 1 ≤ (ray w j).im) := by
    transfer [small]
    have b := shifted (w^2) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) small)
    exact ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun _ => b.1),fun _ => b.2⟩
  obtain ⟨k,η,K,H,ρ,vk,high,flash,hp⟩ :=
    ‡shining hv hi (rayPt w) (by transfer [norm]; exact norm)
      lit (pd.pow (zero_le_one.trans one) 2 hv)
  have both : sExp (-(sSqrt k)) ≤ cnorm z ∧ cnorm z ≤ sExp (sSqrt k) := by
    transfer [high,e,gap,small]
    exact squeeze high e gap small
  refine ⟨k,η,sExp (-(K/2)),flash.huge,
    uv.trans (Poly.self.of_le vk) hv.nonneg flash.huge,flash.limited,flash.interior,
    fun n => ?_,both.1,both.2,?_⟩
  · have l := flash.far (2*n)
    push_cast at l
    exact RealAPI.exp_le_exp.mpr (by linarith only [l])
  intro E fd im sub
  have slack : 8*D ≤ K := by
    have le : D ≤ k := (le_self_pow₀ one (by decide)).trans high
    refine (mul_le_mul_of_nonneg_left le (by norm_num : (0:★ ℝ) ≤ 8)).trans ?_
    simpa using flash.far 8
  have pay := flash.saves ((Subpower.ofNat flash.huge 8).mul sub (by norm_num) flash.huge)
  have ht := flash.height
  have pos := flash.mass
  transfer [fd,e,gap,one,slack,ht,pos,hp,im,pay]
  exact twoSided e gap one slack ht pos hp im pay

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
