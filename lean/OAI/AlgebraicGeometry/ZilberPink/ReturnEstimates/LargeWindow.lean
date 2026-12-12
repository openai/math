module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnWindows
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ScalarCost
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReciprocalBall
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReciprocalIndep
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ProbeBound
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.DetectionProof

/-! The high beam. -/

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

public theorem largeWindow : ∀ᵂ M, LargeWindow := by
  eventually M =>
  have := ‡book
  intro v hv i hi z free pay D hD q sub q1
  obtain ⟨c,d,a,hc,hd,f,norm⟩ :
      ∃ c d a : Space i, ☆(Signs c) ∧ ☆(∀ j, d j = blue) ∧
        ☆(Flip c d z a) ∧ ☆(‖a‖ ≤ 3 ∧ ∀ j, 1 ≤ (a j).im) := by
    transfer
    obtain ⟨_,_,s,f,h⟩ := choose_flip z
    exact ⟨_,_,_,s,fun _ => rfl,f,h⟩
  have cp : Pays .small c := fun j => smallCost_of_fits
    (by transfer [hc]; exact cost_sign (hc _)) Limited.one Limited.zero
  have dp : Pays .small d := fun j => smallCost_of_fits
    (by transfer [hd]; rw [hd]; exact cost_blue) (Limited.ofNat 2) (Limited.ofNat 2)
  have free' := ‡free_flip (strongLow hv) hi
    (fun j => SmallCost.low (cp j) hv) (fun j => SmallCost.low (dp j) hv) f free

  have g := strongPoly hv
  obtain ⟨b,e⟩ : ∃ b : Space i, ☆(b = a-d) := by transfer; simp
  have bp : Pays (.poly v) b := by
    intro j
    rw [show atIdx b j = (atIdx z j - atIdx c j)⁻¹ by
      transfer [f,e]; rw [e,Pi.sub_apply,f.formula,add_sub_cancel_right]]
    exact ((pay j).sub (SmallCost.poly (cp j) hv) g.toSound).inv g.toSound
  have ap : Pays (.poly v) a := by
    intro j
    rw [show atIdx a j = atIdx b j + atIdx d j by transfer [e]; simp [e]]
    exact (bp j).add (SmallCost.poly (dp j) hv) g.toSound
  obtain ⟨t,r,ht,hr,t1,tr,hb⟩ := (‡Pays.request g.toSound hi bp).get g
  let B := t*r
  have b1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le t1 (t1.trans tr)
  have pb : Poly v B := g.mix ht hr (zero_le_one.trans t1)
  have gap : ☆(∀ j, Real.exp (-B) ≤ ‖a j - blue‖) := by
    unfold B
    transfer [hd,f,e,hb]
    intro j
    rw [← hd j]
    subst b
    exact (hb j).le_norm (f.symm.unit j).ne_zero
  obtain ⟨k,η,K,H,ρ,vk,lt,flash,w⟩ :=
    ‡shining hv hi a norm (‡lamp hv hi free' ap) (hD.max pb)

  let C := ☆(inversionLoss (Fintype.card i.α))
  have cost : Subpower v C :=
    (soundLow hv).wide.lower ((soundLow hv).wide.add (soundLow hv).wide.one
      ((soundLow hv).mul ((soundLow hv).wide.standard hi)
        ((soundLow hv).wide.ofNat 5) (by transfer; positivity)))
      (by unfold C; transfer; unfold inversionLoss; positivity)
      (by unfold C; transfer; exact le_rfl)
  refine ⟨k,η,K/2,C*H,ρ,flash.huge,(max_le_iff.mp lt).1,
    flash.limited,flash.interior,fun n => ?_,flash.mass,?_,?_⟩
  · have l := flash.far (2*n)
    push_cast at l
    linarith only [l]
  · rw [← mul_assoc]
    have cheap := (sub.pow (zero_le_one.trans q1) 3 hv).mul cost (by positivity) hv
    exact flash.saves (cheap.trans (Poly.self.of_le vk) hv.nonneg flash.huge)
  · have high : 4*B ≤ K :=
      (mul_le_mul_of_nonneg_left (max_le_iff.mp lt).2 (by norm_num)).trans
        (by simpa using flash.far 4)
    unfold C
    transfer [hc,hd,f,gap,b1,high,w]
    exact reaches_back hc ((funext hd) ▸ f) gap b1 high w

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
