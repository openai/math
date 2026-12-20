module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.ProjRight
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Inherited
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Realize
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength

/-!
# Base lanes are stars
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet


public theorem foundation [PacketRF.Transport] : Foundation where
  star := by
    intro W _ _ _ _ _ P _ E M d C _ _ _ r π k x hd _ sharp hx
    rintro _ ⟨l,eq,rfl⟩
    let e := (Lane.arity l.1).up
    let Y := M.coeff.ob l.2
    have stack (A) : Lane.stack l.1 A = A.ren e := by rw [Lane.stack,eq,zero_add]
    have base : x.Inherits (r.ob l) (d.right Y) (π.right Y) Y.rk e := by
      refine ⟨by simpa using hd.right Y, sharp.right hd Y,⟨?_,?_⟩,?_⟩
      · intro A v
        have h : Realizes (k.pad A) r _ := (hx.pads v).rep
        refine (h.ob l).trans ?_
        change d.ob (Lane.stack l.1 A) ⋆[W.ract P] Y = _
        rw [stack]; rfl
      · intro u hu A v
        refine (hx.step hu v l).trans ?_
        rw [State.atStep,stack]; rfl
      · intro A v ha hv B w g b
        rw [hx.view ha hv,atView,stack]; rfl
    refine base.star ?_ (hd.cash_right Y M)
    have h := (hx.pads Width.zero).rk (r.ob l)
    have o := base.agree.ob Width.zero
    change (k.pad 0).ob (r.ob l) = d.ob ((0 : HMat ℕ).ren e) ⋆[W.ract P] Y at o
    rw [o, HMat.ren_zero,Action.rk_star,hd.rk_zero,one_mul,mul_one] at h
    exact h.symm

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
