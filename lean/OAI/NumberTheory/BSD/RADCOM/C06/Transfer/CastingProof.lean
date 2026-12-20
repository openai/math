module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Cast
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Generate
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PadWall
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PadSteps
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.StateBasic
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Realize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Connectivity
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Cost

/-!
# Critical splitting for padded prices; Casting service
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP Connectivity

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable [PacketRF.Transport] [WallDetTheory] {d : State W P E}

private theorem cost (M : Meter W) (h : d.Valid 1) {D} (width : Width D) (t) :
    (d.atWidth M D).cost t = (d.ob D).rk * (d.play M).cost t := by
  obtain ⟨s,A,a,rfl⟩ := width.occurs.exists
  have w := (h.basic s).wall
  have valid {X} (x : (WallDom.rat s).Valid X) := h.atWidth M (offset_width x)
  by_cases pd : A.PosDefOn s
  swap
  · rw [show (d.ob _).rk = 0 from Ob.rk_eq_zero.mpr (w.zero_of_not_posDef a pd), zero_mul]
    refine Rep.cost_zero _ (valid a) (fun l => ?_) t
    obtain ⟨_,std⟩ := h.std M s l
    exact Ob.rk_eq_zero.mpr (std.zero_of_not_posDef a pd)
  refine Splits.eq (f := fun X => (d.atWidth M (offset s X)).cost t)
    (g := fun X => (d.ob (offset s X)).rk * (d.play M).cost t) ?_ ?_ ?_ a pd
  · intro X p q x pos hp hq alt e
    exact Rep.cost_copair (valid (x.back hp)) (valid (x.back hq)) (valid x)
      (h.into M x hp) (h.into M x hq)
      (fun l => by
        obtain ⟨_,std⟩ := h.std M s l
        exact std.split x pos hp hq alt e)
      t
  · intro X p q x pos hp hq alt e
    have dc := WallDom.rat_closed s
    have on := (w.typed.into dc x hp).copair (w.typed.into dc x hq)
    have rank := (w.split x pos hp hq alt e).rk_eq
    rw [on.src,on.tgt,Ob.rk_plus] at rank
    dsimp only
    rw [← add_mul]
    exact congrArg (· * _) rank.symm
  · simp [offset,State.atWidth_zero,h.rk_zero]

public theorem casting : Casting where
  cost := cost
  generate := generates_base

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
