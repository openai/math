module
public import OAI.NumberTheory.EllipticRank.Rebase.Calibration
public import OAI.NumberTheory.EllipticRank.Rebase.Frost
public import OAI.NumberTheory.EllipticRank.Rebase.Suffix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

instance ember : HotPage b.paper where
  free_Y_mass hs hp hm := b.short_free hs hp hm
  resY_self hs hp hm := (b.sends_resY hs hp le_rfl hm).self (z.resY_self hs hp (b.valid hm))
  resY_comp hs ht hp hm hu :=
    ((b.sends_resY (hs.mono ht) hp hu hm).comp (b.sends_resY hs hp ht hm)).eq
      (b.sends_resY hs hp (hu.trans ht) hm) (z.resY_comp hs ht hp (b.valid hm) hu)
  resY_surj_canon hs ht hp := (b.sends_resY hs hp ht b.paper.valid_canon).surj
    (b.fy hs hp _) (b.fy (hs.mono ht) hp _) (b.syncU.res_canon hs hp ht)
  resY_surj_thick hs ht hp hm thick := by
    obtain ⟨i,j⟩ := HB.subset.mp ((Slot.le_def ..).mp ht).1
    exact (b.sends_resY hs hp ht hm).surj (b.fy hs hp _) (b.fy (hs.mono ht) hp _)
      ((b.syncU.hot hs hp (b.valid hm)).image ⟨i,j,thick⟩)
  resY_ey hs ht hp hx := ((b.sends_resY hs hp ht b.paper.valid_canon).comp
    (b.sends_ey hs hp hx)).eq (b.sends_ey (hs.mono ht) hp hx) (z.resY_ey hs ht hp (b.width hx))
  radY_on hs hp hm := fan (z.radY_on hs hp (b.valid hm)) (b.sends_radY hs hp hm)
  resY_radY hs ht hp hm a := ((b.sends_resY hs hp ht hm).comp (b.sends_radY hs hp hm a)).eq
    ((b.sends_radY (hs.mono ht) hp hm a).comp (b.sends_resY hs hp ht hm))
    (z.resY_radY hs ht hp (b.valid hm) a)
  radY_rank_mass hs hp hm c := ((b.fy hs hp _).shade (z.radY_on hs hp (b.valid hm))
    (b.sends_radY hs hp hm) c.2.1).trans (by
      rw [(b.syncU.hot hs hp (b.valid hm)).tight c,(b.syncL.hot hs hp (b.valid hm)).tight c,
        ← sub_mul,← mul_sub,mul_assoc]
      rfl)
  ey_surj hs hp hx h := (b.sends_ey hs hp hx).surj (b.ff (b.slim hx) hp) (b.fy hs hp _)
    (b.syncU.ey_eq hs hp (b.width hx) (b.near_le h))
  ey_vy hs hp j := ((b.sends_ey hs hp j.right).comp (b.sends_vy hp j)).eq
    ((b.sends_fly hs hp b.paper.valid_canon b.paper.valid_canon
      ((b.pass j).ok.flies ..)).comp (b.sends_ey hs hp j.left))
    (z.ey_vy hs hp (b.pass j))
  fly_one hs hp hm := (b.sends_fly hs hp hm hm (z.sub_refl ..)).self
    (z.fly_one hs hp (b.valid hm))
  fly_add hs hp hm hn a d := (b.sends_fly hs hp hm hn (z.flies_add a d)).eq
    ((b.sends_fly hs hp hm hn a).add (b.sends_fly hs hp hm hn d))
    (z.fly_add hs hp (b.valid hm) (b.valid hn) a d)
  fly_mul hs hp hm hn ho a d := (b.sends_fly hs hp hm ho (z.flies_mul a d)).eq
    ((b.sends_fly hs hp hn ho a).comp (b.sends_fly hs hp hm hn d))
    (z.fly_mul hs hp (b.valid hm) (b.valid hn) (b.valid ho) a d)
  resY_fly hs ht hp hm hn a := ((b.sends_resY hs hp ht hn).comp (b.sends_fly hs hp hm hn a)).eq
    ((b.sends_fly (hs.mono ht) hp hm hn (z.flies_res hs ht a)).comp (b.sends_resY hs hp ht hm))
    (z.resY_fly hs ht hp (b.valid hm) (b.valid hn) a)
  radY_fly hs hp hm hn f a := ((b.sends_radY hs hp hn a).comp (b.sends_fly hs hp hm hn f)).eq
    ((b.sends_fly hs hp hm hn f).comp (b.sends_radY hs hp hm a))
    (z.radY_fly hs hp (b.valid hm) (b.valid hn) f a)
  fly_mask_le hs hp hm U f := (b.sends_fly hs hp hm hm (z.flies_mask _ _ _ f)).central
    (fun D => z.fly_mask_le hs hp (b.valid hm) D f) U
  Y_off {s} h p m := by
    change ¬ z.Live s at h
    change (b.yTab s p m).1 = _
    rw [yTab, ite_eq_right h]
  powY_range_le hs hp hm k i := b.into_roll hs hp hm
    (z.powY_range_le hs hp (b.valid hm) k (b.near_le i))
  le_powY_range hs hp hm k i := b.suffix hs hp hm
    (z.le_powY_range hs hp (b.valid hm) k (b.near_le i))
  cost_canon hs hp := b.cost_zero hs hp
  cost_twist_mass hs hp hm he := b.twist_rate hs hp hm he
  dim_changeY_mass hs hp hm hn j := by
    rw [← b.invoice hs hp hm hn j,(b.short_free hs hp hn).dim]
    exact (sub_sub_cancel ..).symm

end Span

end OAI.NumberTheory.RankCircuits.Square
