module
public import OAI.NumberTheory.EllipticRank.Rebase.Spread
public import OAI.NumberTheory.EllipticRank.Rebase.Sky
public import OAI.NumberTheory.RankCircuits.HX.BarSaturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} [C.Rolls]
variable {X Y : C.Obj} {U : X.Sub} {V : Y.Sub}

/-- Index invariance through a square of near-full maps. -/
theorem tilt
    {B k m} (fx : X.Free B k) (fy : Y.Free B k) (fu : U.Free B m) (fv : V.Free B m)
    {f : X ⟶ₕ X} {g : Y ⟶ₕ Y} {a : X ⟶ₕ Y}
    (e : g.comp a = a.comp f)
    (a' : a.image U ≤ V) (g' : g.image V ≤ V)
    (hf : X.rollIm (B/2) ≤ f.range)
    (hg : Y.rollIm (B/2) ≤ g.range) (ha : Y.rollIm (B/2) ≤ a.range) :
    V.leak g.range = U.leak f.range := by
  have e' : g.image a.range = a.image f.range := by
    rw [Hom.range, ← Hom.image_comp,e,Hom.image_comp,Hom.image_top]
  have h := Hom.tiling fy fy fv fv hg g'
    (show Y.rollIm (B - B/2) ≤ a.range by rwa [show B-B/2=B/2 by ring])
  rw [e',Hom.tiling fx fy fu fv ha a'
    (show X.rollIm (B-B/2) ≤ f.range by rwa [show B-B/2=B/2 by ring])] at h
  linarith

end

namespace Plates
variable (z : Plates true) [Rooted z]
variable {s p m n} (hs : z.Live s) (hp : z.Has p)
variable (hm : z.Valid m) (hn : z.Valid n)
include hs hp hm

theorem pow_half {e} (he : z.Seat e) :
    (z.Y s p m).rollIm (z.B/2) ≤ (z.powY s p m e).range := by
  have : m.flag ≤ 1 := by rw [Mode.flag]; split <;> norm_num
  rw [show z.B/2 = z.G.res (z.bar/2) by unfold Params.B; rtrop]
  exact z.le_powY_range hs hp hm (by trop) (by trop)

theorem res_pow {t} (ht : t ≤ s) (e) :
    (z.resY s t p m).image (z.powY s p m e).range ≤ (z.powY t p m e).range := by
  rw [Hom.range,← Hom.image_comp,z.resY_powY hs hp hm ht, Hom.image_comp]
  exact Hom.image_le_range ..

include hn

theorem change_half (j : z.Sub s p m n) :
    (z.Y s p n).rollIm (z.B/2) ≤ (z.changeY s p m n).range := by
  let d := z.gapBill s p n m
  apply le_trans (z.pow_half hs hp hn (e := d) (z.mod_gapBill hs hp hn hm))
  have t : z.FliesV s p n m (z.powMat p d) :=
    z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)
  have h : _ = z.powY s p n d := z.changeY_fly hs hp hn hm hn j t
  rw [← h,Hom.range,Hom.image_comp]
  exact Hom.image_le_range ..

end Plates

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)

theorem ratio_bound {s p m} (hs : z.Live s) (hp : z.Has p)
    (hm : z.Valid m) (r : m.IsRatio)
    {e} (he : z.Seat e) :
    b.amount * z.G.res (z.fare p e * s.nu) ≤ b.spread (z.powY s p m e).range := by
  have funds : 0 ≤ z.fare p e := by trop [show 0 ≤ ((e:ℤˢ):ℝˢ) by standardize; positivity]
  rw [Scale.res_mul (by trop) (by trop),← mul_assoc]
  refine Slot.tighten (by trop) (fun t => b.spread (z.powY t p m e).range)
    (mul_nonneg b.amount_nonneg (by rtrop)) ?_ ?_
  · intro t l r i j
    have ht := hs.mono i.le
    exact b.split_spread ht hp hm j
      (z.res_pow ht hp hm j.left.le e) (z.res_pow ht hp hm j.right.le e)
  intro t i
  have ht := hs.mono i.le
  have sfx : (z.powY t p m e).range ≤
      (z.Y t p m).rollIm (z.G.res (z.fare p e * t.b⁻¹)) :=
    z.powY_range_le ht hp hm (by trop) (by
      rw [Mode.flag,ite_eq_left r,mul_zero,sub_zero,mul_assoc,
        inv_mul_cancel₀ t.b_pos.ne',mul_one]
      trop)
  rw [show b.amount * z.G.res (z.fare p e) * z.G.res (t.mu/t.b) =
      z.G.res (z.fare p e * t.b⁻¹) * (z.mass b.U * z.G.res t.mu - z.mass b.L * z.G.res t.mu) by
    rw [div_eq_mul_inv,Scale.res_mul (by trop) (by trop),Scale.res_mul (by trop) (by trop)]
    unfold amount
    ring]
  exact spread_roll (z.knot_mono b.le ..) (z.free_Y_mass ht hp hm)
    (b.syncL.free_knot ht hp _) (b.syncU.free_knot ht hp _)
    (mul_le_mul_of_nonneg_right (z.mass_mono b.le) (by rtrop))
    (by unfold Params.B; rtrop) (inf_le_right.trans sfx)

end Span

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p m} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
include u hs hp hm

/-- Power quotient length on binding (image of binding in quotient). -/
theorem pow_cost {e} (he : z.Seat e) :
    (z.knot U s p m).leak (z.powY s p m e).range = z.mass U * z.G.res (z.fare p e * s.nu) := by
  have hr := z.valid_ratio.twist (z.mod_gapBill hs hp z.valid_ratio hm)
  have j := z.sub_gapBill s p .ratio m
  refine (tilt (z.free_Y_mass hs hp hr) (z.free_Y_mass hs hp hm)
    (u.free_knot hs hp _) (u.free_knot hs hp _)
    (z.powY_fly hs hp hr hm j e) (u.fly hs hp hr hm j)
    (u.fly hs hp hm hm (z.flies_pow ..))
    (z.pow_half hs hp hr he) (z.pow_half hs hp hm he) (z.change_half hs hp hr hm j)).trans ?_
  refine u.exact_if_spread (z.powY s p _ e).range ?_
    (fun b => b.ratio_bound hs hp hr (by simp [Mode.IsRatio]) he)
  rw [Sub.top_leak, z.dim_powY hs hp hr he,(z.free_Y_mass hs hp hr).dim]
  ring

end Sync

end OAI.NumberTheory.RankCircuits.Square
