module
public import OAI.NumberTheory.EllipticRank.Rebase.Approx
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

def liftBill (s p m n) := z.sepBill s p + z.gapBill s p n m

theorem seat_liftBill {s p m n} (hs : z.Live s) (hp : z.Has p)
    (hm : z.Valid m) (hn : z.Valid n) : z.Seat (z.liftBill s p m n) := by
  rw [Seat,liftBill, show ((z.sepBill s p + z.gapBill s p n m : ℕˢ):ℤˢ) =
    z.sepBill s p + (z.gapBill s p n m : ℤˢ) by standardize; simp, z.load_add]
  trop [z.mod_gapBill hs hp hn hm]

end Params

namespace Plates
variable (z : Plates true) [Rooted z]

/-- Criterion upstairs: canonical flight preserving double-bar bindings. -/
structure Sky (s p a) : Prop where
  flies : z.Flies s p .canon .canon a
  keeps {U} (u : Sync z U) :
    (z.air.fly₂ s p a).image (z.knot₂ U s p) ≤ z.knot₂ U s p

variable {s p} (hs : z.Live s) (hp : z.Has p)
include hs hp

theorem sky_cleared {a} (h : z.OkLocal a) :
    z.Sky s p (z.vertical p (z.powMat p (z.sepBill s p)) * a) :=
  ⟨z.flies_cleared h s, fun u => u.cleared hs hp h⟩

theorem sky_pow (e : ℕˢ) : z.Sky s p (z.vertical p (z.powMat p e)) :=
  ⟨z.flies_pow .., fun u => by
    rw [z.air_power hs hp]
    exact u.ver₂ hs hp (z.ok_powMat ..)⟩

theorem sky_res {a} (h : z.Sky s p a) {t} (ht : t ≤ s) : z.Sky t p a := by
  refine ⟨z.flies_res hs ht h.flies, fun u => ?_⟩
  rw [← u.res₂ hs hp ht,← Hom.image_comp,
    ← z.breeze.fly₂_res hs hp ht h.flies,Hom.image_comp]
  exact Hom.image_mono _ (h.keeps u)

theorem climb {m n a} (h : z.Flies s p m n a) :
    let e := z.liftBill s p m n; z.Sky s p (z.vertical p (z.powMat p e) * a) := by
  let g := z.gapBill s p n m
  unfold Params.liftBill
  dsimp only
  rw [show ((z.sepBill s p+g:ℕˢ):ℤˢ) = z.sepBill s p + (g:ℤˢ) by standardize; simp,
    z.powMat_add,z.vertical_mul,z.mul_assocL]
  apply z.sky_cleared hs hp
  have ok := z.flies_ok (z.flies_to_sub (z.sub_gapBill ..)
    (z.flies_mul (z.flies_twist s p n g) h))
  rwa [sub_self,z.powMat_zero,z.vertical_one,z.one_mulL] at ok

end Plates

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p} (hs : z.Live s) (hp : z.Has p)
include u hs hp

theorem fly_sky {m n a} (hm : z.Valid m) (hn : z.Valid n) (h : z.Flies s p m n a)
    (k : z.Sky s p a) :
    (z.fly s p m n a).image (z.knot U s p m) ≤ z.knot U s p n :=
  (z.breeze.pour_fly hs hp z.zero_seat hm hn k.flies h).drip_le (k.keeps u)

theorem twist_pow {m} {e : ℕˢ} (hm : z.Valid m) (hn : z.Valid (m.twist e)) :
    (z.verY s p m (m.twist e) (z.powMat p e)).image (z.knot U s p m) =
      z.knot U s p (m.twist e) := by
  apply Sub.eq_of_le_of_dim_ge (u.fly_sky hs hp hm hn (z.flies_twist ..) (z.sky_pow hs hp e))
  rw [(z.verY_twist hs hp hm hn).1.dim_image,
    (u.free_knot hs hp _).dim,(u.free_knot hs hp _).dim]

/-- Local covariance on single-bar slot bindings in the various modes. -/
theorem fly {m n a} (hm : z.Valid m) (hn : z.Valid n) (h : z.Flies s p m n a) :
    (z.fly s p m n a).image (z.knot U s p m) ≤ z.knot U s p n := by
  have k := z.climb hs hp h
  have hv := hn.twist (z.seat_liftBill hs hp hm hn)
  let e := z.liftBill s p m n
  rw [← (z.verY_twist hs hp hn hv).1.preimage_image (z.knot U s p n),
    u.twist_pow hs hp hn hv, ← Hom.image_le, ← Hom.image_comp]
  have f := u.fly_sky hs hp hm hv (z.flies_mul (z.flies_twist ..) h) k
  rwa [z.fly_mul hs hp hm hn hv (z.flies_twist ..) h] at f

end Sync

end OAI.NumberTheory.RankCircuits.Square
