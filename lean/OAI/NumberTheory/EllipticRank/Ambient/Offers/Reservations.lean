module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Boxcar
public import OAI.NumberTheory.EllipticRank.Arrow.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096

namespace Advert
variable {z : Playhouse} (f : Advert z)

/-- Receipt in a view, using the prices on actual output masks. -/
structure Keeps (v : View) (k : z.Ticket) (e h : ℝˢ) : Prop where
  stamp : f.Print k
  rate : e ≤ₐ[v.level.v] (z.showing v).rate ((z.showing v).mask k)
  cost : (z.showing v).cost ((z.showing v).mask k) ≤ₐ[v.level.v] h

variable [PrismAPI] [z.OffBook]

@[internal] def look (e h : ℝˢ) : z.Ticket := f.index e h z.opened

theorem Stock.keeps {f : Advert z} {e h} (s : f.Stock e h) (v : View) :
    f.Keeps v (f.look e h) e h := by
  let k := f.look e h
  have a : z.rate k ≤ (z.showing v).rate ((z.showing v).mask k) + z.fader⁻¹ := by
    pstd; exact P.cast.quality.mask_rate _
  have b : (z.showing v).cost ((z.showing v).mask k) ≤ z.fee k + z.fader⁻¹ := by
    pstd; exact P.cast.quality.mask_cost _
  obtain ⟨_,p,l,r⟩ := s
  change e ≤ₐ[Ceiling.v] z.rate k at l
  change z.fee k ≤ₐ[Ceiling.v] h at r
  change f.Keeps v k _ _
  refine ⟨p, ?_, ?_⟩
  · trop only [l,a,z.fader_eq,v.range]
  · trop only [r,b,z.fader_eq,v.range]

end Advert

namespace Playhouse
variable (z : Playhouse) [PrismAPI] [z.OffBook]

@[internal] def cubeKey (x : ℝˢ) : z.Ticket :=
  (z.cube x).look x 0

@[internal] def cardKey (s : Slot) (x y : ℝˢ) (A : z.Col) : z.Ticket :=
  let f := z.card s x y A
  f.look (x+y-s.mu) (f.fare z.tab)

@[internal] def cartKey (c : Quote) (a : z.high.Cart) : z.Ticket :=
  (z.cart c a).look (z.cart c a).earn (z.high.cashBound c)

@[legal] theorem legal_cubeKey : Legal z.cubeKey := by legal
@[legal] theorem legal_cardKey : Legal z.cardKey := by legal
@[legal] theorem legal_cartKey : Legal z.cartKey := by legal

theorem cube_keeps (v : View) {x} (hx : z.Size x) :
    (z.cube x).Keeps v (z.cubeKey x) x 0 :=
  (z.cube_stock hx).keeps v

theorem card_keeps (v : View) {s x y A} (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y)
    (hA : z.Handy A) :
    (z.card s x y A).Keeps v (z.cardKey s x y A)
      (x+y-s.mu) ((z.card s x y A).fare z.tab) :=
  (z.card_stock hs hx hy hA).keeps v

theorem cart_keeps (sale : z.NilSale) (v : View)
    {c a} (hc : (z.raw v).Client c) (ha : (z.raw v).Filled c a) :
    (z.cart c a).Keeps v (z.cartKey c a) (z.cart c a).earn (z.high.cashBound c) :=
  (cart_stock sale hc ha).keeps v

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
