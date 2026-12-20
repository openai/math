module

public import OAI.NumberTheory.EllipticRank.Inv.Book
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

macro "price_blend" : tactic =>
  `(tactic| (try dsimp only [Joint.Adds,SlotList.total,Db.rebate,Coupon.ask,Db.proj,
      Db.minusK,Db.minusI,Db.diff,Db.rkey,Db.rate,Db.ent,Db.cost,Blend.of])
    <;> do_blend)

variable {E : P.Extra} {B : P.Book} {p q : P.Table}
variable (m : Blend)

theorem Blanket.blend (l : P.Blanket p) (r : P.Blanket q) :
    P.Blanket (m.of p q) where
  mono c v _ _ _ _ h := by apply m.le (l.mono c v h) (r.mono c v h) <;> price_blend
  reindex e v s t := by apply m.eq (l.reindex e v s t) (r.reindex e v s t) <;> price_blend
  bound v A _ h c := by apply m.abs (l.bound v A h c) (r.bound v A h c) <;> price_blend
  fresh a := by apply m.abs (l.fresh a) (r.fresh a) <;> price_blend

theorem local_blend {c e} (l : Db.Local p c e) (r : Db.Local q c e) :
    Db.Local (m.of p q) c e where
  zero v := by apply m.eq (l.zero v) (r.zero v) <;> price_blend
  stitch h := by apply m.le (l.stitch h) (r.stitch h) <;> price_blend
  scale k hk s t := by apply m.eq (l.scale k hk s t) (r.scale k hk s t) <;> price_blend
  upper h := by apply m.le (l.upper h) (r.upper h) <;> price_blend

theorem Prices.blend {a} (l : Prices E a p) (r : Prices E a q) :
    Prices E a (m.of p q) where
  supports c h := local_blend m (l.supports c h) (r.supports c h)
  cap t h := by apply m.le (l.cap t h) (r.cap t h) <;> price_blend
  abs_self t h := by apply m.le (l.abs_self t h) (r.abs_self t h) <;> price_blend
  extra := m.mem (convex_convexHull ..) l.extra r.extra

theorem Cut.blend {f} (l : Cut p f) (r : Cut q f) :
    Cut (m.of p q) f where
  proj := by apply m.abs (l.proj) (r.proj) <;> price_blend
  rate := by apply m.abs (l.rate) (r.rate) <;> price_blend
  abs_ker := by apply m.le (l.abs_ker) (r.abs_ker) <;> price_blend
  abs_img := by apply m.le (l.abs_img) (r.abs_img) <;> price_blend

theorem Joint.Adds.blend {j} (l : Joint.Adds p j) (r : Joint.Adds q j) :
    Joint.Adds (m.of p q) j := by
  apply m.abs l r <;> price_blend

theorem Cap.blend {u v : P.C.Tok → ℝ} (l : P.Cap u) (r : P.Cap v) :
    P.Cap (m.of u v) where
  nn t := by apply m.le (l.nn t) (r.nn t) <;> price_blend
  le t := by apply m.le (l.le t) (r.le t) <;> price_blend
  offer k := by apply m.le (l.offer k) (r.offer k) <;> price_blend

/-- Blend tables satisfying the quote laws. -/
theorem Book.Quoted.blend (l : B.Quoted E p) (r : B.Quoted E q) :
    B.Quoted E (m.of p q) where
  blanket := l.blanket.blend m r.blanket
  menu h := (l.menu h).blend m (r.menu h)
  cut h := (l.cut h).blend m (r.cut h)
  joint h := (l.joint h).blend m (r.joint h)

/-- Payoffs affine in block prices. -/
theorem Trade.payoff_blend (t : P.Trade) :
    m.Mix (t.payoff p) (t.payoff q) (t.payoff (m.of p q)) := by
  cases t with
  | reset => rw [payoff,payoff,payoff]; price_blend
  | «cash» => rw [payoff,payoff,payoff]; price_blend
  | split f g earn => cases earn <;> rw [payoff,payoff,payoff] <;> price_blend

end OAI.NumberTheory.EllipticRank.Inv.Palette
