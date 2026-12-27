module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Query

/-!
# Interval coupons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat

namespace Stage

variable {R : Realization} [R.World] {N : Model R}

structure Deal (P : Stage N) where
  coupon {α : Type} {b : Budget α} {Z : α → AxBlock ℝ Unit}
    (s : Seat N b Z) (w : P.Window α) : Token R b Z
  pull {α} {b : Budget α} {Z} (s : Seat N b Z) (w : P.Window α)
      {β} {d : Budget β} (r : β → α) (le : (b.comp r).LinLe d) (h : d.Light) :
    ((coupon s w).pull r le.le).Twin (coupon (s.reindex r h) (w.pull r))
  split {α} {b : Budget α} {Z} (s : Seat N b Z) (w l r : P.Window α)
      (_ : w.l = l.l) (_ : l.r = r.l) (_ : r.r = w.r) :
    (coupon s w).Split (coupon s l) (coupon s r)
  gain_bump {α} {b : Budget α} {Z} (s : Seat N b.bump Z) :
    (coupon s (P.whole _)).Win P.k

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
