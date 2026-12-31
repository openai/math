module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Block
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
public import OAI.NumberTheory.Langlands.AG.EStamp

/-!
## Raw special-fibre exchange data

Pointwise full lifts to the exchange, compatibility of actors after
truncation, and an identification of the provided equivariant stamp in
terms of matrix coordinates. Unlike Payload, does not mention chamber data.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Exchange

variable {R : Roster} {S : Shape R}

/-- Actor character on a block. -/
def tinct (S : Shape R) (i : R.I) (j : (S.profile i).Leg) (e : R.E)
    (hi : Bool) : GD.Char (S.gd 1) :=
  if hi then (S.pane i (.inl j) e).high.det else (S.pane i (.inl j) e).low.det

namespace Rattle

variable (r : S.Rattle) {i : R.I} {a : TipData R.n R.E}

/-- Zeroth digit square readout, in direction `y.down`. -/
def acrylic (h : (r.tip i).info = some a)
    {A : R.Alg} (x : S.atlas 1 A) (y : r.dst.atlas 1 A) : A :=
  let d := (r.square h x y).map (R.res₁ A)
  (if a.y.down then d.K' a.x 0 else d.K a.x 0) a.y.factor a.y.zeroIdx a.y.zeroIdx

/-- Multiplier for the frame. Dual of the Hom from source page to target page:
character(source)/character(target). -/
def lapis (h : (r.tip i).info = some a)
    {A : R.Alg} (x : (S.gd 1).arr A) (y : (r.dst.gd 1).arr A) : Aˣ :=
  let w := ((S.tinct i ((r.tip i).snd h) a.y.factor a.y.down).unit x).unit
  let j := (r.tip i).symm.fst ((r.tip i).symm_some h)
  let w' := ((r.dst.tinct i j a.y.factor a.y.down).unit y).unit
  if a.y.down then w'/w else w/w'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

namespace OAI.NumberTheory.Langlands.AG.EStamp

/-- A trivializing frame with given section readout and transport rule. -/
def Color {k : Type} [CommRing k] {X : Space k} {G : GD X}
    (e : EStamp G)
    (c : ∀ {A : CommAlgCat.{0} k}, X A → A)
    (χ : ∀ {A : CommAlgCat.{0} k}, G.arr A → Aˣ) : Prop :=
  ∃ w : e.L.sheaf.val.Sec,
    (∀ {A} (x : X A), Function.Bijective (fun a : A => a • w.eval x)) ∧
    (∀ {A} (x : X A), e.e.hom.app x (w.eval x) = c x) ∧
    (∀ {A} {x y : X A} {z} (h : G.Edge z x y),
      e.L.sheaf.act h (w.eval x) = (χ z).val • w.eval y)

end OAI.NumberTheory.Langlands.AG.EStamp

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG

variable {R : Roster} {S : Shape R} (r : S.Rattle)
    {i : R.I} {a : TipData R.n R.E}

structure Paint (h : (r.tip i).info = some a)
    {X : Space R.k} {G : GD X} {l l' : ℕ∞}
    {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    (F : G.Map (S.gd l) f) (F' : G.Map (r.dst.gd l') f') (e : EStamp G) : Prop where
  one : 1 ≤ l
  one' : 1 ≤ l'
  joins {A} (x : X A) : ∃ b b', (S.forget le_top).app b = f.app x ∧
    (r.dst.forget le_top).app b' = f'.app x ∧ r.Joins 0 b b'
  rivets {A} (z : G.arr A) : r.Rivets
    (Actor.lower (min_le_left l l') (F.arr.app z).actor)
    (Actor.lower (min_le_right l l') (F'.arr.app z).actor)
  color : e.Color
    (fun x => r.acrylic h ((S.forget one).app (f.app x))
      ((r.dst.forget one').app (f'.app x)))
    (fun z => r.lapis h ((S.forgetMap one).arr.app (F.arr.app z))
      ((r.dst.forgetMap one').arr.app (F'.arr.app z)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
