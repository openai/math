module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Market

/-!
# Cashing in a sale

Single-year coin triples; final contract criterion.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart

variable {I J : Type} {M : Machine I} {N : Machine J}

open Classical in
def confer {i} {T} (g : EntryCoin M i T) (X Y : Tokens) :
    Car (M.R i) (M.bench i).A (deg Y - deg X) (tUnit _) (tUnit _) :=
  if h : deg T = deg Y - deg X then (insertCar g).regrade h else 0

lemma confer_inserted {i} {T} (g : EntryCoin M i T) {X Y : Tokens}
    (d : Disjoint X T) (u : X ∪ T = Y) :
    Inserted X Y T g (confer g X Y) :=
  have h : deg T = deg Y - deg X := by rw [← u,deg_union d,add_sub_cancel_left]
  ⟨d,u,h,dite_eq_left h⟩

/-- Payment on T; payments on both W's. -/
structure Cash (M : Machine I) (i : I) (t : Lot) (X Y : Tokens) where
  ticket : EntryCoin M i t.T
  buyer : EntryCoin M i (t.W X)
  seller : EntryCoin M i (t.W Y)

namespace Cash

variable {i t X Y} (c : Cash M i t X Y)

instance : Zero (Cash M i t X Y) := ⟨⟨0,0,0⟩⟩

structure Held (r) : Prop where
  ticket : (M.bench i).s.Supports r c.ticket
  buyer : (M.bench i).s.Supports r c.buyer
  seller : (M.bench i).s.Supports r c.seller

def left := confer c.ticket X (t.lift X)
def right := confer c.ticket Y (t.lift Y)
def via := confer c.buyer t.Z (t.lift X)
def top := confer c.seller t.Z (t.lift Y)

end Cash

lemma Inserted.support {i} {X Y T} {g : EntryCoin M i T} {e}
    (h : Inserted X Y T g e)
    {r} (s : (M.bench i).s.Supports r g) :
    (M.bench i).s.Supports r e.arr := by
  have a : (M.bench i).s.Supports r (insertCar g).arr :=
    Stored.Supports.seq s ((M.bench i).s.supports_passive ..)
  rw [h.car]
  suffices ∀ d (u : deg T = d),
      (M.bench i).s.Supports r ((insertCar g).regrade u).arr from this _ h.degree
  rintro _ rfl
  exact a

private lemma legal {A : Hedge N} (any : A.guard = .any N)
    {T : J → Tokens} {g : Coins N T} {x y : Aglet J}
    {s : Shoot N (x.root N) (y.root N)}
    (h : ∀ᶠ j in A.st.U.f, Inserted (x.w j) (y.w j) (T j) (g j) (s.val j))
    (w : ∀ᶠ j in A.st.U.f, (x.w j).width ≤ (y.w j).width)
    (a : ∀ᶠ j in A.st.U.f, (N.bench j).s.Supports (A.region j) (g j)) :
    A.Legal s :=
  ⟨w,(h.and a).mono fun _ k => k.1.support k.2,
    .of_forall fun _ => by rw [any]; trivial⟩

namespace Request

variable {D : Hedge M}

structure Contract (r : Request D) (N : Machine J) (π : J → I) where
  lot : I → Lot
  cash (j : J) : Cash N j (lot (π j)) (r.x.w (π j)) (r.y.w (π j))

namespace Contract

variable {r : Request D} {π : J → I} (k : r.Contract N π)

def left : Shoot N ((r.x.reweave π).root N) (((r.x' k.lot).reweave π).root N) :=
  fun j => (k.cash j).left

def right : Shoot N ((r.y.reweave π).root N) (((r.y' k.lot).reweave π).root N) :=
  fun j => (k.cash j).right

def via : Shoot N (((r.z k.lot).reweave π).root N) (((r.x' k.lot).reweave π).root N) :=
  fun j => (k.cash j).via

def top : Shoot N (((r.z k.lot).reweave π).root N) (((r.y' k.lot).reweave π).root N) :=
  fun j => (k.cash j).top

abbrev ticket : Coins N (fun j => (k.lot (π j)).T) := fun j => (k.cash j).ticket
abbrev buyer : Coins N (fun j => (k.lot (π j)).W (r.x.w (π j))) := fun j => (k.cash j).buyer
abbrev seller : Coins N (fun j => (k.lot (π j)).W (r.y.w (π j))) := fun j => (k.cash j).seller

structure Paid (A : Hedge N) (B : Cart.Bridge M N) : Prop where
  held : ∀ᶠ j in A.st.U.f, (k.cash j).Held (A.region j)
  direct : B.Cleared r.f.shoot.mx k.right.mx k.left.mx (r.shot k.lot).mx
  detour : B.Cleared (Shoot.id M ((r.z k.lot).root M)).mx k.top.mx k.via.mx (r.shot k.lot).mx

structure Full (A : Hedge N) (B : Cart.Bridge M N) (p : Lamps N) : Prop extends k.Paid A B where
  sized : r.Sized k.lot 0
  ticket : Vacant A.st p k.ticket
  buyer : Vacant A.st p k.buyer

end Contract
end Request

lemma contracts_sell {D : Hedge M} {A : Hedge N} {π : J → I} {p} {B}
    (retake : ∀ {x}, Grown D x → Grown A (x.reweave π))
    (tend : Tendsto π A.st.U.f D.st.U.f)
    (any : A.guard = .any N)
    (h : ∀ r : Request D, ∃ k : r.Contract N π, k.Full A B p) :
    Sells D A π B p := by
  refine ⟨fun x => retake x.property,?_⟩
  suffices ∀ r : Request D,
      ∃ c : Invoice (x := ⟨r.x,r.rx⟩) (y := ⟨r.y,r.ry⟩) (H := D) π A r.f,
        c.Good B ∧ c.Bounds r.cell ∧ c.Pivots p from
    fun {x y} f {l b j} reserve =>
      this ⟨x.val,y.val,f,x.property,y.property,l,b,j,reserve⟩
  intro r
  obtain ⟨k,g⟩ := h r
  have sx := g.sized.x
  have rx := tend.eventually sx.ready
  have ry := tend.eventually g.sized.y.ready
  have lt := rx.mono fun j u =>
    confer_inserted (k.cash j).ticket u.disjT (Y := (k.lot (π j)).lift _) rfl
  have rt := ry.mono fun j u =>
    confer_inserted (k.cash j).ticket u.disjT (Y := (k.lot (π j)).lift _) rfl
  have vt := rx.mono fun j u =>
    confer_inserted (k.cash j).buyer u.disjW ((k.lot (π j)).lift_eq _).symm
  refine ⟨⟨⟨_,g.sized.rx⟩,⟨_,g.sized.rz⟩,⟨_,g.sized.ry⟩,g.sized.edge,
      ⟨k.left,legal any (g := k.ticket) lt (rx.mono fun _ u => u.left)
        (g.held.mono fun _ v => v.ticket)⟩,
      ⟨k.via,legal any (g := k.buyer) vt (rx.mono fun _ u => u.right)
        (g.held.mono fun _ v => v.buyer)⟩,
      ⟨k.top,legal any (g := k.seller) (ry.mono fun j u =>
        confer_inserted _ u.disjW ((k.lot (π j)).lift_eq _).symm)
        (ry.mono fun _ u => u.right) (g.held.mono fun _ v => v.seller)⟩,
      ⟨k.right,legal any (g := k.ticket) rt (ry.mono fun _ u => u.left)
        (g.held.mono fun _ v => v.ticket)⟩⟩,
    ⟨rfl,rfl,rfl,g.direct,g.detour⟩,?_,?_⟩
  · exact g.sized.sub.mono fun i sub =>
      ⟨(k.lot i).Zsub.trans sub, Finset.union_subset_union_right sub,
        Finset.union_subset_union_right sub⟩
  · have T := retake (x := ⟨_,0⟩) (ripe sx.usageT sx.widthT)
    have W := retake (x := ⟨_,0⟩) (ripe sx.usageW g.sized.x_width)
    exact ⟨⟨_,_,T.usage,T.width,g.ticket,lt⟩,⟨_,_,T.usage,T.width,g.ticket,rt⟩,
      ⟨_,_,W.usage,W.width,g.buyer,vt⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
