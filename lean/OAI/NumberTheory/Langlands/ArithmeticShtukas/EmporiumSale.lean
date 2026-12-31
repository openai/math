module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Invoice

/-!
# Selling a horizontal arrow

EP comparison for one unit horizontal. Syntax of the specialization
zigzag on EP side, widths and clearing-denominator squares in the
comparison Bridge.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart
open scoped Ac

variable {I J : Type} {M : Machine I} {N : Machine J}

/-- Coin as a Car (`Pulse.car` formula). -/
def insertCar {i} {T : Tokens} (g : EntryCoin M i T) :
    Car (M.R i) (M.bench i).A (deg T) (tUnit _) (tUnit _) :=
  Car.mk (g ≫ₐ (M.bench i).F.map (tLUnit _).inv)

structure Inserted {i} (X Y T : Tokens) (g : EntryCoin M i T)
    (e : Car (M.R i) (M.bench i).A (deg Y - deg X) (tUnit _) (tUnit _)) : Prop where
  disj : Disjoint X T
  union : X ∪ T = Y
  degree : deg T = deg Y - deg X
  car : e = (insertCar g).regrade degree

/-- Pivot by vacant insertion. -/
def Vacates {D : Hedge M} {x y : Aglet I} (f : Edge D x y)
    (p : Lamps M) : Prop :=
  ∃ (T : I → Tokens) (g : Coins M T),
    Usage D.st.U D.st.K D.st.F D.roles T ∧
    HasWidth D.st.U D.st.F T 0 ∧
    Vacant D.st p g ∧
    ∀ᶠ i in D.st.U.f, Inserted (x.w i) (y.w i) (T i) (g i) (f.shoot.val i)

section

variable {D : Hedge M} {A : Hedge N} {π : J → I}
  {x y : Sparse D} {f : (sparse D).graph.edge x y}

/-- Freshness control by prescribed drawer C. -/
def _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Invoice.Bounds (c : Invoice π A f) (C : I → Tokens) : Prop :=
  ∀ᶠ i in D.st.U.f, c.z.val.w i ⊆ C i ∧
    c.x'.val.w i ⊆ x.val.w i ∪ C i ∧ c.y'.val.w i ⊆ y.val.w i ∪ C i

structure _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Invoice.Pivots (c : Invoice π A f) (p : Lamps N) : Prop where
  left : Vacates c.i p
  right : Vacates c.j p
  via : Vacates c.a p

end

structure Reserve (D : Hedge M) (x y : Aglet I) (l : I → Lane) (b j : I → ℕ) : Prop where
  growing : Growing D.st.U l
  gate : ∀ᶠ i in D.st.U.f, D.st.batch ≤ b i
  drawer : Drawer D.st.U D.st.K D.st.F l D.roles b j
  left : ∀ᶠ i in D.st.U.f, (D.st.K i).Before (x.w i) ((l i).cell (b i) (j i))
  right : ∀ᶠ i in D.st.U.f, (D.st.K i).Before (y.w i) ((l i).cell (b i) (j i))

/-- EP seller property, no assertion here about book receipts themselves.
The re-reading on EP takes ripe nodes to ripe nodes; one horizontal sale
with freshness control and pivots can be made. -/
structure Sells (D : Hedge M) (A : Hedge N) (π : J → I)
    (B : Cart.Bridge M N) (p : Lamps N) : Prop where
  honors : Honors π D A
  sell {x y : Sparse D} (f : (sparse D).graph.edge x y) {l b j} :
    Reserve D x.val y.val l b j →
    ∃ c : Invoice π A f, c.Good B ∧
      c.Bounds (fun i => (l i).cell (b i) (j i)) ∧ c.Pivots p

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
