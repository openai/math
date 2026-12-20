module
public import OAI.NumberTheory.BSD.Good
public import OAI.NumberTheory.BSD.C07.Horiz.Diag
public import OAI.NumberTheory.BSD.C07.Local.Frob.Point
public import OAI.NumberTheory.BSD.C06.Poly.Euler
public import OAI.NumberTheory.BSD.AG.Metric.ArithFrob
public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.CutPi
public import OAI.NumberTheory.BSD.Central.Point.KLin
public import OAI.NumberTheory.BSD.Central.Point.Good

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Frob

open RankCircuits RankCircuits.EC ShaFiniteness Stage Obj

/-- Diagonal width on two axes. -/
def diagW (x y : Axis) (a b : ℚ) : Width :=
  a • x.sq + b • y.sq

def leftW (p : Nat.Primes) (a b : ℚ) := a + b / p.val
def rightW (p : Nat.Primes) (a b : ℚ) := p.val * a + b

variable (S : ArithSys) (E : Geo) (P : S.A.Point)

abbrev horizontal (w : ℚ) :=
  P.obj (Horiz.Z S.coord w)

abbrev siteK (w : ℚ) (g : Dyad) (d : ℝ) : (horizontal S P w).Cut :=
  P.spec _ (OrderDual.ofDual (Horiz.pkt S.coord E w g d))

abbrev action (x : Axis) (u v : ℚ) (s : MarkVal) :
    horizontal S P u ⟶ₒ horizontal S P v :=
  P.map (Horiz.Zop S.coord E x u v s)

variable {p : Nat.Primes}

/-- Two-marker horizontal module at a finite point.
The left presentation will pair with the lower band's vertical,
the right with the upper. -/
structure Twin (e : Pad p) (x y : Axis) where
  Z : LexMod (widthChart E {x,y}) P.D
  linear : Z.IsLinear (P.pushKLin S.k).toScalars
  good {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Z.Good (diagW x y a b)
  left {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Z.eval (diagW x y a b) ≅ₒ P.D.copies (Fin p.val) (horizontal S P (leftW p a b))
  right {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    Z.eval (diagW x y a b) ≅ₒ horizontal S P (rightW p a b)
  left_act {a a' b : ℚ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b)
      {s} (hs : s ∈ marks E ((a'-a) • x.sq)) :
    (left ha' hb).hom ∘ₒ Z.act _ _ s =
      Hom.piMap (fun _ => action S E P x _ _ s) ∘ₒ (left ha hb).hom
  right_act {a b b' : ℚ} (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b')
      {s} (hs : s ∈ marks E ((b'-b) • y.sq)) :
    (right ha hb').hom ∘ₒ Z.act _ _ s =
      action S E P y _ _ s ∘ₒ (right ha hb).hom
  packet {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (g : Dyad) (d : ℝ) :
    (left ha hb).symm.hom.map (Cut.pi fun _ => siteK S E P _ (dyadFrob E e g) d) =
      (right ha hb).symm.hom.map (siteK S E P _ g (p.val*d))
  trace :
    (EP.u (x.row - y.row) • Z.volEuler) (diagW x y 16 16) =
      (p.val : ℝ) + 1 - frobTrace E p

class TwinAPI : Prop where
  twin_exists (S : ArithSys) {E : Geo} (P : S.A.Point)
      (hP : P.Good (fun p : goodPrimes E => S.place p))
      {p : Nat.Primes} (hp : E.Good p)
      {e : Pad p} (hs : Supported S P e)
      {x y : Axis} (hx : x.color = .E) (hy : y.color = .E)
      (hxd : x.div = true) (hyd : y.div = true) (hne : x ≠ y) :
    Nonempty (Twin S E P e x y)

export TwinAPI (twin_exists)

end OAI.NumberTheory.BSD.C07.Frob
