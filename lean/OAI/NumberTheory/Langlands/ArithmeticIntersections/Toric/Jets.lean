module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Shape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Map
public import OAI.NumberTheory.Langlands.Base.Prime

/-!
# A family of tapes with packets

Data and notation, emitter orientation. See `toric:packets`. For properties
see `Jets.JetLaws`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open scoped Ac

/-- Tapes indexed by all axis lengths, their monomial projections, and
packet cuts on slots. -/
structure Jets (B : Base) (L : ℝ) where
  tape : Shape → ETape B.P L
  proj {a b} (f : Slice a b) : ETape.Map (tape a) (tape b)
  pkt (a : Shape) (I : Box L) (w : ℝ) (i : ℕ) (P : Site) (d : ℝ) :
    ((tape a).S I w).Cut

variable {B : Base} {L : ℝ} {a b : Shape}

/-- Depth shift at a site under projection. -/
def Slice.dropAt (f : Slice a b) (i : ℕ) : Site → ℝ
  | .origin => f.lo i
  | .infinity => f.hi i
  | .unit .. => 0

/-- Fraction function for packet depths, including clipping. -/
def Shape.frac (a : Shape) (i : ℕ) (d : ℝ) : ℝ :=
  max 0 (min 1 (d / a i))

/-- Site stepped by arithmetic Frobenius (used at odd `p`). -/
def Site.frob (p : Nat.Primes) : Site → Site
  | .origin => .origin
  | .infinity => .infinity
  | .unit q ζ => .unit q (ζ ^ p.val)

/-- Relation of sites by the j-th power of Frobenius, also for negative j. -/
def Site.Matched (p : Nat.Primes) (j : ℤ) (P Q : Site) : Prop :=
  (frob p)^[j.toNat] P = (frob p)^[(-j).toNat] Q

namespace Jets

variable (J : Jets B L)

abbrev S (a : Shape) := (J.tape a).S

/-- Product rectangle. -/
def rect (a : Shape) (I : Box L) (w : ℝ)
    (s : Finset ℕ) (P : ℕ → Site) (d : ℕ → ℝ) : (J.S a I w).Cut :=
  s.inf fun i => J.pkt a I w i (P i) (d i)

/-- Generic monomial projection on slots. -/
abbrev projSG (f : Slice a b) (I : Box L) (w : ℝ) :
    Mor (J.S a I w).gen (J.S b I w).gen :=
  (J.S a I w).map _ ((J.proj f).S I w)

/-- Age prefix, for `0 ≤ h ≤ I.age`. -/
def age (a : Shape) (I : Box L) (w h : ℝ) : (J.S a I w).Cut :=
  if hh : 0 < h then
    ((J.tape a).resG I ⟨I.band, h, hh⟩ w).range
  else ⊥

/-- Specialization on a sector. -/
abbrev sp {F : LField} (v : FinPlace F) (x y : ℝ) {I : Box L} {w : ℝ} :=
  (B.place F (.finite v)).canSpec.sp x y (J.S a I w)

end Jets
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
