module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowContact
public import OAI.NumberTheory.Langlands.Matches
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip

/-!
# Flow contact criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {R : Arith} {F : GField}

/-- Cuts imposing lower bounds on a window point at contact.
One family per return label; levels s in (0,1].
Scalar mass is desired value per unit height, in *total* units.
See `Schedule`. -/
structure Target (F : GField) (X : R.Bundle) where
  mass : ℝ
  level : ℤ → F.G → ℝ → X.Cut

/-- Expected mass of a request. -/
def Request.mean (r : Request F) :=
  r.A.mass + (r.a - r.b/2) * r.area

/-- Request levels on a spindle. -/
def Spindle.target (s : Spindle R) (w : ℝ) (p : Nat.Primes) (r : Request F) :
    Target F (s.X w) where
  mass := r.mean
  level k h t := s.slot w F (r.level p k h t)

variable {p : Nat.Primes} {v : R.Place} {X : R.Bundle}

variable [LMS.RevalueAPI.{0}]

/-- Evaluated system in total units on the row of X. -/
abbrev Screen (e : v.Eval) (X : R.Bundle) (hx : 0 < X.rank) :=
  Weight (X.row hx).dimPos (e.system (X.row hx))

def showPt (e : v.Eval) (hx : 0 < X.rank) (x : v.Lat X) : Screen e X hx :=
  ⟨e.pt (A := X.row hx) x⟩

theorem rk_showPt (e : v.Eval) (hx : 0 < X.rank) (x : v.Lat X) :
    rk (showPt e hx x) = e.value x := by
  rw [showPt, Weight.rk_def, e.rank_pt]
  exact mul_div_cancel₀ _ hx.ne'

def Target.schedule (q : Target F X) (e : v.Eval) (hx : 0 < X.rank) :
    Schedule F (Screen e X hx) where
  mass := q.mass
  strip k h s t := showPt e hx (v.canSpec.strip 0 t X (q.level k h s))

namespace Stream

/-- Evaluated motion, in LMS normalization. -/
def act (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank) (y : AinfC p) (t : ℝ) :
    e.system (X.row hx) :=
  e.pt (A := X.row hx) (s.Y y t)

/-- Evaluated motion, total units. -/
def display (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank) (y : AinfC p) (t : ℝ) :
    Screen e X hx :=
  showPt e hx (s.Y y t)

theorem rk_display (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank) (y) (t) :
    rk (s.display e hx y t) = e.value (s.Y y t) := rk_showPt ..

theorem val_display (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank) (y) (t) :
    (s.display e hx y t).val = s.act e hx y t := rfl

abbrev Meets (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank) (ι : F →+* Cp p)
    (r : Request F) (q : Target F X) (a : Scope) (ε : ℝ) :=
  Contact r ι a ε (q.schedule e hx) (s.display e hx)

end Stream

namespace Flow

variable {B : Base} {s : Spindle B.R}

/-- The legal calls for evaluating a flow. -/
structure Allowed (B : Base) (T : PlaceTower) (w : ℝ)
    (e : (B.prime p).Eval) (ι : F →+* Cp p) (r : Request F) : Prop where
  match_path : B.Matches T e ι
  fits : r.Fits p w
  uniform : r.Local ι

/-- Flow contact criterion. This does **not** include spindle validity
or Jensen validity. The positive-rank condition is automatic with a
valid spindle (at multiplier one). -/
structure Good (d : Flow B s) (T : PlaceTower) : Prop where
  meets {p : Nat.Primes} {F : GField} {w} {e : (B.prime p).Eval}
    {ι : F →+* Cp p} {r : Request F} :
    Allowed B T w e ι r → ∀ hx a,
    (d.stream w p ι r).Meets e hx ι r (s.target w p r) a 0

end Flow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
