module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Playbill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Dividend

/-!
# A box office request: single comparison in one drawer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

/-- One comparison request (no path, just a visa). -/
structure Office (d : Press B) where
  g : Show
  n : ℕ
  X : Bank n
  V : Visa X.flat
  A : Row B.R.Bs
  f : Generic B A
  y : Generic B A
  e : Row.Iso ((d.L n).cell A X) ((d.L n).cell A X)

namespace Office

variable (o : Office d)

abbrev E := o.g.E
abbrev P := Generic B o.A
abbrev K := d.L o.n

def plus (a : o.P) : o.P :=
  dilate (o.g.z / o.g.R)
    (coneAdd (show o.P from o.A.asB.ofScore o.A.asB.bdl.degree.hn2)
      (dilate o.g.R a))

/-- A side of the comparison. -/
structure Side where
  h : ℝ
  u : ℝ
  a : o.P
  b : o.P

@[instance_reducible] def lhs : o.Side :=
  ⟨o.g.z, o.g.z, o.plus o.f, o.plus o.y⟩

@[instance_reducible] def rhs : o.Side :=
  ⟨o.g.κ, 1, dilate o.g.κ o.f, o.y⟩

abbrev r (i : d.c.Sky p) := (d.c.harp i).r
abbrev k (i : d.c.Sky p) := d.k o.n i
abbrev S (i : d.c.Sky p) := (o.k i).S

namespace Side
variable {o} (t : o.Side)

abbrev a0 : o.P := dilate t.h o.f

variable [VerticalSystem]

abbrev strip (i : d.c.Sky p) (z) :=
  o.V.showAt (r i) (d.listener i).e t.u z

abbrev lower (i : d.c.Sky p) := t.strip i t.h
abbrev upper (i : d.c.Sky p) := t.strip i 0

abbrev low (i : d.c.Sky p) := d.mark o.n i o.X (t.lower i)
abbrev high (i : d.c.Sky p) := d.mark o.n i o.X (t.upper i)

def Tame : Prop :=
  ∀ p ∈ o.E, ∀ i : d.c.Sky p,
    (r i).Tame Epoch.norming (t.lower i) ∧ (r i).Tame Epoch.norming (t.upper i)

end Side

variable [VerticalSystem]

structure Authorized : Prop where
  f : (Generic B).Split o.f
  y : (Generic B).Split o.y
  frank : rk o.f = 0
  yrank : rk o.y = 0
  left : o.lhs.Tame
  right : o.rhs.Tame

variable [HaveSun]

abbrev ray (i : d.c.Sky p) (a : o.P) : o.S i (o.K.inclR.row o.A) :=
  (d.c.harp i).spread o.K (o.k i) ((B.prime p).canSun a)

def Side.score {o} (t : Side (d := d) o) (i : d.c.Sky p) : ℝ :=
  dist ((o.S i).mul (o.ray i t.a) (t.low i))
    ((o.S i).act o.e ((o.S i).mul (o.ray i t.b) (t.high i))) ^ 2 -
  dist ((o.S i).mul (o.ray i t.a0) (t.low i))
    ((o.S i).mul 0 (t.high i)) ^ 2

def Dividends : Prop :=
  d.c.Dividend o.g o.V.story (fun _ => o.lhs.score) (fun _ => o.rhs.score)

variable (d)

/-- Goal of the inner proof. -/
def Returns : Prop :=
  ∀ o : Office d, o.Authorized → o.Dividends

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
