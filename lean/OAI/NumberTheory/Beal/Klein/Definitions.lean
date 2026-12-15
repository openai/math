module

public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Cast.Defs

/-!
# (3,4,7): formulas

Shared definitions. Many formulas use just the raw
operations of a ring so that we can use them both for mathematics and for efficient
checking algorithms.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

/-- Potential counterexample, with the height bound. -/
structure Solution where
  u : ℤ
  v : ℤ
  z : ℤ
  eqn : u ^ 4 + v ^ 3 = z ^ 7
  u0 : u ≠ 0
  v0 : v ≠ 0
  z0 : z ≠ 0
  gcd : Int.gcd u v = 1
  ub : (u ^ 4).natAbs ≤ 2 ^ 240
  vb : (v ^ 3).natAbs ≤ 2 ^ 240
  zb : (z ^ 7).natAbs ≤ 2 ^ 240

/-- Vector with three coordinates. -/
@[ext] structure Vec (R : Type) where
  x : R
  y : R
  z : R

/-- Matrix (by columns). -/
@[ext] structure Mat (R : Type) where
  a : Vec R
  b : Vec R
  c : Vec R

/-- Quartic tensor, storing halves for diagonal entries. -/
@[ext] structure Form (R : Type) where
  xxxx : R
  xxxy : R
  xxxz : R
  xxyy : R
  xxyz : R
  xxzz : R
  xyyy : R
  xyyz : R
  xyzz : R
  xzzz : R
  yyyy : R
  yyyz : R
  yyzz : R
  yzzz : R
  zzzz : R

/-- Invariant data at one vector. -/
@[ext] structure InvData (R : Type) where
  q : R
  h : R
  t : R
  j : R
  deriving DecidableEq

variable {R S : Type}

namespace Vec

def map (f : R → S) (v : Vec R) : Vec S := ⟨f v.x, f v.y, f v.z⟩

/-- Map into other rings. -/
def cast [IntCast R] : Vec ℤ → Vec R := map (↑)

instance [Zero R] : Zero (Vec R) := ⟨⟨0,0,0⟩⟩

instance [Neg R] : Neg (Vec R) := ⟨map (-·)⟩

instance [Add R] : Add (Vec R) := ⟨fun u v => ⟨u.x+v.x, u.y+v.y, u.z+v.z⟩⟩

instance [Sub R] : Sub (Vec R) := ⟨fun u v => ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩⟩

def scale [Mul R] (s : R) : Vec R → Vec R := map (s * ·)

def e1 [Zero R] [One R] : Vec R := ⟨1,0,0⟩
def e2 [Zero R] [One R] : Vec R := ⟨0,1,0⟩
def e3 [Zero R] [One R] : Vec R := ⟨0,0,1⟩

def dot [Add R] [Mul R] (u v : Vec R) := u.x*v.x + u.y*v.y + u.z*v.z

def cross [Sub R] [Mul R] (u v : Vec R) : Vec R :=
  ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩

def sq [Add R] [Mul R] (v : Vec R) := v.dot v

end Vec

namespace Mat

def map (f : R → S) (m : Mat R) : Mat S :=
  ⟨m.a.map f, m.b.map f, m.c.map f⟩

def cast [IntCast R] : Mat ℤ → Mat R := map (↑)

def ofSymm (xx xy xz yy yz zz : R) : Mat R :=
  ⟨⟨xx,xy,xz⟩, ⟨xy,yy,yz⟩, ⟨xz,yz,zz⟩⟩

instance [Zero R] [One R] : One (Mat R) := ⟨⟨.e1, .e2, .e3⟩⟩

instance [Add R] : Add (Mat R) :=
  ⟨fun u v => ⟨u.a+v.a, u.b+v.b, u.c+v.c⟩⟩

def transpose (m : Mat R) : Mat R :=
  ⟨⟨m.a.x,m.b.x,m.c.x⟩, ⟨m.a.y,m.b.y,m.c.y⟩, ⟨m.a.z,m.b.z,m.c.z⟩⟩

variable [Mul R]

def scale (s : R) : Mat R → Mat R := map (s * ·)

def adj [Sub R] (m : Mat R) : Mat R :=
  transpose ⟨m.b.cross m.c, m.c.cross m.a, m.a.cross m.b⟩

variable [Add R]

def det [Sub R] (m : Mat R) := m.a.dot (m.b.cross m.c)

def dot (u v : Mat R) := u.a.dot v.a + u.b.dot v.b + u.c.dot v.c

/-- Matrix times column vector. -/
def mulVec (m : Mat R) (x : Vec R) :=
  m.a.scale x.x + m.b.scale x.y + m.c.scale x.z

instance : Mul (Mat R) :=
  ⟨fun m n => ⟨m.mulVec n.a, m.mulVec n.b, m.mulVec n.c⟩⟩

end Mat

namespace Form

def map (f : R → S) (A : Form R) : Form S :=
  ⟨f A.xxxx, f A.xxxy, f A.xxxz, f A.xxyy, f A.xxyz, f A.xxzz,
    f A.xyyy, f A.xyyz, f A.xyzz, f A.xzzz,
    f A.yyyy, f A.yyyz, f A.yyzz, f A.yzzz, f A.zzzz⟩

def cast [IntCast R] : Form ℤ → Form R := map (↑)

variable [Mul R]

def scale (s : R) : Form R → Form R := map (s * ·)

variable [Add R] [NatCast R]

/-- Half the diagonal evaluation. -/
def q (A : Form R) (v : Vec R) : R :=
  let x := v.x; let y := v.y; let z := v.z
  let b := 2 * (A.xxxy * y + A.xxxz * z)
  let c := 3 * ((A.xxyy * y + 2 * A.xxyz * z) * y + A.xxzz * z * z)
  let d := 2 * (((A.xyyy * y + 3 * A.xyyz * z) * y + 3 * A.xyzz * z * z)
    * y + A.xzzz * z * z * z)
  let e := (((A.yyyy * y + 2 * A.yyyz * z) * y + 3 * A.yyzz * z * z)
    * y + 2 * A.yzzz * z * z * z) * y + A.zzzz * z * z * z * z
  (((A.xxxx * x + b) * x + c) * x + d) * x + e

/-- Plug in one vector. -/
def partials (A : Form R) (v : Vec R) : Vec (Mat R) :=
  let lin := fun a b c => v.dot ⟨a,b,c⟩
  let xxx := lin (2 * A.xxxx) A.xxxy A.xxxz
  let xxy := lin A.xxxy A.xxyy A.xxyz
  let xxz := lin A.xxxz A.xxyz A.xxzz
  let xyy := lin A.xxyy A.xyyy A.xyyz
  let xyz := lin A.xxyz A.xyyz A.xyzz
  let xzz := lin A.xxzz A.xyzz A.xzzz

  let yyy := lin A.xyyy (2 * A.yyyy) A.yyyz
  let yyz := lin A.xyyz A.yyyz A.yyzz
  let yzz := lin A.xyzz A.yyzz A.yzzz
  let zzz := lin A.xzzz A.yzzz (2 * A.zzzz)
  ⟨.ofSymm xxx xxy xxz xyy xyz xzz,
   .ofSymm xxy xyy xyz yyy yyz yzz,
   .ofSymm xxz xyz xzz yyz yzz zzz⟩

/-- Plug in two vectors. -/
def pair (A : Form R) (v w : Vec R) : Mat R :=
  let d := A.partials v
  d.x.scale w.x + d.y.scale w.y + d.z.scale w.z

def eval (A : Form R) (u v w x : Vec R) : R :=
  ((A.pair u v).mulVec w).dot x

def pull (A : Form R) (m : Mat R) : Form R :=
  let e := A.eval
  let x := m.a; let y := m.b; let z := m.c
  ⟨A.q x, e x x x y, e x x x z, e x x y y, e x x y z, e x x z z,
    e x y y y, e x y y z, e x y z z, e x z z z,
    A.q y, e y y y z, e y y z z, e y z z z, A.q z⟩

def M (A : Form R) (v : Vec R) : Mat R := A.pair v v

variable [Neg R] [Sub R]

/-- Volume² times h. -/
def h (A : Form R) (v : Vec R) : R := -(A.M v).det

/-- Three times volume² times g. -/
def g3 (A : Form R) (v : Vec R) : Vec R :=
  let s := (A.M v).adj.transpose
  (A.partials v).map (fun m => -(s.dot m))

/-- Nine times volume⁶ times t. -/
def t9 (A : Form R) (v : Vec R) : R :=
  (A.g3 v).dot ((A.M v).adj.mulVec (A.g3 v))

end Form

namespace InvData

def map (f : R → S) (d : InvData R) : InvData S := ⟨f d.q, f d.h, f d.t, f d.j⟩
def cast [IntCast R] : InvData ℤ → InvData R := map (↑)

variable [NatCast R] [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ]

def m (d : InvData R) := d.h^3 + 2*d.q*d.t

def n (d : InvData R) := -(52*d.h^2*d.q^2 + d.h*d.t + 216*d.q^5)

/-- RHS of syzygy, arranged as cubic in t. -/
def rhs (q h t : R) : R :=
  let a := h^7 + 938*h^5*q^3 + 9288*h^3*q^6 + 23328*h*q^9
  let b := 21*h^4*q - (612*h^2*q^4 + 3888*q^7)
  let c := 66*h*q^2
  a + (b - (c + t)*t)*t

end InvData

end OAI.NumberTheory.Beal.Klein
