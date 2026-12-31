module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-!
# Conformal Einstein equations: core definitions

Unsplit Cartan system (`Zc2.1` of the manuscript, with conventions of
[CV], "A potential for the rescaled curvature"). Here the stress-energy
source is given in **current form** (vector-valued three-form). Most
formulas are pointwise algebraic, parameterized by derivative inputs
where necessary.

* `LorAlg`, `TAlg`: Lorentz and conformal Lie algebras,
  `Tcr`: scale-tractor space.
* `Frm`, `Two`, `Tri`: one-, two-, three-forms, form index first,
  on four-coordinate spacetime. We use concrete arrays, not
  alternating-map types.
* `Raw`: scale tractor `I`, Cartan connection `A`, rescaled
  curvature `r`.
* `unsplit`: residuals of the exterior system for raw fields.
  They vanish on exact solutions. The scalar constraint prescribing
  the tractor norm is kept separate: the algebraic and differential
  identities are independent of it.

Performance tip: for using analysis classes on these vector spaces,
`open scoped FastInstances FastInstances.Normed`. Larger concrete
product spaces are packaged as defs rather than abbrevs. The instances
are definitionally the ones obtained on the underlying product.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

noncomputable section
open scoped FastInstances FastInstances.Normed

/-- Package a product type under its own name and instances, to keep
elaboration/defeq cost down at uses of these concrete vector spaces. -/
scoped macro "cefe_inst " T:ident " as " S:term : command =>
  `(section
    instance : NormedAddCommGroup $T := show NormedAddCommGroup $S from inferInstance
    instance : NormedSpace ℝ $T := show NormedSpace ℝ $S from inferInstance
    instance : FiniteDimensional ℝ $T := show FiniteDimensional ℝ $S from inferInstance
   end)

/-! ## Small vectors -/

variable {α β : Type}

def row3 (x y z : α) (i : Fin 3) : α :=
  if i.val == 0 then x else if i.val == 1 then y else z

def row4 (t x y z : α) (i : Fin 4) : α :=
  if i.val == 0 then t else if i.val == 1 then x else if i.val == 2 then y else z

def join (t : α) (x : Fin 3 → α) : Fin 4 → α := row4 t (x 0) (x 1) (x 2)

def tail (x : Fin 4 → α) (i : Fin 3) : α := x i.succ

def sum3 [Add α] (x : Fin 3 → α) := x 0 + x 1 + x 2
def sum4 [Add α] (x : Fin 4 → α) := x 0 + x 1 + x 2 + x 3

def dot (a b : V 3) : ℝ := sum3 fun i => a i * b i

def cross (a b : V 3) : V 3 := row3
  (a 1 * b 2 - a 2 * b 1)
  (a 2 * b 0 - a 0 * b 2)
  (a 0 * b 1 - a 1 * b 0)

def mdot (a b : V 4) : ℝ := -(a 0 * b 0) + dot (tail a) (tail b)

/-! ## Lie algebras -/

/-- Lorentz algebra. Boost and rotation vectors. -/
def LorAlg := V 3 × V 3
cefe_inst LorAlg as V 3 × V 3

def LorAlg.act (M : LorAlg) (v : V 4) : V 4 :=
  join (dot M.1 (tail v)) (v 0 • M.1 + cross M.2 (tail v))

def LorAlg.br (M N : LorAlg) : LorAlg :=
  (cross M.1 N.2 + cross M.2 N.1, cross M.2 N.2 - cross M.1 N.1)

/-- Choice of internal duality operator. -/
def LorAlg.dual (M : LorAlg) : LorAlg := (-M.2, M.1)

/-- The Lorentz-algebra element u⊗vᵀ − v⊗uᵀ (Lorentz transpose). -/
def skew (u v : V 4) : LorAlg :=
  (u 0 • tail v - v 0 • tail u, cross (tail v) (tail u))

def Tcr := ℝ × V 4 × ℝ
cefe_inst Tcr as ℝ × V 4 × ℝ

def Tcr.Ω (I : Tcr) := I.1
def Tcr.n (I : Tcr) := I.2.1
def Tcr.s (I : Tcr) := I.2.2

def Tcr.dot (I I' : Tcr) : ℝ :=
  I.Ω * I'.s + mdot I.n I'.n + I.s * I'.Ω

/-- Conformal algebra. Scale, coframe, Schouten, Lorentz slots. -/
def TAlg := ℝ × V 4 × V 4 × LorAlg
cefe_inst TAlg as ℝ × V 4 × V 4 × LorAlg

def TAlg.lam (a : TAlg) := a.1
def TAlg.e (a : TAlg) := a.2.1
def TAlg.p (a : TAlg) := a.2.2.1
def TAlg.γ (a : TAlg) := a.2.2.2

def TAlg.act (a : TAlg) (I : Tcr) : Tcr :=
  (a.lam * I.Ω - mdot a.e I.n,
   I.Ω • a.p + a.γ.act I.n + I.s • a.e,
   -mdot a.p I.n - a.lam * I.s)

def TAlg.br (a b : TAlg) : TAlg :=
  (mdot b.e a.p - mdot a.e b.p,
   a.γ.act b.e - b.γ.act a.e + a.lam • b.e - b.lam • a.e,
   a.γ.act b.p - b.γ.act a.p + b.lam • a.p - a.lam • b.p,
   a.γ.br b.γ - skew a.p b.e - skew a.e b.p)

def insertJ (I : Tcr) (M : LorAlg) : TAlg :=
  (0, 0, - M.act I.n, I.Ω • M)

/-! ## Forms -/

abbrev Frm (α : Type) := Fin 4 → α

/-- Two-form, stored as the mixed and spatial pairs.
`(01,02,03)` and `(23,31,12)`. -/
abbrev Two (α : Type) := (Fin 3 → α) × (Fin 3 → α)

/-- Three-form, stored as `(123,032,013,021)` (current components). -/
abbrev Tri (α : Type) := Fin 4 → α

def two (r : Fin 4 → Fin 4 → α) : Two α :=
  (tail (r 0), row3 (r 2 3) (r 3 1) (r 1 2))

def tri (r : Fin 4 → Fin 4 → Fin 4 → α) : Tri α :=
  row4 (r 1 2 3) (r 0 3 2) (r 0 1 3) (r 0 2 1)

def cyc [Add α] (r : Fin 4 → Fin 4 → Fin 4 → α) : Tri α :=
  tri fun i j k => r i j k + r j k i + r k i j

def Two.get [Zero α] [Neg α] (r : Two α) (i j : Fin 4) : α :=
  row4 (join 0 r.1)
    (row4 (-r.1 0) 0 (r.2 2) (-r.2 1))
    (row4 (-r.1 1) (-r.2 2) 0 (r.2 0))
    (row4 (-r.1 2) (r.2 1) (-r.2 0) 0)
    i j

def map₂ (f : α → β) (r : Two α) : Two β :=
  (fun i => f (r.1 i), fun i => f (r.2 i))

/-! Exterior derivatives, from all partials of a form -/

def d₁ [Sub α] (dv : Frm (Frm α)) : Two α :=
  two fun i j => dv i j - dv j i

def d₂ [Add α] [Neg α] [Zero α] (dr : Frm (Two α)) : Tri α :=
  cyc fun i j k => (dr i).get j k

def d₃ [Add α] (dy : Frm (Tri α)) : α :=
  sum4 fun i => dy i i

def parts [NormedAddCommGroup α] [NormedSpace ℝ α]
    (f : V 4 → α) (z : V 4) : Frm α :=
  fun i => pd i f z

/-! ## Unsplit equations -/

def Raw := Tcr × Frm TAlg × Two LorAlg
cefe_inst Raw as Tcr × Frm TAlg × Two LorAlg

def Raw.I (x : Raw) := x.1
def Raw.A (x : Raw) := x.2.1
def Raw.r (x : Raw) := x.2.2

def legs (A : Frm TAlg) : Frm (V 4) := fun i => (A i).e

/-- Matrix taking vectors into internal components of coframe. -/
def legsMat (e : Frm (V 4)) : Mat 4 4 := Matrix.of fun a i => e i a

def Raw.cof (x : Raw) : Mat 4 4 := legsMat (legs x.A)

/-- Source current. -/
abbrev Current := Tri (V 4)

/-- Algebraic Bianchi and Einstein residual pair slots. -/
abbrev HP := V 4 × V 4

/-- E, F, G, H residuals -/
def Res := Frm Tcr × Two TAlg × Tri LorAlg × Tri HP
cefe_inst Res as Frm Tcr × Two TAlg × Tri LorAlg × Tri HP

def Res.E (z : Res) := z.1
def Res.F (z : Res) := z.2.1
def Res.G (z : Res) := z.2.2.1
def Res.H (z : Res) := z.2.2.2

def tSquare (A : Frm TAlg) : Two TAlg :=
  two fun i j => (A i).br (A j)

def curv (A : Frm TAlg) (dA : Two TAlg) :=
  dA + tSquare A

def TAlg.op (a : TAlg) (M : LorAlg) : LorAlg :=
  a.γ.br M - a.lam • M

def opWedge (A : Frm TAlg) (r : Two LorAlg) : Tri LorAlg :=
  cyc fun i j k => (A i).op (r.get j k)

def tAct (A : Frm TAlg) (I : Tcr) : Frm Tcr :=
  fun i => (A i).act I

def par (I : Tcr) (A : Frm TAlg) (dI : Frm Tcr) :=
  dI + tAct A I

def resF (I : Tcr) (A : Frm TAlg) (r : Two LorAlg) (dA : Two TAlg) :=
  curv A dA - map₂ (insertJ I) r

def gSource (I : Tcr) (Y : Current) : Tri LorAlg :=
  fun i => (skew I.n (Y i)).dual

def resG (I : Tcr) (A : Frm TAlg) (r : Two LorAlg) (dr : Tri LorAlg) (Y : Current) :=
  dr + opWedge A r + gSource I Y

def hWedge (e : Frm (V 4)) (r : Two LorAlg) : Tri HP :=
  cyc fun i j k => ((r.get i j).act (e k), (r.get i j).dual.act (e k))

def hTarget (Ω : ℝ) (Y : Current) : Tri HP :=
  fun i => (0, Ω • Y i)

def resH (Ω : ℝ) (e : Frm (V 4)) (r : Two LorAlg) (Y : Current) :=
  hWedge e r - hTarget Ω Y

/-- Collect all four exterior residuals at a point. The arguments
`dI`, `dA`, `dr` are exterior derivatives. -/
def unsplit (x : Raw) (dI : Frm Tcr) (dA : Two TAlg) (dr : Tri LorAlg) (Y : Current) : Res :=
  (par x.I x.A dI,
   resF x.I x.A x.r dA,
   resG x.I x.A x.r dr Y,
   resH x.I.Ω (legs x.A) x.r Y)

def unsplitAt (X : V 4 → Raw) (z : V 4) (Y : Current) : Res :=
  unsplit (X z)
    (parts (fun y => (X y).I) z)
    (d₁ (parts (fun y => (X y).A) z))
    (d₂ (parts (fun y => (X y).r) z))
    Y

/-! ## Source conservation

When there is matter, `traceSource` vanishes for massless radiation.
With auxiliary stress of possibly nonzero trace away from conformal
infinity, use an additional variable `c` with `traceSource e Y = Ω * c`.
-/

def asymSource (e : Frm (V 4)) (Y : Current) : LorAlg :=
  sum4 fun i => skew (e i) (Y i)

def traceSource (e : Frm (V 4)) (Y : Current) : ℝ :=
  sum4 fun i => mdot (e i) (Y i)

def consError (I : Tcr) (A : Frm TAlg) (Y : Current) (c : ℝ) (dY : V 4) : V 4 :=
  dY + (sum4 fun i => (A i).γ.act (Y i) - (A i).lam • Y i) + c • I.n

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
