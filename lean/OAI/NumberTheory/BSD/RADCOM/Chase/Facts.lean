module
public meta import Lean.Expr

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase

open Lean

/-! ## Proof construction

All proofs are computed lazily (after solving), as a DAG of applications.
There is no mutation of this DAG, and it's a convenient representation during the
search itself. -/

/-- Sheet parameter, common to all rules. -/
structure Ctx where
  sheet : Expr
  deriving Inhabited

def Ctx.cert (c : Ctx) (n : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkApp (mkConst (`OAI.NumberTheory.BSD.RADCOM.Chase.Cert ++ n)) c.sheet) args

def intLit (k : Int) : Expr :=
  match k with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

/-! ## Sparse vectors -/

structure Gen where
  /-- Unique ID within a run of the solver. -/
  idx : Nat
  /-- Elaborated term (e.g. a witness chosen by a decomposition rule). -/
  val : Expr
  deriving Inhabited

instance : BEq Gen := ⟨fun a b => a.idx == b.idx⟩

/-- Sparse vectors, represented in strictly decreasing generator order.
Cons caching the term keeps sharing in the proofs. -/
inductive Vec where
  | nil
  | cons (g : Gen) (coeff : Int) (tail : Vec) (term : Thunk Expr)
  deriving Inhabited

namespace Vec

instance : Zero Vec := ⟨.nil⟩

def eq : Vec → Vec → Bool
  | .nil, .nil => true
  | .cons g k t _, .cons g' k' t' _ => g == g' && k == k' && eq t t'
  | _, _ => false

instance : BEq Vec := ⟨eq⟩

@[inline] def zero (x : Vec) : Bool := x matches .nil

def e (c : Ctx) : Vec → Expr
  | .nil => c.cert `zz
  | .cons _ _ _ t => t.get

def atom (g : Gen) : Vec := .cons g 1 .nil (.pure g.val)

def push (c : Ctx) (g : Gen) (k : Int) (t : Vec) : Vec :=
  if k == 0 then t
  else if k == 1 && t.zero then atom g
  else
    .cons g k t (c.cert `cell #[t.e c, intLit k, g.val])

def scale (c : Ctx) (k : Int) : Vec → Vec
  | .nil => .nil
  | .cons g a t _ => push c g (k*a) (scale c k t)

/-- `x + k*y`. -/
partial def axpy (c : Ctx) (x : Vec) (k : Int) (y : Vec) : Vec :=
  match y with
  | .nil => x
  | .cons h b u _ =>
  match x with
  | .nil => if k == 1 then y else scale c k y
  | .cons g a t _ =>
    if g.idx == h.idx then push c g (a + k*b) (axpy c t k u)
    else if g.idx > h.idx then push c g a (axpy c t k y)
    else push c h (k*b) (axpy c x k u)

/-- If `r = push c g k s`, drop that cell, returning `s`. -/
def uncons (r : Vec) (k : Int) : Vec :=
  if k == 0 then r
  else match r with
    | .nil => .nil
    | .cons _ _ s _ => s

def cellCert (c : Ctx) (g : Gen) (k : Int) (t : Vec) : Expr :=
  if k == 0 then c.cert `cell0 #[t.e c, g.val]
  else if k == 1 && t.zero then c.cert `cell1 #[g.val]
  else c.cert `cell_ok #[t.e c, intLit k, g.val]

/-- Construct proof of `Mix x k y z`, where `z = axpy x k y`. -/
partial def mixCert (c : Ctx) (x : Vec) (k : Int) (y z : Vec) : Expr :=
  if k == 0 then c.cert `cell0 #[x.e c, y.e c]
  else if k == -1 && z.zero then c.cert `mix_cancel #[x.e c]
  else if x.zero && k == 1 then c.cert `cell1 #[y.e c]
  else
    match y with
    | .nil => c.cert `mix_zero #[x.e c, intLit k]
    | .cons h b u _ => Id.run do
      let args := #[x.e c, intLit k, y.e c, z.e c]
      if let .cons g a t _ := x then
        if g.idx == h.idx then
          -- Removing the head (y is its generator with unit coefficient).
          if u.zero && b == 1 && a == -k then
            return c.cert `mix_pop #[t.e c, intLit k, x.e c, g.val, cellCert c g a t]
          let s := z.uncons (a+k*b)
          return c.cert `mix_pair (args ++ #[
            t.e c, u.e c, intLit a, intLit b, g.val, s.e c, cellCert c g a t,
            cellCert c h b u, mixCert c t k u s, cellCert c g (a+k*b) s])
        else if g.idx > h.idx then
          if t.zero && a == 1 && k == 1 then
            -- Prepending x (a generator) to y, which here is nonzero.
            return c.cert `mix_atom #[g.val, y.e c]
          let s := z.uncons a
          return c.cert `mix_left (args ++ #[
            t.e c, intLit a, g.val, s.e c, cellCert c g a t,
            mixCert c t k y s, cellCert c g a s])
      -- Prepending k times a generator to x.
      if u.zero && b == 1 then return cellCert c h k x
      let s := z.uncons (k*b)
      return c.cert `mix_right (args ++ #[
        u.e c, intLit b, h.val, s.e c, cellCert c h b u,
        mixCert c x k u s, cellCert c h (k*b) s])

@[inline] def lead : Vec → Int
  | .nil => 0
  | .cons _ k _ _ => k

def coeffOK : Vec → Bool
  | .nil => true
  | .cons _ a t _ => a.natAbs < 2^160 && coeffOK t

def fmt : Vec → String
  | .nil => "0"
  | .cons g k t _ =>
      let v := if k == 1 then s!"g{g.idx}" else s!"{k}*g{g.idx}"
      if t.zero then v else v ++ "+" ++ fmt t

end Vec

/-! ## Facts -/

inductive Pred where
  /-- An equivalence modulo known equations only. -/
  | eqn
  /-- Given subgroup contains the vector. -/
  | mem (subgroup : Expr)
  /-- Given arrow sends the vector to the second vector. -/
  | graph (arr : Expr)
  /-- Auxiliary span used as a hint (no proof). -/
  | mark
  deriving Inhabited

/-- Fact belonging to an implicit predicate. -/
structure Fact where
  x : Vec
  /-- Nonzero only for graphs. -/
  y : Vec
  pf : Thunk Expr
  deriving Inhabited

namespace Fact

@[inline] def zero (f : Fact) : Bool := f.x.zero && f.y.zero

/- In mark facts `pf` is never used. -/
def mark (x : Vec) : Fact := ⟨x, 0, default⟩

def zfact (c : Ctx) (p : Pred) : Fact :=
  ⟨0, 0, .mk fun _ => match p with
    | .eqn => c.cert `e0
    | .mem subgroup => c.cert `m0 #[subgroup]
    | .graph arr => c.cert `g0 #[arr]
    | .mark => default⟩

def neutral (c : Ctx) (p : Pred) (e : Fact) : Fact :=
  ⟨e.x, 0, .mk fun _ => match p with
    | .eqn => e.pf.get
    | .mem subgroup => c.cert `m_eq #[subgroup, e.x.e c, e.pf.get]
    | .graph arr => c.cert `g_eq #[arr, e.x.e c, e.pf.get]
    | .mark => default⟩

/-- Combine facts; like `Vec.axpy`. -/
def mix (c : Ctx) (p : Pred) (a : Fact) (k : Int) (b : Fact) : Fact :=
  if b.zero then a
  else if k == 1 && a.zero then b
  else
    let x := Vec.axpy c a.x k b.x
    let y := Vec.axpy c a.y k b.y
    if x.zero && y.zero then zfact c p
    else
      ⟨x, y, .mk fun _ => match p with
        | .eqn => c.cert `e_mix #[
            a.x.e c, intLit k, b.x.e c, x.e c,
            Vec.mixCert c a.x k b.x x, a.pf.get, b.pf.get]
        | .mem subgroup => c.cert `m_mix #[
            subgroup, a.x.e c, intLit k, b.x.e c, x.e c,
            Vec.mixCert c a.x k b.x x, a.pf.get, b.pf.get]
        | .graph arr => c.cert `g_mix #[
            arr, a.x.e c, intLit k, b.x.e c, x.e c, a.y.e c, b.y.e c, y.e c,
            Vec.mixCert c a.x k b.x x, Vec.mixCert c a.y k b.y y, a.pf.get, b.pf.get]
        | .mark => default⟩

/-- Consequence of a graph fact with zero input. -/
def kernel (c : Ctx) (arr : Expr) (a : Fact) : Fact :=
  ⟨a.y, 0, c.cert `g_kernel #[arr, a.y.e c, a.pf.get]⟩

def fmt (a : Fact) : String :=
  if a.y.zero then a.x.fmt else s!"({a.x.fmt} → {a.y.fmt})"

end Fact

end OAI.NumberTheory.BSD.RADCOM.Chase
