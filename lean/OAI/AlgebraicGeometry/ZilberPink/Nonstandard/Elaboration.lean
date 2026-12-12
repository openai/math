/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Lean.Util.Recognizers
Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Numeral

/-!
# Metaprogram support

Helpers for metaprograms manipulating our DSL terms. No state of the logic
is kept globally; knowing the shape of generated expressions lets us
reconstruct needed certificates even across definitions/abstractions.
-/

@[expose] public meta section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard
namespace Reify

open Lean Meta

def worldTy : Expr := mkConst ``World
def std : Expr := mkConst ``World.std
def uu : Expr := mkConst ``PUnit.unit [.succ .zero]

def app (n : Name) (us : List Level) (es : Array Expr) : Expr :=
  mkAppN (mkConst n us) es

/-- Expected type Core.Box w. -/
structure Cell where
  u : Level
  box : Expr
  deriving Inhabited

namespace Cell

def type (c : Cell) (w : Expr) : Expr :=
  app ``Core.Box.T [c.u] #[w,c.box]

def emp (w : Expr) : Cell :=
  ⟨.zero, app ``Core.emp [] #[w]⟩

def simple (w : Expr) (u : Level) (α h : Expr) : Cell :=
  ⟨u, app ``Core.simple [u] #[w,α,h]⟩

def nat (w : Expr) : Cell :=
  simple w .zero (mkConst ``Nat) (mkConst ``Core.fits0)

end Cell

def lam (x : Expr) (α body : Expr) (n : Name := `x) : Expr :=
  mkLambda n .default α (body.abstract #[x])

def hbeta (e : Expr) : Expr :=
  e.headBeta.consumeMData

/-- Pair constructor info. -/
structure ProdData where
  dep : Bool
  lhs : Cell
  v : Level
  rhs : Expr
  deriving Inhabited

namespace ProdData

def right (p : ProdData) (x : Expr) : Cell :=
  ⟨p.v, if p.dep then hbeta (mkApp p.rhs x) else p.rhs⟩

def cell (p : ProdData) (w : Expr) : Cell :=
  ⟨mkLevelMax' p.lhs.u p.v, app (if p.dep then ``Core.tensor else ``Core.both)
    [p.lhs.u,p.v] #[w,p.lhs.box,p.rhs]⟩

def put (p : ProdData) (w x y : Expr) : Expr :=
  app (if p.dep then ``Core.dput else ``Core.put) [p.lhs.u,p.v]
    #[w,p.lhs.box,p.rhs,x,y]

/-- Form a tensor or nondependent pair from right cell over the left. -/
def make (w : Expr) (a : Cell) (x : Expr) (b : Cell) : ProdData :=
  let body := b.box.abstract #[x]
  if body.hasLooseBVars then
    ⟨true,a,b.u,mkLambda `x .default (a.type w) body⟩
  else
    ⟨false,a,b.u,b.box⟩

end ProdData

/-- Expected type Core.Ctx. -/
structure Ar where
  u : Level
  e : Expr
  deriving Inhabited

namespace Ar

def cell (d : Ar) (w : Expr) : Cell :=
  ⟨d.u, hbeta (mkApp d.e w)⟩

def emp : Ar := ⟨.zero, mkConst ``Core.emp⟩

def make (w : Expr) (c : Cell) : Ar :=
  ⟨c.u, lam w worldTy c.box `w⟩

def close (d : Ar) (w z body : Expr) : Expr :=
  lam w worldTy (lam z ((d.cell w).type w) body `z) `w

def nativeFn (d : Ar) (z body : Expr) : Expr :=
  lam z ((d.cell std).type std) body `z

end Ar

structure SortCode where
  d : Ar
  u : Level
  a : Expr
  fit : Expr
  deriving Inhabited

def SortCode.cell (s : SortCode) (w x : Expr) : Cell :=
  ⟨s.u, app ``Core.sort [s.d.u,s.u] #[w,s.d.e,s.a,s.fit,x]⟩

/-- Grammatical forms of Core.Box. -/
inductive CellView where
  | emp
  | pair (p : ProdData)
  | simple (u : Level) (α h : Expr)
  | sort (s : SortCode) (x : Expr)
  deriving Inhabited

def cellView? (e : Expr) : Option (Expr × CellView) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Core.emp [], #[w] => some (w, .emp)
  | .const ``Core.tensor [u,v], #[w,a,b] => some (w, .pair ⟨true,⟨u,a⟩,v,b⟩)
  | .const ``Core.both [u,v], #[w,a,b] => some (w, .pair ⟨false,⟨u,a⟩,v,b⟩)
  | .const ``Core.simple [u], #[w,a,h] => some (w, .simple u a h)
  | .const ``Core.sort [u,v], #[w,d,a,h,x] => some (w, .sort ⟨⟨u,d⟩,v,a,h⟩ x)
  | _,_ => none

structure OpCode where
  d : Ar
  u : Level
  a : Expr
  f : Expr
  ne : Expr
  deriving Inhabited

def OpCode.term (o : OpCode) (w x : Expr) : Expr :=
  app ``Core.operation [o.d.u,o.u] #[w,o.d.e,o.a,o.f,o.ne,x]

def OpCode.result (o : OpCode) (w x : Expr) : Cell :=
  ⟨o.u,hbeta (mkApp2 o.a w x)⟩

def opView? (e : Expr) : Option (Expr × OpCode × Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Core.operation [u,v], #[w,d,a,f,h,x] => some (w, ⟨⟨u,d⟩,v,a,f,h⟩, x)
  | _,_ => none

def mkPred (d : Ar) (p w x : Expr) : Expr :=
  app ``Core.predicate [d.u] #[w,d.e,p,x]

def predView? (e : Expr) : Option (Expr × Ar × Expr × Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``Core.predicate [u], #[w,d,p,x] => some (w, ⟨u,d⟩, p, x)
  | _,_ => none

def unpair? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Core.put 5 || e.isAppOfArity ``Core.dput 5 ||
      e.isAppOfArity ``Sigma.mk 4 then
    some (e.appFn!.appArg!, e.appArg!)
  else
    none

/-- Project an argument tuple of n components to the right-associated projections. -/
def projections (z : Expr) (n : Nat) : Array Expr := Id.run do
  if n == 0 then return #[]
  let mut p := z
  let mut ps := #[]
  for _ in [1:n] do
    ps := ps.push (.proj ``Sigma 0 p)
    p := .proj ``Sigma 1 p
  return ps.push p

def piece? (e : Expr) : Option (Expr × Bool) :=
  match e.consumeMData with
  | .proj ``Sigma 0 p => some (p,false)
  | .proj ``Sigma 1 p => some (p,true)
  | t =>
      if t.isAppOfArity ``Sigma.fst 3 then some (t.appArg!,false)
      else if t.isAppOfArity ``Sigma.snd 3 then some (t.appArg!,true)
      else none

def depth? (z e : Expr) (fuel : Nat) : Option Nat := do
  if e.consumeMData == z then return 0
  let fuel+1 := fuel | none
  let (p,true) ← piece? e | none
  return (← depth? z p fuel) + 1

def leaf? (z : Expr) (n : Nat) (e : Expr) : Option Nat := do
  let (p,right) ← piece? e
  let i ← depth? z p (n-2)
  if !right && i+1 < n then return i
  if right && i+2 == n then return i+1
  none

/--
Apply an internal declaration's meaning to native arguments, simplifying the
projections it uses. z is a fresh variable. args must be the tuple components,
matching the right-associated telescope.
-/
def unpack? (z f : Expr) (args : Array Expr) : Option Expr := do
  if args.size ≤ 1 then return hbeta (mkApp f (args[0]?.getD uu))
  let body := hbeta (mkApp f z)
  let r := body.replace fun e =>
    if !e.hasFVar then some e else (leaf? z args.size e).bind (args[·]?)
  guard !(r.hasAnyFVar (· == z.fvarId!))
  return r

end Reify
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
