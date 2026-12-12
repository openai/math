module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Reification

/-!
# Compile internality derivations

From a parsed expression get a judgment over a context extended with the
variables. Uses the compositional trace rules, by compiling each recipe.
-/

@[expose] public meta section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard
namespace Reify

open Lean Meta

namespace Compile

structure Step where
  atom : Atom
  before : Ar
  ty : Expr
  deriving Inhabited

structure Env where
  id : Nat := 0
  steps : Array Step := #[]
  ar : Ar := Ar.emp
  ctxOK : Expr := mkConst ``Core.emp_ok

def fst (x : Expr) : Expr := .proj ``Sigma 0 x
def snd (x : Expr) : Expr := .proj ``Sigma 1 x

def Env.projs (γ : Env) (z : Expr) : Array Expr := Id.run do
  let mut z := z
  let mut ps := #[]
  for _ in γ.steps do
    ps := ps.push (snd z)
    z := fst z
  return ps.reverse

/-- Apply environment as substitution. -/
def Env.subst (γ : Env) (z e : Expr) : Expr :=
  e.replaceFVars (γ.steps.map (·.atom.gen)) (γ.projs z)

def Env.close (γ : Env) (w z e : Expr) : Expr :=
  γ.ar.close w z (γ.subst z e)

/-- When all atoms free. -/
def Env.realize (γ : Env) (world : Expr) : Expr :=
  γ.steps.foldl (fun e s => app ``Core.dput [s.before.u,s.atom.ty.tag.u]
    #[world,(s.before.cell world).box,hbeta (mkApp s.ty world),e,s.atom.witness]) uu

structure Cache where
  next : Nat := 1
  /-- env id, cert -/
  proofs : Std.HashMap (Nat × Nat) Expr := {}
  /-- env id, number of dropped atoms -/
  paths : Std.HashMap (Nat × Nat) (Expr × Expr) := {}

structure Ctx where
  db : DB
  z : Expr

abbrev M := ReaderT Ctx (StateRefT Cache MetaM)

def close (γ : Env) (e : Expr) : M Expr := do
  let c ← read
  return γ.close c.db.gw c.z e

/-- Apply a projection lemma for snoc environment given path proof. -/
def project (γ : Env) (k : Nat) (lem : Name) (p : Expr × Expr) : M Expr := do
  let c ← read
  let s := γ.steps[γ.steps.size-1-k]!
  return app lem [γ.ar.u,s.before.u,s.atom.ty.tag.u]
    #[γ.ar.e,s.before.e,s.ty,γ.ar.close c.db.gw c.z p.1,p.2]

def path (γ : Env) : Nat → M (Expr × Expr)
  | 0 => return ((← read).z, app ``Core.HasVal.self [γ.ar.u] #[γ.ar.e])
  | k+1 => do
    let key := (γ.id,k+1)
    if let some p := (← get).paths[key]? then return p
    let p ← path γ k
    let q := (fst p.1, ← project γ k ``Core.HasVal.prefixArgs p)
    modify fun s => { s with paths := s.paths.insert key q }
    return q

def variableProof (γ : Env) (v : FVarId) : M Expr := do
  let some i := γ.steps.findIdx? (fun s => s.atom.gen.fvarId! == v)
    | throwError "Internal error: atom out of scope"
  let k := γ.steps.size-1-i
  project γ k ``Core.HasVal.last (← path γ k)

def extend (γ : Env) (a : Atom) (t ok : Expr) : M Env := do
  let n ← modifyGet fun s => (s.next,{ s with next := s.next + 1 })
  let u := γ.ar.u
  let v := a.ty.tag.u
  return {
    id := n
    steps := γ.steps.push ⟨a,γ.ar,t⟩
    ar := ⟨mkLevelMax' u v, app ``Core.ext [u,v] #[γ.ar.e,t]⟩
    ctxOK := app ``Core.ext_ok [u,v] #[γ.ar.e,t,γ.ctxOK,ok] }

mutual

partial def proof (γ : Env) (cert : Cert) : M Expr := withIncRecDepth do
  let key := (γ.id,cert)
  if let some e := (← get).proofs[key]? then return e
  let e ← match (← read).db.recipes[cert]! with
    | .var v => variableProof γ v
    | .rule lem levels args =>
      let mut f := mkApp (mkConst lem (γ.ar.u :: levels)) γ.ar.e
      for arg in args do
        let x ← match arg with
          | .closed x => pure x
          | .bind x => close γ x
          | .ctxOK => pure γ.ctxOK
          | .proof d => proof γ d
        f := mkApp f x
      pure f
    | .quant lem a p => binderRule γ lem a p
  modify fun s => { s with proofs := s.proofs.insert key e }
  return e

partial def binderRule (γ : Env) (lem : Name) (a : Atom) (p : Payload) : M Expr := do
  let t ← close γ a.ty.tag.box
  let ok ← proof γ a.ty.cert
  let δ ← extend γ a t ok
  return app lem [γ.ar.u,a.ty.tag.u]
    #[γ.ar.e,t,← close δ p.gen,ok,← proof δ p.cert]

end

def initial : M Env := do
  let mut γ : Env := {}
  for a in (← read).db.atoms do
    if !a.bound then
      γ ← extend γ a (← close γ a.ty.tag.box) (← proof γ a.ty.cert)
  return γ

def run {α : Type} (db : DB) (k : Env → M α) : MetaM α := do
  let z := mkFVar (← mkFreshFVarId)
  let m := initial >>= k
  return (← (m ⟨db,z⟩).run {}).1

def ticket (γ : Env) (p : Payload) : M Expr := do
  return app ``Core.ticket [γ.ar.u] #[γ.ar.e, ← close γ p.gen, γ.ctxOK, ← proof γ p.cert]

end Compile
end Reify
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
