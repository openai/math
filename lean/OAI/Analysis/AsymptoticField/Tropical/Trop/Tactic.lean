module

public import OAI.Analysis.AsymptoticField.Tropical.Trop.Internal.Search
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Module.Basic


namespace OAI.Analysis.AsymptoticField

meta section
namespace Tropical.Trop.Internal

open Lean Meta

/-! ## Term identification and rule matching -/

/-- State of term identification. -/
structure CanonState where
  fingerprints : Std.HashMap Expr UInt64 := ∅
  buckets : Std.HashMap UInt64 (List Expr) := ∅
  exactCache : Std.HashMap Expr Expr := ∅

abbrev CanonM := StateRefT CanonState MetaM

/--
Cheap approximate hash, in the spirit of Meta.Canonicalizer: ignore
implicit and proof arguments. We also try a reducible WHNF. We don't look
under binders; such atoms can land in the same bucket, which is OK as long
as buckets are small.
-/
partial def fingerprint (e : Expr) : CanonM UInt64 := withIncRecDepth do
  if let some h := (← get).fingerprints[e]? then return h
  let e' ← head e
  let fn := e'.getAppFn
  let update (h : UInt64) (args : Array Expr) : CanonM UInt64 :=
    args.foldlM (fun k a => return mixHash k (← fingerprint a)) h
  let h ← match fn with
    | .proj n i s =>
      update (mixHash (mixHash n.hash (hash i)) (← fingerprint s)) e'.getAppArgs
    | .const .. | .fvar .. =>
      let mut k := if let some n := fn.constName? then n.hash else hash fn
      if e'.isApp then
        let ps := (← getFunInfoNArgs fn e'.getAppNumArgs).paramInfo
        for a in e'.getAppArgs, i in [:e'.getAppNumArgs] do
          if let some info := ps[i]? then
            if !info.isExplicit || info.isProp then continue
          k := mixHash k (← fingerprint a)
      pure k
    | .lit _ => pure (hash fn)
    | _ => pure 0
  modify fun s => { s with fingerprints := s.fingerprints.insert e h }
  return h

/-- Keep first form encountered. Called at reducible transparency. -/
def canonical (e : Expr) : CanonM Expr := do
  if let some c := (← get).exactCache[e]? then return c
  let h ← fingerprint e
  let bucket := (← get).buckets.getD h []
  for x in bucket do
    if ← isDefEq x e then
      modify fun s => { s with exactCache := s.exactCache.insert e x }
      return x
  modify fun s => {
    s with exactCache := s.exactCache.insert e e
           buckets := s.buckets.insert h (e :: bucket) }
  return e

def applyRule? (term : Expr) (thm : Name) : MetaM (Option Expr) :=
  withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels thm
    let (args, infos, body) ← forallMetaTelescope (← inferType c)
    let pat ← trigger body
    unless ← isDefEq pat term do return none
    for arg in args, info in infos do
      if info.isInstImplicit && !(← arg.mvarId!.isAssigned) then
        match ← trySynthInstance (← instantiateMVars (← inferType arg)) with
        | .some inst =>
          unless ← isDefEq arg inst do return none
        | _ => return none
    unless ← processPostponed false do return none
    let proof ← instantiateMVars (mkAppN c args)
    if proof.hasMVar then return none
    return some proof

/-- Apply registered rules. The term has been normalized with head₂. -/
def matchesFor (mode : Name) (attrs : Registry) (term : Expr) :
    MetaM (Array Expr) := do
  let (a, b) := key term
  if a == .wild then return #[]
  let mut proofs := #[]
  for c in (if b == .wild then [b] else [b, .wild]) do
    if let some entries := attrs[(a, c)]? then
      for e in entries do
        if e.mode.isAnonymous || e.mode == mode then
          if let some p ← applyRule? term e.theoremName then
            proofs := proofs.push p
          else if let some thm := e.fallback? then
            if let some p ← applyRule? term thm then proofs := proofs.push p
  return proofs

/-! ## Compilation -/

namespace Compile

open Qq

public structure Setup where
  mode : Name
  facts : Array Expr
  extra : Expr → MetaM (Array Expr)
  /-- Optional problem transformation before proof search (used by `bank`). -/
  augment : Problem → MetaM Problem := pure

structure Config extends Setup where
  attrs : Registry
  parser : Scalar.Parser

structure State extends Problem where
  termMap : Std.HashMap Expr Term := ∅
  linearMap : Std.HashMap Expr Nat := ∅
  seen : Std.HashSet (Expr × Bool) := ∅
  /-- Timestamp for prioritizing splits. -/
  next : Nat := 0

abbrev M := ReaderT Config (StateRefT State CanonM)

def tick : M Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

def newAtom : M Nat :=
  modifyGet fun s => (s.nAtoms, { s with nAtoms := s.nAtoms + 1 })

def newCol (val : Expr) (scalar? : Option Scalar := none) : M Nat :=
  modifyGet fun s => (s.cols.size, { s with cols := s.cols.push ⟨val, scalar?⟩ })

def rule (deps : List Nat) (c : Conclusion) (proof : Expr) : M Unit :=
  modify fun s => { s with rules := s.rules.push ⟨deps, c, proof⟩ }

def imply (deps : List Nat) (i : Nat) (proof : Expr) : M Unit :=
  rule deps (.atom i) proof

def equation (deps : List Nat) (x y : Form) (proof : Expr) : M Unit :=
  rule deps (.lp ⟨x, .eq, y⟩) proof

/-! ### Comparisons -/

/-- A real comparison (`≤` or `<`). -/
structure Test (α : Type) where
  x : α
  y : α
  lt : Bool

def leE : Expr := q((· ≤ ·) : ℝ → ℝ → Prop)
def ltE : Expr := q((· < ·) : ℝ → ℝ → Prop)

/-- Emit rules given the comparison. `inl` means we have its proof; `inr`
is a Horn variable representing the comparison, to use it conditionally.
With `doLP := false` we emit only sign constraints. -/
def install (t : Test Term) (h : Expr ⊕ Nat) (doLP := true) : M Unit := do
  let ⟨x, y, lt⟩ := t
  if x.zero then
    if let .inl e := h then
      imply [] (if lt then y.pos else y.nn) e
      return
  let p (thm : Name) : Expr :=
    let f := app thm #[x.val, y.val]
    match h with
    | .inl e => mkApp f e
    | .inr _ => f
  let deps i := match h with
    | .inl _ => [i]
    | .inr j => [j, i]
  if lt then
    imply (deps x.nn) y.pos (p ``Steps.lt_pos)
  else
    imply (deps x.nn) y.nn (p ``Steps.le_nn)
    imply (deps x.pos) y.pos (p ``Steps.le_pos)
  if doLP && !x.zero && !y.zero then
    rule (deps x.pos) (.lp ⟨x.form, if lt then .lt else .le, y.form⟩)
      (p (if lt then ``Steps.lt_log else ``Steps.le_log))

def assertLE (x y : Term) (h : Expr) (doLP := true) : M Unit :=
  install ⟨x, y, false⟩ (.inl h) doLP

def branch (t : Test Term) : M Branch := do
  let i ← newAtom
  install t (.inr i)
  let ty := mkApp2 (if t.lt then ltE else leE) t.x.val t.y.val
  return ⟨i, ty, if t.lt then none else some t.x.pos⟩

def disjunction (deferred : Bool) (k : Nat) (a b : Test Term) (h : Expr) : M Unit := do
  let x ← branch a
  let y ← branch b
  modify fun s => { s with splits := s.splits.push ⟨deferred, k, x, y, h⟩ }

def equal (x y : Term) (h : Expr) : M Unit := do
  let p (thm : Name) := app thm #[x.val, y.val, h]
  assertLE x y (p ``Steps.eq_le) false
  assertLE y x (p ``Steps.eq_ge) false
  if !x.zero && !y.zero then equation [] x.form y.form (p ``Steps.eq_log)

def different (deferred : Bool) (k : Nat) (x y : Term) (h : Expr) : M Unit := do
  if y.zero then imply [x.nn] x.pos (app ``Steps.ne_zero_pos #[x.val, h])
  else if x.zero then imply [y.nn] y.pos (app ``Steps.zero_ne_pos #[y.val, h])
  else disjunction deferred k ⟨x, y, true⟩ ⟨y, x, true⟩ (app ``Steps.ne_or #[x.val, y.val, h])

/-! ### Facts -/

/-- Type of the recursive procedure `intern` below. -/
abbrev Intern := Expr → M Term

def factHead (type : Expr) : MetaM Expr :=
  whnfHeadPred type fun t => do
    let some f := t.getAppFn.constName? | return true
    return !(f == ``Not || f == ``Ne || f == ``LE.le || f == ``LT.lt ||
      f == ``GE.ge || f == ``GT.gt || f == ``Defer)

def test? (type : Expr) : MetaM (Option (Test Expr)) := do
  let real (α : Expr) (r : Test Expr) : MetaM (Option (Test Expr)) :=
    return if ← isDefEq α realE then some r else none
  match_expr type with
  | LE.le α _ x y => real α ⟨x, y, false⟩
  | LT.lt α _ x y => real α ⟨x, y, true⟩
  | GE.ge α _ x y => real α ⟨y, x, false⟩
  | GT.gt α _ x y => real α ⟨y, x, true⟩
  | _ => return none

def Test.intern (r : Test Expr) (f : Intern) : M (Test Term) :=
  return ⟨← f r.x, ← f r.y, r.lt⟩

def literal? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg!.rawNatLit? else none

/-- Compile a fact `0 ≤ z → x ≤ y` (either or both may be strict). -/
def implication (f : Intern) (p q h : Expr) : M Unit := do
  let some a ← test? (← factHead p) | return
  if literal? (← head a.x) != some 0 then return
  let some b ← test? (← factHead q) | return
  let z ← f a.y
  let i ← newAtom
  imply [if a.lt then z.pos else z.nn] i h
  install (← b.intern f) (.inr i)

def equality (f : Intern) (deferred : Bool) (k : Nat) (x y : Expr)
    (eq : Bool) (h : Expr) : M Unit := do
  let a ← f x
  let b ← f y
  if eq then equal a b h else different deferred k a b h

def contradiction (p h : Expr) : Expr :=
  app ``Classical.byContradiction #[p, h]

/-- `h` proves `t` or (`neg` true) `¬t`. -/
partial def fact (f : Intern) (t h : Expr) (neg := false) (deferred := false) :
    M Unit := withIncRecDepth do
  let k ← tick
  let t ← factHead t
  if (← get).seen.contains (t, neg) then return
  modify fun s => { s with seen := s.seen.insert (t, neg) }
  if let some r ← test? t then
    let a ← r.intern f
    if neg then
      let lemmaName := if a.lt then ``Steps.not_lt else ``Steps.not_le
      install ⟨a.y, a.x, !a.lt⟩ (.inl (app lemmaName #[a.x.val, a.y.val, h]))
    else install a (.inl h)
    return
  match_expr t with
  | Defer p => fact f p h neg true
  | Not p =>
    fact f p (if neg then contradiction p h else h) (!neg) deferred
  | Eq α x y =>
    if ← isDefEq α realE then equality f deferred k x y (!neg) h
  | Ne α x y =>
    if ← isDefEq α realE then
      let p := mkApp3 (mkConst ``Eq [.succ .zero]) realE x y
      equality f deferred k x y neg (if neg then contradiction p h else h)
  | And p q =>
    unless neg do
      fact f p (.proj ``And 0 h) false deferred
      fact f q (.proj ``And 1 h) false deferred
  | Or p q =>
    unless neg do
      let some a ← test? (← factHead p) | return
      let some b ← test? (← factHead q) | return
      disjunction deferred k (← a.intern f) (← b.intern f) h
  | False => unless neg do rule [] .absurd h
  | _ =>
    if !neg then
      if let some (p, q) := t.arrow? then implication f p q h

def fromProof (f : Intern) (h : Expr) : M Unit := do
  let h ← instantiateMVars h
  fact f (← instantiateMVars (← inferType h)) h

def reals (a b : Expr) : MetaM Bool := do
  return (← isDefEq a realE) && (← isDefEq b realE)

/-! ### Linear language -/

def scaled (x y : Form) (q : Rat) (deps : List Nat) (proof : Expr) : M Unit :=
  equation deps (y.scale q.den) (x.scaleZ q.num) proof

def linearStep (f : Expr → M Form) (e : Expr) (z : Form) : M Unit := do
  let parser := (← read).parser
  let reflect (r : Form) := equation [] z r (app ``Steps.rfl_row #[e])
  let scale (x r : Expr) (thm : Name) (inv : Bool) : M Bool := do
    let some s ← Scalar.parse parser r | return false
    let some s := (if inv then s.inv else some s) | return false
    let some q := s.rational? | return false
    let p := app thm #[x, r, intE q.num, mkRawNatLit q.den, s.ratioProof q]
    scaled (← f x) z q [] p
    return true
  match_expr ← head e with
  | HAdd.hAdd a b _ _ x y =>
    if ← reals a b then reflect ((← f x).add (← f y))
  | HSub.hSub a b _ _ x y =>
    if ← reals a b then reflect ((← f x).sub (← f y))
  | Neg.neg _ _ x => reflect (← f x).neg
  | HMul.hMul a b _ _ x y =>
    if ← reals a b then
      unless ← scale y x ``Steps.mul_l false do discard <| scale x y ``Steps.mul_r false
  | HDiv.hDiv a b _ _ x y =>
    if ← reals a b then discard <| scale x y ``Steps.div_r true
  | _ => pure ()

/-- Assign a column to an expression in the linear language. Leaves are
separated scalars (fixed columns) and atoms. -/
partial def linear (e : Expr) : M Form := withIncRecDepth do
  let e ← canonical e
  if let some i := (← get).linearMap[e]? then return .atom i
  let s ← Scalar.parse (← read).parser e
  let i ← newCol e s
  modify fun a => { a with linearMap := a.linearMap.insert e i }
  if s.isNone then linearStep linear e (.atom i)
  return .atom i

/-! ### Tropical operations -/

def product (x y z : Term) : M Unit := do
  let f n := app n #[x.val, y.val]
  imply [x.nn, y.nn] z.nn (f ``Steps.mul_nn)
  imply [x.pos, y.pos] z.pos (f ``Steps.mul_p)
  imply [z.pos, y.nn] x.pos (f ``Steps.left_p)
  imply [z.pos, x.nn] y.pos (f ``Steps.right_p)
  equation [z.pos] z.form (x.form.add y.form) (f ``Steps.mul_log)

def inverse (x y : Term) : M Unit := do
  imply [x.nn] y.nn (app ``Steps.inv_nn #[x.val])
  imply [x.pos] y.pos (app ``Steps.inv_p #[x.val])
  imply [y.pos] x.pos (app ``Steps.inv_b #[x.val])
  equation [] y.form x.form.neg (app ``Real.log_inv #[x.val])

def maximum (k : Nat) (x y z : Term) : M Unit := do
  let f n := app n #[x.val, y.val]
  assertLE x z (f ``Steps.max_l)
  assertLE y z (f ``Steps.max_r)
  disjunction false k ⟨z, x, false⟩ ⟨z, y, false⟩ (f ``Steps.max_or)

def minimum (k : Nat) (x y z : Term) : M Unit := do
  let f n := app n #[x.val, y.val]
  assertLE z x (f ``Steps.min_l)
  assertLE z y (f ``Steps.min_r)
  disjunction false k ⟨x, z, false⟩ ⟨y, z, false⟩ (f ``Steps.min_or)
  imply [x.nn, y.nn] z.nn (f ``Steps.min_nn)
  imply [x.pos, y.pos] z.pos (f ``Steps.min_p)

def power (x y : Term) (q : Rat) (law : Expr) : M Unit := do
  let f i := Expr.proj ``Steps.Power i law
  imply [x.nn] y.nn (f 0)
  imply [x.pos] y.pos (f 1)
  imply [y.pos, x.nn] x.pos (f 2)
  scaled x.form y.form q [x.pos] (f 3)

def oneE : Expr := q((1 : ℝ))

def pow (intern : Intern) (z : Term) (x type n : Expr) : M Unit := do
  if ← isDefEq type realE then
    let some s ← Scalar.parse (← read).parser n | return
    let some q := s.rational? | return
    if q == 0 then
      let proof := Scalar.certify false s.code Scalar.zero.code
      equal z (← intern oneE) (app ``Steps.rpow0 #[x, n, proof])
    else
      let law := app ``Steps.rpower #[x, n, intE q.num, mkRawNatLit q.den, s.ratioProof q, okE]
      power (← intern x) z q law
  else if ← isDefEq type (mkConst ``Nat) then
    let some n ← (Scalar.closed n).run | return
    let some k ← (Scalar.asNat n).run | return
    if k == 0 then equal z (← intern oneE) (app ``Steps.pow0 #[x])
    else power (← intern x) z k (app ``Steps.npower #[x, n, okE])
  else if ← isDefEq type (mkConst ``Int) then
    let some n ← (Scalar.closed n).run | return
    let some k ← (Scalar.asInt n).run | return
    if k == 0 then equal z (← intern oneE) (app ``Steps.zpow0 #[x])
    else power (← intern x) z k (app ``Steps.zpower #[x, n, okE])

def divE : Expr := q(fun x y : ℝ => x * y⁻¹)

def operation (f : Intern) (k : Nat) (z : Term) (e : Expr) : M Unit := do
  if z.zero then
    imply [] z.nn (mkConst ``Steps.zero_nn)
    rule [z.pos] .absurd (mkConst ``Steps.zero_no)
  else if literal? e == some 1 then
    imply [] z.pos (mkConst ``Steps.one_pos)
    equation [] z.form .zero (mkConst ``Real.log_one)
  else
    match_expr e with
    | Real.exp u =>
      imply [] z.pos (app ``Real.exp_pos #[u])
      equation [] z.form (← linear u) (app ``Real.log_exp #[u])
    | Real.sqrt u =>
      let x ← f u
      imply [] z.nn (app ``Real.sqrt_nonneg #[u])
      imply [z.pos] x.pos (app ``Steps.sqrt_b #[u])
      power x z (1 / 2) (app ``Steps.sqrt_power #[u])
    | Inv.inv _ _ x => inverse (← f x) z
    | HMul.hMul a b _ _ x y =>
      if ← reals a b then product (← f x) (← f y) z
    | HDiv.hDiv a b _ _ x y =>
      if ← reals a b then equal z (← f (divE.beta #[x, y])) (app ``Steps.div_eq #[x, y])
    | HPow.hPow a b _ _ x n =>
      if ← isDefEq a realE then pow f z x b n
    | Max.max _ _ x y => maximum k (← f x) (← f y) z
    | Min.min _ _ x y => minimum k (← f x) (← f y) z
    | _ => pure ()

/-- Register a tropical term and all relevant subterms and rules. -/
partial def intern (e : Expr) : M Term := withIncRecDepth do
  let e ← canonical e
  if let some t := (← get).termMap[e]? then return t
  if (← get).terms.size > 4096 then throwError "too many tropical terms"
  let h ← head e
  let t : Term := ⟨e, ← newCol (app ``Real.log #[e]), ← newAtom, ← newAtom, literal? h == some 0⟩
  modify fun s => { s with termMap := s.termMap.insert e t, terms := s.terms.push t }
  imply [t.pos] t.nn (app ``Steps.nn #[e])
  operation intern (← tick) t h
  let g ← read
  let h₂ ← head₂ e
  for proof in ← matchesFor g.mode g.attrs h₂ do fromProof intern proof
  for proof in ← withTransparency .default (g.extra h₂) do fromProof intern proof
  return t

/-! ### Running the solver -/

def run (goal : Expr) : M Expr := do
  let g ← read
  let x := Expr.fvar (← mkFreshFVarId)
  fact intern goal x true
  for h in g.facts do fromProof intern h
  let p ← Search.refute (← g.augment (← get).toProblem)
  let lam := mkLambda `h .default (mkApp (mkConst ``Not) goal) (p.abstract #[x])
  return contradiction goal lam

public def solve (goal : Expr) (setup : Scalar.Parser → MetaM Setup) :
    MetaM Expr := withNewMCtxDepth <| withReducible do
  let goal ← instantiateMVars goal
  unless ← isProp goal do throwError "trop: expected proposition"
  let parser ← Scalar.mkParser
  let config : Config := { (← setup parser) with attrs := registry.getState (← getEnv), parser }
  let proof ← ((run goal config).run' {}).run' {}
  unless ← processPostponed false do throwError "trop: unresolved universe constraints"
  let proof ← instantiateMVars proof
  if proof.hasMVar then throwError "trop: unassigned metavariables"
  return proof

end Compile

end Tropical.Trop.Internal
end

public section
namespace Tropical.Trop

/-! ## Generic norm rules for `trop` -/

namespace NormRule

attribute [trop_rule] norm_zero norm_one norm_neg
attribute [trop_rule (else := norm_mul_le)] norm_mul
attribute [trop_rule] norm_div norm_inv
attribute [trop_rule (else := norm_pow_le)] norm_pow
attribute [trop_rule] norm_zpow
attribute [trop_rule (else := norm_smul_le)] norm_smul
attribute [trop_rule]
  Prod.norm_mk norm_fst_le norm_snd_le
  ContinuousLinearMap.le_opNorm dist_eq_norm_sub
  norm_algebraMap' norm_star norm_abs_eq_norm
  IsUltrametricDist.norm_natCast_le_one IsUltrametricDist.norm_intCast_le_one
  Complex.norm_real Complex.norm_I Complex.norm_ofNat Complex.norm_natCast

@[trop_rule]
theorem complexRe (z : ℂ) : ‖z.re‖ ≤ ‖z‖ := Complex.abs_re_le_norm z

@[trop_rule]
theorem complexIm (z : ℂ) : ‖z.im‖ ≤ ‖z‖ := Complex.abs_im_le_norm z

@[trop_rule]
theorem norm_starRingEnd {E : Type*} [SeminormedCommRing E] [StarRing E] [NormedStarGroup E]
    (x : E) : ‖starRingEnd E x‖ = ‖x‖ := norm_star x

@[trop_rule]
theorem realNorm_abs (x : ℝ) : |x| = ‖x‖ := (Real.norm_eq_abs x).symm

@[trop_rule]
theorem realNorm_trop (x : ℝ) :
    Trigger ‖x‖ (x ≤ ‖x‖ ∧ (0 ≤ x → ‖x‖ ≤ x)) :=
  ⟨le_abs_self _, fun h => (abs_of_nonneg h).le⟩

@[trop_rule]
theorem dist_trop {E : Type*} [PseudoMetricSpace E] (x y : E) :
    Trigger (dist x y) (0 ≤ dist x y) :=
  dist_nonneg

variable {E : Type*} [SeminormedAddGroup E]

@[trop_rule]
theorem norm_trop (x : E) : Trigger ‖x‖ (0 ≤ ‖x‖) := norm_nonneg x

variable [IsUltrametricDist E]

@[trop_rule]
theorem ultraAdd (x y : E) :
    Trigger ‖x + y‖
      ((‖x + y‖ ≤ ‖x‖ ∨ ‖x + y‖ ≤ ‖y‖) ∧
      Defer ((‖x‖ ≤ ‖x + y‖ ∨ ‖x‖ ≤ ‖y‖) ∧
             (‖y‖ ≤ ‖x‖ ∨ ‖y‖ ≤ ‖x + y‖))) := by
  have h (a b : E) := le_max_iff.mp (IsUltrametricDist.norm_add_le_max a b)
  exact ⟨h x y, by simpa using h (x + y) (-y), by simpa using h (-x) (x + y)⟩

@[trop_rule]
theorem ultraSub (x y : E) :
    Trigger ‖x - y‖
      ((‖x - y‖ ≤ ‖x‖ ∨ ‖x - y‖ ≤ ‖y‖) ∧
      Defer ((‖x‖ ≤ ‖x - y‖ ∨ ‖x‖ ≤ ‖y‖) ∧
             (‖y‖ ≤ ‖x‖ ∨ ‖y‖ ≤ ‖x - y‖))) := by
  simpa only [sub_eq_add_neg, norm_neg] using ultraAdd x (-y)

end NormRule

/-! ## User interface -/

lemma expLE {x y : ℝ} (h : x ≤ y) : Real.exp x ≤ Real.exp y :=
  Real.exp_le_exp.mpr h
lemma expLT {x y : ℝ} (h : x < y) : Real.exp x < Real.exp y :=
  Real.exp_lt_exp.mpr h
lemma expEq {x y : ℝ} (h : x = y) : Real.exp x = Real.exp y :=
  congrArg _ h
lemma expNe {x y : ℝ} (h : x ≠ y) : Real.exp x ≠ Real.exp y :=
  fun e => h (Real.exp_injective e)

meta section

open Lean Meta Elab Tactic

def proveWith (goal : Expr) (facts : Array Expr) (extra : Expr → MetaM (Array Expr))
    (mode : Name := .anonymous) : MetaM Expr :=
  Internal.Compile.solve goal fun _ => pure { mode, facts, extra }

def prove (goal : Expr) (facts : Array Expr) : MetaM Expr :=
  proveWith goal facts fun _ => pure #[]

private partial def exponential (e : Expr) : MetaM Expr := withIncRecDepth do
  let ty ← instantiateMVars (← inferType e)
  if ty.isAppOfArity ``And 2 then
    let p ← exponential (.proj ``And 0 e)
    let q ← exponential (.proj ``And 1 e)
    return ← mkAppM ``And.intro #[p, q]
  let thm ←
    if ty.le?.isSome then pure ``expLE
    else if ty.lt?.isSome then pure ``expLT
    else if ty.eq?.isSome then pure ``expEq
    else if ty.isAppOf ``Ne then pure ``expNe
    else throwError "expected a comparison"
  mkAppM thm #[e]

/-- `lin% h` exponentiates a real comparison (≤, <, =, ≠) or explicit conjunction
of such comparisons. E.g. `trop [lin% show a ≤ b from ...]`. -/
elab "lin% " h:term : term => do
  exponential (← Term.withSynthesize (Term.elabTerm h none))

syntax tropArg := "*" <|> term
syntax tropArgs := " [" tropArg,* "]"

/-- Elaborate a list of facts, adding local hypotheses when `*` or no list. -/
def elabFacts (args? : Option (TSyntax ``tropArgs)) : TacticM (Array Expr) := do
  let mut facts := #[]
  let mut locals := args?.isNone
  if let some args := args? then
    let `(tropArgs| [$args,*]) := args | throwUnsupportedSyntax
    for a in args.getElems do
      match a with
      | `(tropArg| *) => locals := true
      | `(tropArg| $e:term) => facts := facts.push (← elabTerm e none)
      | _ => throwUnsupportedSyntax
  if locals then
    for id in (← getPropHyps).reverse do
      if !(← instantiateMVars (← id.getType)).hasMVar then
        facts := facts.push (.fvar id)
  return facts

elab &"trop" args:(tropArgs)? : tactic =>
  closeMainGoalUsing `trop fun goal _ => do
    prove goal (← elabFacts args)

macro &"lintrop" " [" hs:term,* "]" : tactic =>
  `(tactic|
    (first
     | apply Real.exp_le_exp.mp
     | apply Real.exp_lt_exp.mp
     | apply Real.exp_injective
     trop [$[lin% $hs],*]))

end


namespace Pay

@[trop_rule pay]
theorem sum (x y : ℝ) :
    Trigger (x + y)
      ((x + y ≤ 2 * x ∨ x + y ≤ 2 * y) ∧
       (0 ≤ x → y ≤ x + y) ∧
       (0 ≤ y → x ≤ x + y)) := by
  refine ⟨?_, fun h => le_add_of_nonneg_left h, fun h => le_add_of_nonneg_right h⟩
  rw [two_mul, two_mul]
  exact (le_total y x).imp (add_le_add_right · x) (add_le_add_left · y)

attribute [trop_rule pay] norm_add_le norm_sub_le

@[trop_rule pay]
theorem sci_pos (m d : ℕ) :
    (OfScientific.ofScientific m false d : ℝ) = m * 10 ^ d := by
  simp [NNRatCast.ofScientific_eq_ite]

@[trop_rule pay]
theorem sci_neg (m d : ℕ) :
    (OfScientific.ofScientific m true d : ℝ) = m / 10 ^ d := by
  simp [NNRatCast.ofScientific_eq_ite]

@[trop_rule pay]
theorem cast_norm (n : ℕ) : Trigger (n : ℝ) (0 ≤ (n : ℝ)) := Nat.cast_nonneg n

/-! ### Power-of-two certificates for numerals -/

theorem two_gt_one : (1 : ℝ) < 2 := one_lt_two

-- For casts, match the syntactic form of the encountered term
-- (raw literal vs. OfNat form) so that the solver identifies them.
theorem cast_zero : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
theorem cast_one : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one

theorem cast_rawZero : ((nat_lit 0 : ℕ) : ℝ) = 0 := Nat.cast_zero
theorem cast_rawOne : ((nat_lit 1 : ℕ) : ℝ) = 1 := Nat.cast_one

theorem many (n : ℕ) (h : decide (2 ≤ n) = true) : n.AtLeastTwo :=
  ⟨of_decide_eq_true h⟩

variable (n : ℕ) [n.AtLeastTwo]

theorem cast_many : (n : ℝ) = ofNat(n) := rfl

theorem cast_many' : ((ofNat(n) : ℕ) : ℝ) = ofNat(n) := rfl

theorem pow2 (m : ℕ) (h : decide (n = 2 ^ m) = true) :
    (ofNat(n) : ℝ) = 2 ^ m := by
  rw [← cast_many n]
  exact_mod_cast of_decide_eq_true h

theorem pow10 (m : ℕ) (h : decide (n = 10 ^ m) = true) :
    (ofNat(n) : ℝ) = 10 ^ m := by
  rw [← cast_many n]
  exact_mod_cast of_decide_eq_true h

theorem bracket (a b : ℕ) (h : decide (2 ^ a < n ∧ n < 2 ^ b) = true) :
    (2 : ℝ) ^ a < ofNat(n) ∧ ofNat(n) < (2 : ℝ) ^ b := by
  rw [← cast_many n]
  exact_mod_cast of_decide_eq_true h

open Lean

meta section

open Internal (okE)

private def numeralThm (name : Name) (n : ℕ) : Expr :=
  let lit := mkRawNatLit n
  mkApp2 (mkConst name) lit (mkApp2 (mkConst ``many) lit okE)

private def castThm (n : ℕ) (raw : Bool) : Expr :=
  if n == 0 then mkConst (if raw then ``cast_rawZero else ``cast_zero)
  else if n == 1 then mkConst (if raw then ``cast_rawOne else ``cast_one)
  else numeralThm (if raw then ``cast_many else ``cast_many') n

private def factsOfNat (n : ℕ) : Array Expr := Id.run do
  if n ≤ 1 then return #[]
  if n == 2 then return #[mkConst ``two_gt_one]
  let k := n.log2
  if k ≥ 1024 then return #[]
  if n == 2 ^ k then
    return #[mkApp2 (numeralThm ``pow2 n) (mkNatLit k) okE]
  let bounds := mkApp3 (numeralThm ``bracket n) (mkNatLit k) (mkNatLit (k + 1)) okE
  if n % 100 == 0 then
    let d := (toString n).length - 1
    if n == 10 ^ d then
      return #[bounds, mkApp2 (numeralThm ``pow10 n) (mkNatLit d) okE]
  return #[bounds]

private def numeral? (x : Expr) : Option Nat :=
  match_expr x with
  | OfNat.ofNat _ n _ => n.rawNatLit?
  | _ => none

/-- Facts for `pay` on numerals and casts. -/
def extra (x : Expr) : MetaM (Array Expr) := do
  if let some n := numeral? x then return factsOfNat n
  if x.isAppOfArity ``NatCast.natCast 3 || x.isAppOfArity ``Nat.cast 3 then
    if let some n := x.appArg!.rawNatLit? then return #[castThm n true]
    if let some n := numeral? x.appArg! then return #[castThm n false]
  return #[]

def prove (goal : Expr) (facts : Array Expr) : MetaM Expr :=
  proveWith goal facts extra `pay

open Lean.Elab.Tactic in
elab &"pay" args:(tropArgs)? : tactic =>
  closeMainGoalUsing `pay fun goal _ => do
    prove goal (← elabFacts args)

end
end Pay

end Tropical.Trop

end

end OAI.Analysis.AsymptoticField
