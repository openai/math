module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# VPrice: arithmetic with vectors

A front end to `price` supporting vectors in real normed spaces.

Pipeline:

* `prop`: translate propositions to scalar, including
  recursive rewriting of scalar expressions (`scalar`),
  norm expressions (`norm`),
  and expansions under probes (`project`).
  Each returns rewritten expression + proof, memoized.
* Meanwhile collect probes (weighted real linear functionals) and norm nodes.
  Then generate `constraints`: a few rounds of probe-vs-node, generating
  more probes and scalar constraints (`constrain`, using `project`).
* `prove` by sending all of this to `price`.

As in price, we specialize to canonical notation/instances. The functions
below can assume, for example, that if they recognize a type as a product,
that space's structures are the usual ones (defeq). This enables direct
proof generation without needing to check defeq at each step (of course,
checked ultimately by kernel). The `plug` functions are important for
also getting many terms *syntactically* identical (for scalar reasoning):
e.g. CLM application or Prod projection on vector variables in spaces
for which we've fixed a choice of representatives and instances.

# Certificates

Facts about weighted probes (continuous real linear functionals with a norm bound),
operations on them, and rewrite/congruence steps used to reduce vector constraints
to scalar constraints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice

set_option autoImplicit false

public section
noncomputable section
namespace K

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `p` is a probe of weight `w`. -/
structure Acts (p : E → ℝ) (w : ℝ) : Prop where
  add (x y : E) : p (x + y) = p x + p y
  scale (r : ℝ) (x : E) : p (r • x) = r * p x
  nonneg : 0 ≤ w
  bound (x : E) : |p x| ≤ w * ‖x‖

theorem identity : Acts (fun t => t) 1 where
  add _ _ := rfl
  scale _ _ := rfl
  nonneg := zero_le_one
  bound _ := by simp

private theorem existsProbe (x : E) : ∃ p, Acts p 1 ∧ p x = ‖x‖ := by
  obtain ⟨f, h, e⟩ := exists_dual_vector'' ℝ x
  refine ⟨f, ⟨map_add f, map_smul f, zero_le_one, fun y => ?_⟩, e⟩
  exact (f.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- Witness for a norm. -/
def witness (x : E) : E → ℝ := (existsProbe x).choose

theorem witnessAct (x : E) : Acts (witness x) 1 := (existsProbe x).choose_spec.1

/-! ## Facts supplied to the price solver -/

/-- Preferred spelling for a norm atom in the scalar problem. -/
@[expose, reducible] def length (x : E) : ℝ := ‖x‖

omit [NormedSpace ℝ E] in
theorem length_nn (x : E) : 0 ≤ length x := norm_nonneg _

theorem attains (x : E) (n a : ℝ) (en : ‖x‖ = n) (ea : witness x x = a) :
    a = n :=
  ea.symm.trans ((existsProbe x).choose_spec.2.trans en)

section
variable {p : E → ℝ} {w : ℝ} (h : Acts p w)
include h

theorem bounds (z : ℝ) (e : w = z) (x : E) (n a : ℝ) (en : ‖x‖ = n) (ea : p x = a) :
    a ≤ z * n ∧ -a ≤ z * n := by
  subst z; subst n; subst a
  exact ⟨(le_abs_self _).trans (h.bound _), (neg_le_abs _).trans (h.bound _)⟩

theorem bounds_one (e : w = 1) (x : E) (n a : ℝ) (en : ‖x‖ = n) (ea : p x = a) :
    a ≤ n ∧ -a ≤ n := by
  simpa only [one_mul] using bounds h 1 e x n a en ea

/-! ## Linearity certificates for reducing the probe applications -/

theorem pzero : p 0 = 0 := by
  simpa using h.scale 0 0

private theorem neg_p (x : E) : p (-x) = -p x := by
  simpa using h.scale (-1) x

theorem padd (x y : E) (a b : ℝ) (hx : p x = a) (hy : p y = b) :
    p (x + y) = a + b := by rw [h.add, hx, hy]

theorem pneg (x : E) (a : ℝ) (hx : p x = a) : p (-x) = -a := by rw [neg_p h, hx]

theorem psub (x y : E) (a b : ℝ) (hx : p x = a) (hy : p y = b) :
    p (x - y) = a - b := by rw [sub_eq_add_neg, h.add, neg_p h, hx, hy, sub_eq_add_neg]

theorem pscale (r : ℝ) (x : E) (s a : ℝ) (er : r = s) (hx : p x = a) :
    p (r • x) = s * a := by rw [h.scale, er, hx]

theorem pnsmul (r : ℕ) (x : E) (s a : ℝ) (er : (r : ℝ) = s) (hx : p x = a) :
    p (r • x) = s * a := by
  simpa only [Nat.cast_smul_eq_nsmul] using pscale h r x s a er hx

theorem pzsmul (r : ℤ) (x : E) (s a : ℝ) (er : (r : ℝ) = s) (hx : p x = a) :
    p (r • x) = s * a := by
  simpa only [Int.cast_smul_eq_zsmul] using pscale h r x s a er hx

end

theorem preal {p : ℝ → ℝ} {w : ℝ} (h : Acts p w)
    (r s a : ℝ) (e : r = s) (hx : p 1 = a) : p r = s * a := by
  simpa using pscale h r 1 s a e hx

/-! ## Probe extensions -/

private theorem pullW {p : F → ℝ} {w : ℝ} (h : Acts p w)
    (f : E → F) (c : ℝ) (hc : 0 ≤ c)
    (a : ∀ x y, f (x + y) = f x + f y)
    (s : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (b : ∀ x, ‖f x‖ ≤ c * ‖x‖) :
    Acts (fun x => p (f x)) (w * c) where
  add _ _ := by rw [a, h.add]
  scale _ _ := by rw [s, h.scale]
  nonneg := mul_nonneg h.nonneg hc
  bound x := by rw [mul_assoc]; exact (h.bound _).trans (mul_le_mul_of_nonneg_left (b x) h.nonneg)

private theorem pull {p : F → ℝ} {w : ℝ} (h : Acts p w)
    (f : E → F)
    (a : ∀ x y, f (x + y) = f x + f y)
    (s : ∀ (r : ℝ) x, f (r • x) = r • f x)
    (b : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Acts (fun x => p (f x)) w := by
  simpa only [mul_one] using
    pullW h f 1 zero_le_one a s (by simpa only [one_mul] using b)

theorem pfst {p : E → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x : E × F => p x.1) w :=
  pull h _ (fun _ _ => rfl) (fun _ _ => rfl) norm_fst_le

theorem psnd {p : F → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x : E × F => p x.2) w :=
  pull h _ (fun _ _ => rfl) (fun _ _ => rfl) norm_snd_le

-- Nondependent function space (including X d)

theorem peval {ι : Type v} [Fintype ι] (i : ι) {p : E → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x : ι → E => p (x i)) w :=
  pull h _ (fun _ _ => rfl) (fun _ _ => rfl) (fun x => norm_le_pi_norm x i)

theorem pre {p : ℝ → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x : ℂ => p x.re) w :=
  pull h _ (fun _ _ => rfl) (fun _ _ => by simp) Complex.abs_re_le_norm

theorem pim {p : ℝ → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x : ℂ => p x.im) w :=
  pull h _ (fun _ _ => rfl) (fun _ _ => by simp) Complex.abs_im_le_norm

theorem pleft (x : E) {p : F → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun f : E →L[ℝ] F => p (f x)) (w * ‖x‖) :=
  pullW h _ _ (norm_nonneg _) (fun _ _ => rfl) (fun _ _ => rfl)
    fun f => (f.le_opNorm _).trans_eq (mul_comm ..)

theorem pright (f : E →L[ℝ] F) {p : F → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x => p (f x)) (w * ‖f‖) :=
  pullW h _ _ (norm_nonneg _) (map_add _) (map_smul _) f.le_opNorm

section
variable [NormedSpace ℂ E]

theorem pcsLeft (x : E) {p : E → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun c : ℂ => p (c • x)) (w * ‖x‖) :=
  pullW h _ _ (norm_nonneg _) (fun _ _ => add_smul ..) (fun _ _ => smul_assoc ..)
    fun c => by rw [norm_smul, mul_comm]

theorem pcsRight (c : ℂ) {p : E → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x : E => p (c • x)) (w * ‖c‖) :=
  pullW h _ _ (norm_nonneg _) (fun _ _ => smul_add ..) (fun _ _ => smul_comm ..)
    fun x => le_of_eq (norm_smul c x)

variable [NormedSpace ℂ F]

-- Keep the real domain instance as a parameter for uniform left/right signatures.

set_option linter.unusedSectionVars false in
theorem pcLeft (x : E) {p : F → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun f : E →L[ℂ] F => p (f x)) (w * ‖x‖) :=
  pullW h _ _ (norm_nonneg _) (fun _ _ => rfl) (fun _ _ => rfl)
    fun f => (f.le_opNorm _).trans_eq (mul_comm ..)

theorem pcRight (f : E →L[ℂ] F) {p : F → ℝ} {w : ℝ} (h : Acts p w) :
    Acts (fun x => p (f x)) (w * ‖f‖) :=
  pullW h _ _ (norm_nonneg _) (map_add _) (f.map_smul_of_tower) f.le_opNorm

end

/-! ## Norm simplifications -/

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem prod (x : E × F) (a b : ℝ) (e : ‖x.1‖ = a) (f : ‖x.2‖ = b) :
    ‖x‖ = max a b := by rw [← e, ← f]; rfl

section
omit [NormedSpace ℝ E]
theorem zero : ‖(0 : E)‖ = 0 := norm_zero

theorem neg (x : E) (a : ℝ) (e : ‖x‖ = a) : ‖-x‖ = a := (norm_neg x).trans e

theorem dist (x y : E) (a : ℝ) (e : ‖x - y‖ = a) :
    Dist.dist x y = a := (dist_eq_norm_sub x y).trans e

theorem eq (x y : E) (a : ℝ) (e : ‖x - y‖ = a) :
    (x = y) = (a ≤ 0) := propext (by simp [← e, sub_eq_zero])
end

theorem scale (r : ℝ) (x : E) (s a : ℝ) (f : r = s) (e : ‖x‖ = a) :
    ‖r • x‖ = |s| * a := by rw [norm_smul, Real.norm_eq_abs, e, f]

omit [NormedSpace ℝ E] in
theorem cscale [NormedSpace ℂ E] (r : ℂ) (x : E) (s a : ℝ) (f : ‖r‖ = s) (e : ‖x‖ = a) :
    ‖r • x‖ = s * a := by rw [norm_smul, e, f]

theorem real (x a : ℝ) (e : x = a) : ‖x‖ = |a| := by rw [Real.norm_eq_abs, e]

theorem realOne : ‖(1 : ℝ)‖ = 1 := norm_one

theorem cast (r s : ℝ) (e : r = s) : ‖(r : ℂ)‖ = |s| := by
  rw [Complex.norm_real, Real.norm_eq_abs, e]

theorem cone : ‖(1 : ℂ)‖ = 1 := norm_one

theorem exp (z : ℂ) (r : ℝ) (e : z.re = r) :
    ‖Complex.exp z‖ = Real.exp r := by rw [Complex.norm_exp, e]

/-! ## Congruence helpers -/

theorem unary {α : Type} (f : α → α) (x a : α) (e : x = a) : f x = f a := congrArg f e

theorem binary {α β : Type} (f : α → α → β)
    (x y a b : α) (e : x = a) (g : y = b) : f x y = f a b := by rw [e, g]

end K
end
end

/-!
# Probes and vector syntax
-/

meta section

open Lean Meta Qq

public section
/-- Options. -/
structure Config extends Price.Config where
  splitProd : Bool := false
  factor : Bool := true
  projections : Bool := true
  operators : Bool := true
  witnesses : Bool := false
  weights : Bool := false
  depth : Nat := 1
  rounds : Nat := 3
  prune : Bool := true
  deriving Inhabited
end

def real := q(ℝ)
def complex := q(ℂ)
def zero := q((0 : ℝ))
def one := q((1 : ℝ))

def add (x y : Q(ℝ)) : Expr := q($x + $y)
def sub (x y : Q(ℝ)) : Expr := q($x - $y)
def mul (x y : Q(ℝ)) : Expr := q($x * $y)
def neg (x : Q(ℝ)) : Expr := q(-$x)
def abs (x : Q(ℝ)) : Expr := q(|$x|)
def maximum (x y : Q(ℝ)) : Expr := q(max $x $y)

structure Space where
  -- We intern spaces up to reducible-and-instances equality. As everywhere,
  -- this assumes coherent synthesis and operation/instance spellings.
  u : Level
  type : Expr
  ag : Expr
  ns : Expr
  real : Bool
  complex : Bool

namespace Space

def group (s : Space) (n : Name) := mkApp2 (mkConst n [s.u]) s.type s.ag
def inst (s : Space) (n : Name) := mkApp (s.group n) s.ns
def args (s : Space) := #[s.type, s.ag, s.ns]

def vsub' (u : Level) (T : Q(Type $u))
    (_ag : Q(NormedAddCommGroup $T)) (x y : Q($T)) : Expr :=
  q($x - $y)

def vsub (s : Space) (x y : Expr) : Expr :=
  vsub' s.u s.type s.ag x y

def length (s : Space) (x : Expr) := mkApp (s.group ``K.length) x

end Space

/-- Certified rewrite of a real expression (or proposition).
No proof means defeq, preferably syntactically identical. -/
structure R where
  out : Expr
  eq? : Option Expr := none

def rflR (x : Expr) : R := ⟨x, none⟩
def rwR (x h : Expr) : R := ⟨x, some h⟩

def R.eq (r : R) (ty : Expr := real) :=
  r.eq?.getD (mkApp2 (mkConst ``Eq.refl [1]) ty r.out)

def unary (f x : Expr) (a : R) (dom : Expr := real) : R :=
  let eq := a.eq?.map (mkApp5 (mkConst ``K.unary) dom f x a.out)
  ⟨f.beta #[a.out], eq⟩

def binary (f x y : Expr) (a b : R) (dom : Expr := real) (cod : Expr := real) : R :=
  let eq :=
    if a.eq?.isSome || b.eq?.isSome then
      some <| mkApp9 (mkConst ``K.binary) dom cod f x y a.out b.out (a.eq dom) (b.eq dom)
    else none
  ⟨f.beta #[a.out, b.out], eq⟩

/-- A linear slot in an operator. `cert` takes a probe's function,
weight and certificate and returns a certificate of the composite probe.
`factor` updates weight by multiplying by that vector's norm. -/
structure Slot where
  space : Space
  plug : Expr → Expr
  cert : Expr
  factor : Option (Space × Expr) := none

structure Root where
  space : Space
  /-- Dual witnessing `target?` (none: identity on ℝ). -/
  target? : Option Expr := none

def Root.finish (r : Root) (x : Expr) : Expr :=
  if let some y := r.target? then mkApp2 (r.space.inst ``K.witness) y x else x

/-- A root composed with a path of operators.

`fn` is a lambda representing the whole probe (with `Acts` certificate).
We can also just apply `plug` (the operator path) then `finish` (the root);
this gives the same result up to definitional equality.

The number of weight factors accumulated is called `degree`. -/
structure Probe where
  root : Root
  space : Space
  slots : List Slot
  degree : Nat
  fn : Expr
  weight : Expr
  act : Expr

def Probe.plug (p : Probe) (x : Expr) := p.slots.foldl (fun v s => s.plug v) x

def lam (s : Space) (x : Expr) := mkLambda `v .default s.type x

def Root.probe (r : Root) : Probe :=
  let fn := lam r.space (r.finish (.bvar 0))
  let act :=
    if let some y := r.target? then mkApp (r.space.inst ``K.witnessAct) y
    else mkConst ``K.identity
  ⟨r, r.space, [], 0, fn, one, act⟩

def Probe.h (p : Probe) (f : Expr) := mkApp3 f p.fn p.weight p.act
def Probe.cert (p : Probe) (n : Name) := p.h (p.space.inst n)

def Probe.extend (p : Probe) (s : Slot) : Probe :=
  let (d, w) := if let some (t, x) := s.factor then (p.degree + 1, mul p.weight (t.length x))
    else (p.degree, p.weight)
  let f := lam s.space (p.fn.bindingBody!.instantiate1 (s.plug (.bvar 0)))
  ⟨p.root, s.space, s :: p.slots, d, f, w, p.h s.cert⟩

/-- Vector expansion redex under a probe. -/
inductive Redex where
  | zero
  | add (x y : Expr)
  | sub (x y : Expr)
  | neg (x : Expr)
  | scale (cert : Name) (arg coeff x : Expr)
  /-- Expand a real argument over the basis `1`. -/
  | scalar (x : Expr)

/-- Vector syntax head. Unknown terms are treated as opaque atoms. -/
inductive Shape where
  | atom
  | expand (what : Redex)
  | unary (slot : Slot) (x : Expr)
  | binary (left right : Slot) (x y : Expr) (plug : Expr → Expr → Expr)

structure View where
  expr : Expr
  shape : Shape

/-- Scalar expansion + array of leaf atoms involving the probe.
Used to prune useless constraints; sentinel atom `zero` to always keep. -/
structure Poly where
  result : R
  leaves : Array Expr

/-- A norm for which we want constraints. -/
structure Node where
  space : Space
  x : Expr
  norm : R

/-- Role of the occurrence of a norm:
a weight-only occurrence (`sparse`, low interest),
a desired lower estimate by probes (`node`),
or desired upper estimate too via a witness (`dual`). -/
inductive Need where
  | sparse
  | node
  | dual
  deriving BEq, Hashable

/-- Cheap polarity guess for where we want witnesses. -/
inductive Pol where
  | pos
  | neg
  | both
  deriving BEq, Hashable

def Pol.flip : Pol → Pol
  | .pos => .neg
  | .neg => .pos
  | .both => .both

structure Cache where
  cfg : Config
  spaces : Array Space := #[]
  types : Std.HashMap Expr (Option Space) := {}
  exposed : Std.HashMap Expr Expr := {}
  views : Std.HashMap (Expr × Expr) View := {}
  results : Std.HashMap (Expr × Pol) R := {}
  props : Std.HashMap (Expr × Pol) R := {}
  norms : Std.HashMap (Expr × Expr × Need) R := {}
  expansions : Std.HashMap (Expr × Option Expr × Expr) Poly := {}
  weights : Std.HashMap Expr R := {}
  descent : Std.HashSet (Expr × Expr) := {}
  nodes : Array Node := #[]
  nodeKeys : Std.HashSet (Expr × Expr) := {}
  probes : Array Probe := #[]
  probeKeys : Std.HashSet Expr := {}
  facts : Array (Array Expr × Expr) := #[]
  targets : Std.HashSet Expr := Std.HashSet.ofList [zero]
  nonneg : Std.HashSet Expr := {}
  count : Nat := 0

abbrev M := StateRefT Cache MetaM

def cfg : M Config := return (← get).cfg

def step : M Unit := do
  Core.checkSystem "vprice"
  if (← get).count > 32768 then throwError "vprice problem too large"
  modify fun s => {s with count := s.count + 1}

def node (s : Space) (x : Expr) (r : R) : M Unit := do
  let k := (s.type, x)
  unless (← get).nodeKeys.contains k do
    modify fun c => {c with nodes := c.nodes.push ⟨s, x, r⟩, nodeKeys := c.nodeKeys.insert k}

def probe (p : Probe) : M Unit := do
  unless (← get).probeKeys.contains p.fn do
    modify fun c => {c with probes := c.probes.push p, probeKeys := c.probeKeys.insert p.fn}
    if p.space.real then node p.space one (rwR one (mkConst ``K.realOne))

def target (atoms : Array Expr) : M Unit :=
  modify fun c => {c with targets := atoms.foldl (·.insert ·) c.targets}

def fact (atoms : Array Expr) (h : Expr) : M Unit :=
  modify fun c => {c with facts := c.facts.push (atoms, h)}

/-! ## Recognizing spaces and syntax -/

def agTy (u : Level) (T : Q(Type $u)) : Expr := q(NormedAddCommGroup $T)

def nsTy (complex : Bool) (u : Level) (T : Q(Type $u))
    (_ag : Q(NormedAddCommGroup $T)) : Expr :=
  if complex then q(NormedSpace ℂ $T) else q(NormedSpace ℝ $T)

def synth? (t : Expr) : MetaM (Option Expr) := do
  return (← trySynthInstance t).toOption

def complexInst? (s : Space) : M (Option Expr) :=
  synth? (nsTy true s.u s.type s.ag)

def same (x y : Expr) : MetaM Bool :=
  if x == y then return true
  else withNewMCtxDepth <| withImplicit <| isDefEq x y

def spaceAux (t : Expr) : M (Option Space) := do
  let some u := (← getLevel t).dec | return none
  for s in (← get).spaces do
    if ← same t s.type then return some s
  let some ag ← synth? (agTy u t) | return none
  let some ns ← synth? (nsTy false u t ag) | return none
  let s : Space := ⟨u, t, ag, ns, ← same t real, ← same t complex⟩
  modify fun c => {c with spaces := c.spaces.push s}
  return some s

def space? (t : Expr) : M (Option Space) := do
  if let some r := (← get).types[t]? then return r
  let r ← spaceAux t
  modify fun c => {c with types := c.types.insert t r}
  return r

def space (t : Expr) : M Space := do
  let some s ← space? t | throwError "vprice expected real normed space {t}"
  return s

def complexCoord (z : Expr) (re : Bool) : Option Expr :=
  match_expr z with
  | Complex.mk a b => some (if re then a else b)
  | Complex.ofReal x => some (if re then x else zero)
  | Complex.I => some (if re then zero else one)
  | _ => none

def unfoldStep (x : Expr) (recFn : Expr → M Expr) : M (Option Expr) := do
  let f := x.getAppFn
  match f with
  | .mdata _ y => return mkAppN y x.getAppArgs
  | .letE _ _ v b _ => return mkAppN (b.instantiate1 v) x.getAppArgs
  | .lam .. => if x.isApp then return x.headBeta
  | .fvar i =>
    if (← cfg).zeta then
      if let some v := (← i.getDecl).value? then
        return mkAppN (← instantiateMVars v) x.getAppArgs
  | .const n us =>
    if n == ``Prod.fst || n == ``Prod.snd then
      let args := x.getAppArgs
      if let some arg := args[2]? then
        let y ← recFn arg
        if y.isAppOfArity ``Prod.mk 4 then
          return mkAppRange (y.getArg! (if n == ``Prod.fst then 2 else 3)) 3 args.size args
    else if (n == ``Complex.re || n == ``Complex.im) && x.isApp then
      return complexCoord (← recFn x.appArg!) (n == ``Complex.re)
    if (← cfg).unfoldTags && Price.unfoldAttr.hasTag (← getEnv) n then
      if let .defnInfo c ← getConstInfo n then
        return (c.value.instantiateLevelParams c.levelParams us).beta x.getAppArgs
  | _ => pure ()
  return none

/-- Expose the head, possibly unfolding tagged definitions/lets and doing
some projection reductions. Output is defeq, and annotation-clean on the
application spine (so we can use spine expressions such as `e.appFn!` in
branches of syntactic `match_expr`). -/
partial def head (x : Expr) : M Expr := withIncRecDepth do
  let x := x.cleanupAnnotations
  if let some y := (← get).exposed[x]? then return y
  step
  let y ← if let some y ← unfoldStep x head then head y else pure x
  modify fun c => {c with exposed := c.exposed.insert x y}
  return y

structure Product where
  fst : Space
  snd : Space

def product? (s : Space) : M (Option Product) := do
  let t ← whnfR s.type
  unless t.isAppOfArity ``Prod 2 do return none
  let some a ← space? t.appFn!.appArg! | return none
  let some b ← space? t.appArg! | return none
  return some ⟨a, b⟩

def Product.proj (p : Product) (fst : Bool) (x : Expr) :=
  let proj := if fst then ``Prod.fst else ``Prod.snd
  mkApp3 (mkConst proj [p.fst.u, p.snd.u]) p.fst.type p.snd.type x

def two (a b : Space) (n : Name) :=
  mkAppN (mkConst n [a.u, b.u]) (a.args ++ b.args)

def mkBinary (a b : Space) (x y left right : Expr) (plug : Expr → Expr → Expr) : Shape :=
  .binary ⟨a, (plug · y), mkApp left y, some (b, y)⟩
          ⟨b, plug x, mkApp right x, some (a, x)⟩ x y plug

def appl (u v : Level) (A : Q(Type $u)) (_ : Q(NormedAddCommGroup $A))
    (_ : Q(NormedSpace ℝ $A))
    (B : Q(Type $v)) (_ : Q(NormedAddCommGroup $B)) (_ : Q(NormedSpace ℝ $B))
    (f : Q($A →L[ℝ] $B)) (x : Q($A)) : Expr :=
  q($f $x)

def cappl (u v : Level) (A : Q(Type $u)) (_ : Q(NormedAddCommGroup $A))
    (_ : Q(NormedSpace ℂ $A))
    (B : Q(Type $v)) (_ : Q(NormedAddCommGroup $B)) (_ : Q(NormedSpace ℂ $B))
    (f : Q($A →L[ℂ] $B)) (x : Q($A)) : Expr :=
  q($f $x)

def mapShape (b : Space) (t domain f x : Expr) : M Shape := do
  unless (← cfg).operators do return .atom
  let z ← whnfR t
  unless z.isAppOfArity ``ContinuousLinearMap 13 && (z.getArg! 4).isAppOf ``RingHom.id do
    return .atom
  let c ← same (z.getArg! 0) complex
  unless ← pure c <||> same (z.getArg! 0) real do return .atom
  let some a ← space? domain | return .atom
  let some ab ← space? t | return .atom
  if c then
    let some i ← complexInst? a | return .atom
    let some j ← complexInst? b | return .atom
    let cert := fun n => mkApp2 (two a b n) i j
    return mkBinary ab a f x (cert ``K.pcLeft) (cert ``K.pcRight)
      (cappl a.u b.u a.type a.ag i b.type b.ag j)
  return mkBinary ab a f x (two a b ``K.pleft) (two a b ``K.pright)
    (appl a.u b.u a.type a.ag a.ns b.type b.ag b.ns)

def csmul (u : Level) (A : Q(Type $u)) (_ : Q(NormedAddCommGroup $A))
    (_ : Q(NormedSpace ℂ $A)) (c : Q(ℂ)) (x : Q($A)) : Expr :=
  q($c • $x)

def complexShape (s : Space) (r x : Expr) : M Shape := do
  unless (← cfg).operators do return .atom
  let some i ← complexInst? s | return .atom
  return mkBinary (← space complex) s r x
    (mkApp (s.inst ``K.pcsLeft) i) (mkApp (s.inst ``K.pcsRight) i)
    (csmul s.u s.type s.ag i)

def piShape (s : Space) (x : Expr) : M Shape := do
  unless (← cfg).projections && x.isApp do return .atom
  let f := x.appFn!
  let t ← whnfR (← inferType f)
  let .forallE _ i b .default := t | return .atom
  if b.hasLooseBVars then return .atom
  let some u := (← getLevel i).dec | return .atom
  let some ft ← synth? (mkApp (mkConst ``Fintype [u]) i) | return .atom
  let some a ← space? t | return .atom
  let k := x.appArg!
  let cert := mkAppN (mkConst ``K.peval [s.u, u]) (s.args ++ #[i, ft, k])
  return .unary ⟨a, (mkApp · k), cert, none⟩ f

def prodShape (fst : Bool) (x : Expr) : M Shape := do
  unless (← cfg).projections do return .atom
  let some s ← space? (← inferType x) | return .atom
  let some p ← product? s | return .atom
  let cert := two p.fst p.snd (if fst then ``K.pfst else ``K.psnd)
  return .unary ⟨s, p.proj fst, cert, none⟩ x

def nat (x : Q(ℕ)) : Expr := q(($x : ℝ))
def int (x : Q(ℤ)) : Expr := q(($x : ℝ))

def smulShape (s : Space) (a r x : Expr) : M Shape := do
  if ← same a real then return .expand (.scale ``K.pscale r r x)
  if ← same a complex then return ← complexShape s r x
  if ← same a q(ℕ) then return .expand (.scale ``K.pnsmul r (nat r) x)
  if ← same a q(ℤ) then return .expand (.scale ``K.pzsmul r (int r) x)
  return .atom

def coordShape (fn cert : Name) (z : Expr) : M Shape := do
  unless (← cfg).projections do return .atom
  return .unary ⟨← space complex, mkApp (mkConst fn), mkConst cert, none⟩ z

def shape (s : Space) (x : Expr) : M Shape := do
  let hom (a b : Expr) (r : Redex) : M Shape := do
    if ← same a s.type <&&> same b s.type then return .expand r
    return .atom
  match_expr (meta := false) x with
  | HAdd.hAdd a b _ _ x y => hom a b (.add x y)
  | HSub.hSub a b _ _ x y => hom a b (.sub x y)
  | Add.add _ _ x y => return .expand (.add x y)
  | Sub.sub _ _ x y => return .expand (.sub x y)
  | Neg.neg _ _ x => return .expand (.neg x)
  | Zero.zero _ _ => return .expand .zero
  | OfNat.ofNat _ n _ =>
    return if n.consumeMData.rawNatLit? == some 0 then .expand .zero else .atom
  | Prod.fst _ _ x => prodShape true x
  | Prod.snd _ _ x => prodShape false x
  | Prod.mk _ _ _ _ => return .atom
  | DFunLike.coe t domain _ _ f x => mapShape s t domain f x
  | HSMul.hSMul a b _ _ r x => if ← same b s.type then smulShape s a r x else return .atom
  | SMul.smul a _ _ r x => smulShape s a r x
  | HMul.hMul a b _ _ x y =>
    if ← pure s.complex <&&> same a complex <&&> same b complex then complexShape s x y
    else return .atom
  | Complex.re z => coordShape ``Complex.re ``K.pre z
  | Complex.im z => coordShape ``Complex.im ``K.pim z
  | _ => piShape s x

def view (s : Space) (x : Expr) : M View := do
  let x ← head x
  if let some v := (← get).views[(s.type, x)]? then return v
  let v := ⟨x, ← shape s x⟩
  modify fun c => {c with views := c.views.insert (s.type, x) v}
  return v

/-!
# Projection and normalization

Recursive preprocessing of scalar expressions and vector projections.
We collect also a supply of norms and probes relevant to this problem.
-/

/-! ## Generating probes through operator trees -/

/-- Under probe p at v, visit multilinear slots to generate probes.

For instance, given `p(x + f(y) + g(z))`, register probes for testing against
`p(f(_))`, `p(_(y))`, `p(g(_))`, `p(_(z))`. Through nested operators as well.
Stop descending at an argument of type real; it's just a scalar factor.
-/
partial def descend (p : Probe) (v : Expr) : M Unit := withIncRecDepth do
  if p.space.real && !p.slots.isEmpty then return
  step
  if (← get).descent.contains (p.fn, v) then return
  modify fun c => {c with descent := c.descent.insert (p.fn, v)}
  let extend := fun s x => do
    let q := p.extend s
    probe q
    descend q x
  match (← view p.space v).shape with
  | .binary l r x y _ => extend l x; extend r y
  | .unary s x => extend s x
  | .expand (.add x y) | .expand (.sub x y) => descend p x; descend p y
  | .expand (.neg x) | .expand (.scale _ _ _ x) => descend p x
  | _ => pure ()

/-! ## Vector projection -/

inductive Found
  /-- No expansion needed; returns a tidied version of input vector. -/
  | leaf (x : Expr)
  /-- Found a probe and its input redex to reduce, with output defeq to
  the original probe applied to the input. -/
  | redex (p : Probe) (r : Redex)
  | scalar (x : Expr)

/-- Scan the operator tree top-down for an expansion redex.
Only when at the root, under the identity, we can return `.scalar`
requesting recursive scalar processing of a head that is not an operator
(e.g. after a projection reduction). -/
partial def scan (p : Probe) (x : Expr) : M Found := withIncRecDepth do
  step
  if p.space.real && !p.slots.isEmpty then
    let x ← head x
    if x == one then return .leaf x
    return .redex p (.scalar x)
  let v ← view p.space x
  match v.shape with
  | .atom =>
    if p.space.real then return .scalar v.expr
    return .leaf v.expr
  | .expand r =>
    if p.space.real then return .scalar v.expr
    return .redex p r
  | .unary s x =>
    let z ← scan (p.extend s) x
    if let .leaf x := z then return .leaf (s.plug x) else return z
  | .binary l r x y f =>
    let a ← scan (p.extend l) x
    let .leaf x := a | return a
    let b ← scan (p.extend r) y
    let .leaf y := b | return b
    return .leaf (f x y)

/-- Recursive functions. -/
structure RecFns where
  /-- Rewrite inside a scalar expression. -/
  scalar : Expr → Pol → M R
  /-- Expand under a root probe. Rewrite lhs: root applied to the vector `x`.
  We can expand under *any* probe by plugging the vector into its path
  (see `Probe.plug`) and using its root. -/
  project : Root → Expr → M Poly
  /-- Rewrite a norm (lhs: norm of x). -/
  norm : Space → Expr → Need → M R

def merge (r : RecFns) (p : Probe) (what : Redex) : M Poly := do
  -- Put a scalar operation outside the whole probe expression and
  -- recurse on its arguments (subproblems again from the root).
  let recurse := fun x => r.project p.root (p.plug x)
  let binary := fun (op : Expr → Expr → Expr) n x y => do
    let ⟨a, xs⟩ ← recurse x
    let ⟨b, ys⟩ ← recurse y
    let h := mkApp6 (p.cert n) x y a.out b.out a.eq b.eq
    if xs.size + ys.size > 1024 then throwError "vprice too many terms"
    return (⟨rwR (op a.out b.out) h, xs ++ ys⟩ : Poly)
  match what with
  | .zero => return ⟨rwR zero (p.cert ``K.pzero), #[]⟩
  | .add x y => binary add ``K.padd x y
  | .sub x y => binary sub ``K.psub x y
  | .neg x =>
    let ⟨a, xs⟩ ← recurse x
    let h := mkApp3 (p.cert ``K.pneg) x a.out a.eq
    return ⟨rwR (neg a.out) h, xs⟩
  | .scale n v c x =>
    let s ← r.scalar c .both
    let ⟨a, xs⟩ ← recurse x
    let h := mkApp6 (p.cert n) v x s.out a.out s.eq a.eq
    return ⟨rwR (mul s.out a.out) h, xs⟩
  | .scalar x =>
    let s ← r.scalar x .both
    let ⟨a, xs⟩ ← recurse one
    let h := mkApp5 (p.h (mkConst ``K.preal)) x s.out a.out s.eq a.eq
    return ⟨rwR (mul s.out a.out) h, xs⟩

def projectAux (recFns : RecFns) (r : Root) (x : Expr) : M Poly := do
  match ← scan r.probe x with
  | .redex p rule => merge recFns p rule
  | .leaf y =>
    let z := r.finish y
    return ⟨rflR z, #[z]⟩
  | .scalar y =>
    return ⟨← recFns.scalar y .both, #[zero]⟩

/-! ## Norm simplification -/

/- Norm simplifications need to make the same choices independently of
the role (so it doesn't matter, for example, which occurrence registers
a node first). The role only tunes the generation of nodes and witnesses.
In general, even after simplifying, we still want a node for the parent
norm. Some cases don't need that, e.g. factoring off a real scalar:
we rely on linearity and probes for the subterm. -/

def register (s : Space) (x : Expr) (need : Need) (r : R) : M R := do
  if need != .sparse then
    node s x r
    if need == .dual then probe (Root.probe ⟨s, some x⟩)
  return r

def atomic (s : Space) (x : Expr) (need : Need) : M R := do
  let n := s.length x
  unless (← get).nonneg.contains n do
    modify fun c => {c with nonneg := c.nonneg.insert n}
    fact #[zero] (mkApp (s.group ``K.length_nn) x)
  register s x need (rflR n)

def prodNorm (r : RecFns) (s : Space) (p : Product) (x : Expr) (need : Need) : M R := do
  let a ← r.norm p.fst (p.proj true x) need
  let b ← r.norm p.snd (p.proj false x) need
  let h := mkAppN (mkConst ``K.prod [p.fst.u, p.snd.u])
    #[p.fst.type, p.fst.ag, p.snd.type, p.snd.ag, x, a.out, b.out, a.eq, b.eq]
  let out := rwR (maximum a.out b.out) h
  if need != .sparse then node s x out
  return out

def scalarNorm (r : RecFns) (s : Space) (x coeff v : Expr) (real : Bool)
    (need : Need) : M R := do
  if real then
    let a ← r.scalar coeff .both
    let b ← r.norm s v need
    let h := mkApp6 (s.inst ``K.scale) coeff v a.out b.out a.eq b.eq
    return rwR (mul (abs a.out) b.out) h
  let some i ← complexInst? s | atomic s x need
  let a ← r.norm (← space complex) coeff need
  let b ← r.norm s v need
  let h := mkApp7 (s.group ``K.cscale) i coeff v a.out b.out a.eq b.eq
  register s x need (rwR (mul a.out b.out) h)

def factor (r : RecFns) (s : Space) (x : Expr) (need : Need) : M R := do
  let scalar := fun a c v => do
    if ← same a real then scalarNorm r s x c v true need
    else if ← same a complex then scalarNorm r s x c v false need
    else atomic s x need
  let done := fun y h => register s x need (rwR y h)
  match_expr (meta := false) x with
  | HSMul.hSMul a b _ _ c v =>
    if ← same b s.type then scalar a c v else atomic s x need
  | SMul.smul a _ _ c v => scalar a c v
  | HMul.hMul a b _ _ c v =>
    if ← pure s.complex <&&> same a complex <&&> same b complex then scalar a c v
    else atomic s x need
  | Complex.ofReal y =>
    let a ← r.scalar y .both
    done (abs a.out) (mkApp3 (mkConst ``K.cast) y a.out a.eq)
  | Complex.I => done one (mkConst ``Complex.norm_I)
  | OfNat.ofNat _ n _ =>
    unless s.complex do return ← atomic s x need
    match n.consumeMData.rawNatLit? with
    | some 1 => done one (mkConst ``K.cone)
    | some (k + 2) => done (nat (mkNatLit (k + 2))) (mkApp (mkConst ``Complex.norm_natCast) n)
    | _ => atomic s x need
  | Nat.cast _ _ n =>
    if s.complex then done (nat n) (mkApp (mkConst ``Complex.norm_natCast) n)
    else atomic s x need
  | Complex.exp z =>
    let a ← r.scalar (mkApp (mkConst ``Complex.re) z) .both
    done (mkApp (mkConst ``Real.exp) a.out) (mkApp3 (mkConst ``K.exp) z a.out a.eq)
  | _ => atomic s x need

def normAux (r : RecFns) (s : Space) (x : Expr) (need : Need) : M R := do
  if s.real then
    let a ← r.scalar x .both
    return rwR (abs a.out) (mkApp3 (mkConst ``K.real) x a.out a.eq)
  match (← view s x).shape with
  | .expand .zero => return rwR zero (s.group ``K.zero)
  | .expand (.neg y) =>
    let a ← r.norm s y need
    return rwR a.out (mkApp3 (s.group ``K.neg) y a.out a.eq)
  | _ =>
    if (← cfg).splitProd then
      if let some p ← product? s then return ← prodNorm r s p x need
    if (← cfg).factor then factor r s x need else atomic s x need

/-! ## Scalar expressions -/

/-- Need witnesses at positive occurrences in an assumed comparison 0 ≤ e. -/
def need (p : Pol) : M Need := do
  return if p == .neg && !(← cfg).witnesses then .node else .dual

def scalarAux (r : RecFns) (e : Expr) (p : Pol) : M R := do
  let one := fun (x : Expr) (q : Pol) => do
    return unary e.appFn! x (← r.scalar x q)
  let two := fun x y q t => do
    return binary e.appFn!.appFn! x y (← r.scalar x q) (← r.scalar y t)
  let het := fun a b x y q t => do
    if ← same a real <&&> same b real then two x y q t
    else return rflR e
  match_expr (meta := false) e with
  | HAdd.hAdd a b _ _ x y => het a b x y p p
  | HSub.hSub a b _ _ x y => het a b x y p p.flip
  | HMul.hMul a b _ _ x y => het a b x y p p
  | HDiv.hDiv a b _ _ x y => het a b x y p .both
  | Neg.neg _ _ x => one x p.flip
  | Add.add _ _ x y => two x y p p
  | Sub.sub _ _ x y => two x y p p.flip
  | Mul.mul _ _ x y => two x y p p
  | Div.div _ _ x y => two x y p .both
  | Inv.inv _ _ x => one x .both
  | Max.max _ _ x y => two x y p p
  | Min.min _ _ x y => two x y p p
  | Real.sqrt x => one x p
  | Real.exp x => one x p
  | Real.log x => one x .both
  | _root_.abs _ _ _ x => one x .both
  | HPow.hPow a b _ _ x y =>
    unless ← same a real do return rflR e
    if ← same b real then two x y .both .both
    else
      let f := mkLambda `t .default real (mkApp2 e.appFn!.appFn! (.bvar 0) y)
      return unary f x (← r.scalar x .both)
  | Real.rpow x y => two x y .both .both
  | HSMul.hSMul a b _ _ x y =>
    if !(← same b real) then return rflR e
    if ← same a real then two x y p p else one y p
  | Norm.norm a _ x =>
    let some s ← space? a | return rflR e
    r.norm s x (← need p)
  | Dist.dist a _ x y =>
    let some s ← space? a | return rflR e
    let q ← r.norm s (s.vsub x y) (← need p)
    return rwR q.out (mkApp4 (s.group ``K.dist) x y q.out q.eq)
  | OfNat.ofNat _ _ _ => return rflR e
  | Nat.cast _ _ _ => return rflR e
  | Int.cast _ _ _ => return rflR e
  | _ =>
    unless e.isApp do return rflR e
    let s ← space real
    match (← view s e).shape with
    | .unary .. | .binary .. =>
      let root : Root := { space := s }
      if (← cfg).depth != 0 then descend root.probe e
      let poly ← r.project root e
      target poly.leaves
      return poly.result
    | _ => return rflR e

mutual
partial def scalar (e : Expr) (p : Pol) : M R := withIncRecDepth do
  let e ← head e
  if let some a := (← get).results[(e, p)]? then return a
  step
  let a ← scalarAux ⟨scalar, project, norm⟩ e p
  modify fun c => {c with results := c.results.insert (e, p) a}
  return a

partial def project (r : Root) (x : Expr) : M Poly := withIncRecDepth do
  let k := (r.space.type, r.target?, x)
  if let some p := (← get).expansions[k]? then return p
  step
  let p ← projectAux ⟨scalar, project, norm⟩ r x
  modify fun c => {c with expansions := c.expansions.insert k p}
  return p

partial def norm (s : Space) (x : Expr) (need : Need) : M R := withIncRecDepth do
  let x ← head x
  let k := (s.type, x, need)
  if let some a := (← get).norms[k]? then return a
  step
  let a ← normAux ⟨scalar, project, norm⟩ s x need
  modify fun c => {c with norms := c.norms.insert k a}
  return a
end

/-! ## Norm-probe constraints -/

def mult : Expr := q(HMul.hMul : ℝ → ℝ → ℝ)

def weight (p : Probe) : M R := do
  if let some r := (← get).weights[p.weight]? then return r
  let need := if (← cfg).weights then Need.dual else .sparse
  let mut w := one
  let mut r := rflR one
  for slot in p.slots.reverse do
    if let some (s, x) := slot.factor then
      let n := s.length x
      r := binary mult w n r (← norm s x need)
      w := mul w n
  modify fun c => {c with weights := c.weights.insert w r}
  return r

def constrain (p : Probe) (m : Node) : M Unit := do
  let ⟨a, xs⟩ ← project p.root (p.plug m.x)
  let args := #[m.x, m.norm.out, a.out, m.norm.eq, a.eq]
  if p.slots.isEmpty && p.root.target? == some m.x then
    target xs
    fact #[zero] (mkAppN (p.space.inst ``K.attains) args)
  else if p.degree == 0 then
    let b := mkApp (p.cert ``K.bounds_one) (rflR one).eq
    fact xs (mkAppN b args)
  else
    let w ← weight p
    fact xs (mkAppN (mkApp2 (p.cert ``K.bounds) w.out w.eq) args)

-- Next shell of probe-node pairs: p,m discovered by now, at least
-- one of them since the counts `start`.

def pairs (start : Nat × Nat) (f : Probe → Node → M Unit) : M (Nat × Nat) := do
  let ps := (← get).probes
  let ms := (← get).nodes
  for hi : i in [:ps.size] do
    let p := ps[i]
    for hj : j in [(if i < start.1 then start.2 else 0):ms.size] do
      step
      let m := ms[j]
      if p.space.type == m.space.type then f p m
  return (ps.size, ms.size)

/-- Keep facts connected to the targets via overlapping projection atoms. -/
def prune (c : Cache) : Array Expr := Id.run do
  let facts := c.facts
  if !c.cfg.prune || c.cfg.defeq then return facts.map Prod.snd
  let mut adj : Std.HashMap Expr (List Nat) := {}
  for (xs, _) in facts, i in [:facts.size] do
    for x in xs do adj := adj.insert x (i :: adj.getD x [])
  let mut seen := c.targets
  let mut todo := seen.toList
  let mut keep := Array.replicate facts.size false
  repeat
    let x :: rest := todo | break
    todo := rest
    for i in adj.getD x [] do
      if !keep[i]! then
        keep := keep.set! i true
        for y in facts[i]!.1 do
          if !seen.contains y then
            seen := seen.insert y
            todo := y :: todo
  let mut out := #[]
  for (_, h) in facts, k in keep do
    if k then out := out.push h
  return out

/-- Bounded closure generating probes and constraints. `depth` controls whether
to extend an already weighted probe further through operators. -/
def constraints : M (Array Expr) := do
  let c ← cfg
  let mut ds := (0, 0)
  let mut cs := (0, 0)
  for _ in [:c.rounds] do
    let d ← pairs ds fun p m =>
      if p.degree < c.depth then descend p m.x else pure ()
    let b ← pairs cs constrain
    if d == ds && b == cs then break
    ds := d
    cs := b
  return prune (← get)

/-! # VPrice tactic -/

def rle : Expr := q(LE.le : ℝ → ℝ → Prop)
def rlt : Expr := q(LT.lt : ℝ → ℝ → Prop)
def req : Expr := mkApp (mkConst ``Eq [1]) real

def comparison (e cmp t x y : Expr) (p : Pol) : M R := do
  unless ← same t real do return rflR e
  return binary cmp x y (← scalar x p.flip) (← scalar y p) real (.sort 0)

def equality (e t x y : Expr) (p : Pol) : M R := do
  if ← same t real then comparison e req t x y .both
  else
    let some s ← space? t | return rflR e
    let a ← norm s (s.vsub x y) (← need p.flip)
    return rwR (mkApp2 rle a.out zero) (mkApp4 (s.group ``K.eq) x y a.out a.eq)

-- As in Price: use RHS of definitional iff as syntax.

def membership (t s x : Expr) : M (Option Expr) := do
  let us := if let .const _ u := s.getAppFn then u else []
  let set (a : Expr) (n : Name) : M _ := do
    return if ← same a t then some (mkAppN (mkConst n us) (s.getAppArgs.push x)) else none
  let ball (a i c r : Expr) (n : Name) : M _ := do
    return if ← same a t then some (mkApp5 (mkConst n us) a i c x r) else none
  match_expr (meta := false) s with
  | Metric.ball a i c r => ball a i c r ``Metric.mem_ball
  | Metric.closedBall a i c r => ball a i c r ``Metric.mem_closedBall
  | Set.Icc a _ _ _ => set a ``Set.mem_Icc
  | Set.Ioo a _ _ _ => set a ``Set.mem_Ioo
  | Set.Ico a _ _ _ => set a ``Set.mem_Ico
  | Set.Ioc a _ _ _ => set a ``Set.mem_Ioc
  | Set.Ici a _ _ => set a ``Set.mem_Ici
  | Set.Iic a _ _ => set a ``Set.mem_Iic
  | Set.Ioi a _ _ => set a ``Set.mem_Ioi
  | Set.Iio a _ _ => set a ``Set.mem_Iio
  | _ => return none

def propAux (recFn : Expr → Pol → M R) (e : Expr) (p : Pol) : M R := do
  let P := mkSort 0
  let neg := fun x a => unary (mkConst ``Not) x a P
  let bin := fun (f x y : Expr) q r => do
    return binary f x y (← recFn x q) (← recFn y r) P P
  match_expr (meta := false) e with
  | And x y => bin (mkConst ``And) x y p p
  | Or x y => bin (mkConst ``Or) x y p p
  | Not x => return neg x (← recFn x p.flip)
  | Eq t x y => equality e t x y p
  | Ne t x y =>
    let eq := mkApp3 (mkConst ``Eq e.getAppFn.constLevels!) t x y
    return neg eq (← recFn eq p.flip)
  | LE.le t _ x y => comparison e rle t x y p
  | LT.lt t _ x y => comparison e rlt t x y p
  | GE.ge t _ x y => comparison e rle t y x p
  | GT.gt t _ x y => comparison e rlt t y x p
  | Membership.mem t _ _ s x =>
    let some h ← membership t (← head s) x | return rflR e
    recFn (← inferType h).appArg! p
  | Iff x y =>
    unless (← cfg).props do return rflR e
    bin (mkConst ``Iff) x y .both .both
  | _ =>
    if (← cfg).props then
      if let .forallE _ x y _ := e then
        if ← pure (!y.hasLooseBVars) <&&> isProp x then
          return ← bin q(fun a b : Prop => a → b) x y p.flip p
    return rflR e

partial def prop (e : Expr) (p : Pol) : M R := withIncRecDepth do
  let e ← head e
  if let some r := (← get).props[(e, p)]? then return r
  step
  let r ← propAux prop e p
  modify fun c => {c with props := c.props.insert (e, p) r}
  return r

def forward (t h : Expr) (r : R) :=
  if let some e := r.eq? then mkApp4 (mkConst ``Eq.mp [0]) t r.out e h
  else if t == r.out then h
  else mkApp2 (mkConst ``id [0]) r.out h

def preprocess (goal : Expr) (extra : Array Expr) : M (R × Array Expr) := do
  let q ← prop goal .neg
  let mut pairs := #[]
  for h in extra do
    let h ← instantiateMVars h
    pairs := pairs.push (← inferType h, h)
  unless (← cfg).only do
    let mut more := #[]
    for d in (← getLCtx) do
      unless d.isImplementationDetail do more := more.push (d.type, d.toExpr)
    pairs := pairs ++ more.reverse
  let mut hs := #[]
  for (t, h) in pairs do
    let t ← instantiateMVars t
    if ← isProp t then hs := hs.push (forward t h (← prop t .pos))
  return (q, hs ++ (← constraints))

end

public meta section

open Lean Meta

/-- Prove a proposition by vector preprocessing then price.
Assumes canonical notation and instances throughout.
Runs price at new mctx depth; intended for inputs free of metavariables. -/
def prove (goal : Expr) (extra : Array Expr := #[]) (cfg : Config := {}) : MetaM Expr := do
  let goal ← instantiateMVars goal
  unless ← isProp goal do throwError "vprice expects a proposition"
  let h ← withNewMCtxDepth do
    let (q, hs) ← (preprocess goal extra).run' { cfg }
    let h ← Price.prove q.out hs { cfg.toConfig with only := true, check := false }
    let h := if let some e := q.eq? then mkApp4 (mkConst ``Eq.mpr [0]) goal q.out e h else h
    let h := ShareCommon.shareCommon (← instantiateMVars h)
    if ← hasAssignableMVar h then throwError "vprice: residual metavariables in proof"
    return h
  if cfg.check then
    check h
    unless ← isDefEq (← inferType h) goal do throwError "vprice: goal mismatch"
  return h

open Elab Tactic

declare_config_elab elabConfig Config

syntax tk := (&"vprice" <|> &"vprice!")

/-- `price` extended with reasoning about vectors in real normed spaces:
norm, distance, balls, linear combinations, coordinates, continuous linear maps.
Assumes canonical notation and instances throughout when constructing proof terms.
Usage and limitations.
-/
scoped syntax tk optConfig (ppSpace &"only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| $v:tk $opts:optConfig $[only%$o]? $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let mut c ← elabConfig opts
    if v matches `(tk| vprice!) then c := {c with defeq := true, zeta := true}
    if o.isSome then c := {c with only := true}
    let mut xs := #[]
    if let some hs := hs then
      for h in hs.getElems do xs := xs.push (← elabTerm h none)
    if g != (← getMainGoal) then throwError "vprice: main goal changed"
    g.checkNotAssigned `vprice
    let pf ← prove (← g.getType) xs c
    g.checkNotAssigned `vprice
    if pf.hasExprMVar then
      unless ← g.checkedAssign pf do throwError "vprice: assignment failed"
    else g.assign pf
    replaceMainGoal []

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
