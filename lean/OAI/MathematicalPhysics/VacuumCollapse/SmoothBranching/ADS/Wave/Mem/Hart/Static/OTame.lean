module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.Form
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Rules
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Linear

/-!
# Growth estimates in the Hartree argument

Tactic `otame [hints]` for order estimates, internal to `Static`.

* A small additional front end to the LP engine of `ugrow`,
  for K comparisons (`≲ₖ ≐ₖ ≺ₖ ≺ₖ₀` including with budgets).
  Inspired also by `kgrow`; here aim more narrow for speed
  (only pure order estimates) and to automate the triangle
  inequalities, Cauchy-Schwarz and projections in the orbital expressions.
* Explicit hints. Can solve the above comparisons, `False`, also `x ≠ 0` on K.
  Hints may additionally include K equalities or `≤`, `<` (used
  only with left side known nonnegative), and softness facts.
* Recognizes (in addition to zero, one, small numerals) in K:
  arithmetic including division, absolute values, small positive
  powers (literal natural, ≤16), square root of known nonnegative,
  sine/cosine (just bounded). No ring normalization; just tropical
  rules; different budgets known to exceed the base one.
* KC absolute values get bounds, as do real/imag parts. Includes
  scalar phases, conjugation and the orbital L² inner product.
* Orbital norms `knorm2` and `sob`: bounds for sums, scalar
  multiples and `kProj`, including cutoff. For soft states L²
  norm treated by `sob 0`. Sobolev order changes not automatic;
  can give explicit hints. Uses `SoftZ`/`Gal`/`Ceil` hypotheses
  (hints or local) as well as some structural rules for softness.

Use in contexts with `Backing` (synthesized even if it turns out not
to be needed by the proof term), single `Zoom`, standard syntax and
instances: operations at expected arities and types, homogeneous
arithmetic (e.g. binary `+` on K on two arguments in K,
similarly orbitals) except scalar multiplications by K or KC.
Generates raw terms assuming such conventions; of course kernel
checked, but the tactic may not behave well or report errors
sensibly outside those assumptions. Syntactic recognition,
no general unfolding (some defeq identifications for atoms).
Can always fail. Avoid large inputs (costs of defeq, case splits).

Method: visit atoms in K and add rules triggered by their nonzeroness;
bound on growth becomes a `Le` constraint on `L`, a logarithm of
`reprK`. Then use `Ultra.Grow.solve` as back end as in `ugrow`.
See its documentation for more on this approach.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.OTame

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

open Ultra Ultra.Grow

variable [Zoom]

def L (x : K) : Grow.Seq := Grow.v (@reprK _ x)

def NZ (x : K) : Prop := x ≠ 0
def Pos (x : K) : Prop := 0 ≤ x

-- Forward rules, also triggered by nonzeroness.

local notation "incl " b:arg x:arg y:arg => Le (Grow.tol b) (L x) (L y)
local notation "weak " b:arg x:arg y:arg => (NZ x → NZ y ∧ incl b x y)
local notation "lt " b:arg x:arg y:arg => (NZ y ∧ (NZ x → ¬incl b y x))
local notation "same " b:arg x:arg y:arg => weak b x y ∧ weak b y x

theorem weakRule (b : Budget) (x y : K) (h : x ≲ₖ[b] y) : weak b x y :=
  fun p => ⟨h.nz p, (ofBudget b _ _ h (reprK_ne_zero.mpr p)).2⟩

theorem strictRule (b : Budget) (x y : K) (h : x ≺ₖ[b] y) : lt b x y :=
  ⟨h.nz, fun p => (ofNotBudget b _ _ h).2 (reprK_ne_zero.mpr p)⟩

theorem littleRule (b : Budget) (x y : K) (h : x ≺ₖ₀[b] y) :
    NZ x → NZ y ∧ ¬incl b y x := by
  intro p
  have a := strictRule b x y ((klittle_iff.mp h).resolve_left p)
  exact ⟨a.1, a.2 p⟩

theorem sameRule (b : Budget) (x y : K) (h : x ≐ₖ[b] y) : same b x y :=
  ⟨weakRule _ _ _ h.1, weakRule _ _ _ h.2⟩

theorem notStrictRule (b : Budget) (x y : K) (h : ¬x ≺ₖ[b] y) : weak b y x :=
  weakRule _ _ _ (not_kstrict.mp h)

theorem notLittleRule (b : Budget) (x y : K) (h : ¬x ≺ₖ₀[b] y) : NZ x ∧ weak b y x :=
  ⟨fun hx => h (klittle_iff.mpr (.inl hx)), notStrictRule _ _ _ (fun h' => h h'.little)⟩

theorem notSameRule (b : Budget) (x y : K) (h : ¬x ≐ₖ[b] y) : (lt b x y) ∨ lt b y x := by
  by_cases a : x ≲ₖ[b] y
  · exact .inl (strictRule _ _ _ (fun g => h ⟨a, g⟩))
  · exact .inr (strictRule _ _ _ a)

local notation "same0 " x:arg y:arg => same Budget.base x y
local notation "weak0 " x:arg y:arg => weak Budget.base x y

theorem eqRule (x y : K) (h : x = y) :
    (Pos x → Pos y) ∧ (Pos y → Pos x) ∧ same0 x y := by
  subst y
  exact ⟨id, id, sameRule _ _ _ ⟨.rfl, .rfl⟩⟩

theorem leRule (x y : K) (h : x ≤ y) :
    Pos x → Pos y ∧ weak0 x y :=
  fun p => ⟨le_trans p h, weakRule _ _ _ (.of_le p h)⟩

theorem ltRule (x y : K) (h : x < y) :
    Pos x → NZ y ∧ Pos y ∧ weak0 x y :=
  fun p => ⟨(lt_of_le_of_lt p h).ne', leRule x y h.le p⟩

theorem nzRule (x : K) (h : x ≠ 0) : NZ x := h
theorem notNzRule (x : K) (h : ¬x ≠ 0) : NZ x → False := h

theorem zeroRule : Pos 0 ∧ (NZ 0 → False) :=
  ⟨le_rfl, fun h => h rfl⟩

-- Addition: case split only when sum active in LP.

local notation "either " z:arg x:arg y:arg => (NZ z →
  (NZ x ∧ incl Budget.base z x) ∨ (NZ y ∧ incl Budget.base z y))

theorem addRule (x y : K) :
    (Pos x → Pos y → Pos (x+y) ∧ weak0 x (x+y) ∧ weak0 y (x+y)) ∧ either (x+y) x y := by
  constructor
  · intro p q
    exact ⟨add_nonneg p q, weakRule _ _ _ (.of_le p (le_add_of_nonneg_right q)),
      weakRule _ _ _ (.of_le q (le_add_of_nonneg_left p))⟩
  · intro a
    rcases kbound_total Budget.base x y with e | e
    · exact .inr (weakRule _ _ _ (e.add .rfl) a)
    · exact .inl (weakRule _ _ _ ((KBound.refl _).add e) a)

private theorem addRev (x y : K) : either x (x+y) y := by
  intro p
  rcases kbound_total Budget.base (x+y) y with e | e
  · exact .inr (weakRule _ _ _ (by simpa using e.sub .rfl) p)
  · exact .inl (weakRule _ _ _ (by simpa using (KBound.refl _).sub e) p)

theorem addReverse (x y : K) :
    (either x (x+y) y) ∧ either y (x+y) x := by
  refine ⟨addRev _ _, ?_⟩
  rw [add_comm]; exact addRev _ _

theorem negRule (x : K) : same0 (-x) x :=
  sameRule _ _ _ (ksame_neg x)

theorem subExpand (x y : K) : x - y = x + -y := sub_eq_add_neg ..

theorem absRule (x : K) : Pos |x| ∧ same0 |x| x :=
  ⟨abs_nonneg _, sameRule _ _ _ (ksame_abs x)⟩

local notation "equ " a:arg b:arg => Le (Grow.tol Budget.base) a b ∧ Le (Grow.tol Budget.base) b a

omit [Zoom] in
theorem logEq {x y : Grow.Seq} (h : Ev (x inferInstance = y inferInstance)) :
    equ x y :=
  ⟨Tolerance.of_le _ (h.mono fun e => e.le), Tolerance.of_le _ (h.mono fun e => e.ge)⟩

theorem mulRule (x y : K) :
    (NZ (x*y) → NZ x ∧ NZ y ∧ equ (L (x*y)) (plus (L x) (L y))) ∧
    (NZ x → NZ y → NZ (x*y)) ∧ (Pos x → Pos y → Pos (x*y)) := by
  refine ⟨?_, mul_ne_zero, mul_nonneg⟩
  intro a
  obtain ⟨u, v⟩ := mul_ne_zero_iff.mp a
  refine ⟨u, v, logEq ?_⟩
  filter_upwards [reprK_mul x y, reprK_ne_zero.mpr u, reprK_ne_zero.mpr v] with i h hu hv
  simp only [L, Grow.v, plus, h, Real.log_mul hu hv]
  rfl

theorem invRule (x : K) :
    (NZ x → NZ x⁻¹) ∧ (NZ x⁻¹ → NZ x) ∧ (Pos x → Pos x⁻¹) ∧
    equ (plus (L x) (L x⁻¹)) nil := by
  refine ⟨inv_ne_zero, (by simp [NZ]), inv_nonneg.mpr, logEq ?_⟩
  filter_upwards [reprK_inv x] with i h
  simp [L, Grow.v, plus, h, nil]

theorem divExpand (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv ..

theorem oneRule : Pos 1 ∧ NZ 1 ∧ equ (L 1) nil := by
  refine ⟨zero_le_one, one_ne_zero, logEq ?_⟩
  filter_upwards [reprK_one] with i h
  simp [L, Grow.v, h, nil]

theorem powRule (x : K) (n m : ℕ) (h : n = m+1) :
    (NZ x → NZ (x^n)) ∧ (NZ (x^n) → NZ x) ∧ (Pos x → Pos (x^n)) ∧
    equ (L (x^n)) (Grow.mul n (L x)) := by
  refine ⟨pow_ne_zero n, ?_, (fun h => pow_nonneg h _), logEq ?_⟩
  · subst n; simp [NZ]
  filter_upwards [reprK_pow x n] with i e
  simp [L, Grow.v, e, Real.log_pow, Grow.mul]

theorem squareRule (x : K) : Pos (x ^ 2) := sq_nonneg _

theorem sqrtRule (x : K) :
    Pos x.sqrt ∧ (Pos x → same0 (x.sqrt^2) x) :=
  ⟨x.sqrt_nonneg, fun p => (eqRule _ _ (K.sq_sqrt p)).2.2⟩

theorem natRule (m : ℕ) : Pos (m.succ.succ : K) ∧ same0 (m.succ.succ : K) 1 := by
  refine ⟨Nat.cast_nonneg _, sameRule _ _ _ ?_⟩
  simpa only [map_natCast] using KSame.real (b := Budget.base) (r := m.succ.succ) (by positivity)

theorem absAdd (z w : KC) : (z+w).abs ≲ₖ z.abs + w.abs :=
  .of_le (KC.abs_nonneg _) (z.abs_add_le w)

theorem absSub (z w : KC) : (z-w).abs ≲ₖ z.abs + w.abs := by
  simpa [sub_eq_add_neg] using absAdd z (-w)

theorem reBound (z : KC) : z.re ≲ₖ z.abs :=
  .of_abs_le ((KC.abs_re_le_abs _).trans (le_abs_self _))

theorem imBound (z : KC) : z.im ≲ₖ z.abs :=
  .of_abs_le ((KC.abs_im_le_abs _).trans (le_abs_self _))

theorem absSMul (x : K) (z : KC) : (x • z).abs = |x| * z.abs := by
  simp [KC.smul_def]

theorem cosBound (x : K) : x.cos ≲ₖ 1 := .of_abs_le (by rw [abs_one]; exact K.abs_cos_le_one _)
theorem sinBound (x : K) : x.sin ≲ₖ 1 := .of_abs_le (by rw [abs_one]; exact K.abs_sin_le_one _)

theorem absRuleC (z : KC) : Pos z.abs := KC.abs_nonneg _

theorem sobPos (j : ℕ) (v : Orbital) : Pos (sob j v) := sob_nonneg ..
theorem normPos (v : Orbital) : Pos (knorm2 v) := knorm2_nonneg _

open scoped Backing
variable [Backing]

theorem sob0mp (v : Orbital) (hv : SoftZ v) : knorm2 v = sob 0 v := (sob_zero hv).symm
theorem sobZero (j : ℕ) : sob j 0 = 0 := (sob_eq_zero SoftZ.zero j).mpr rfl
theorem softProj (r : K) (v : Orbital) (hv : SoftZ v) : SoftZ (kProj r v) :=
  softZ_kProj r hv

theorem sobProj (r : K) (v : Orbital) (hv : SoftZ v) (j : ℕ) :
    sob j (kProj r v) ≲ₖ sob j v :=
  .of_le (sob_nonneg ..) (sob_kProj_le hv j r)

omit [Backing] in
theorem softZero : SoftZ (0 : Orbital) := SoftZ.zero

end
end

section
open ZoomCalc Pack
open Ultra
open Lean Meta
meta section

structure State where
  zoom : Expr
  backing : Expr
  softFacts : Array (Expr × Expr) := #[]
  softCache : Std.HashMap Expr (Option Expr) := {}
  seen : Std.HashMap Expr Expr := {}
  atoms : Std.HashMap Expr (List Expr) := {}
  todo : Array Expr := #[]
  rules : Array Grow.Rule := #[]

abbrev M := StateRefT State MetaM

def head (e : Expr) : Expr := e.headBeta.consumeMData

-- Use operation syntax only at expected arity: e.g. evaluating
-- a sum of orbitals is *not* addition syntax in KC.

def fn (e : Expr) : Name :=
  let n := e.getAppFn.constName?.getD default
  let a := e.getAppNumArgs
  let ok :=
    if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow,
        ``HSMul.hSMul, ``kProj, ``DFunLike.coe].contains n then a == 6
    else if [``OfNat.ofNat, ``Neg.neg, ``Inv.inv].contains n then a == 3
    else if n == ``abs then a == 4
    else true
  if ok then n else default

def last (e : Expr) : Expr := e.appArg!
def prev (e : Expr) : Expr := e.appFn!.appArg!

-- Record atoms in K identified by a defeq test. Queue each syntax for rule generation.

def atom (x : Expr) : M Expr := do
  let x := head x
  if let some a := (← get).seen[x]? then return a
  if (← get).todo.size > 300 then throwError "otame: too many expressions"
  modify fun s => { s with todo := s.todo.push x }
  let k := (← whnf x).getAppFn.consumeMData
  let k := if let .proj name i _ := k then mkConst (name.appendIndexAfter i) else k
  let as := (← get).atoms.getD k []
  for a in as do
    if ← isDefEq a x then
      modify fun s => { s with seen := s.seen.insert x a }
      return a
  modify fun s => { s with seen := s.seen.insert x x, atoms := s.atoms.insert k (x :: as) }
  return x

def zapp (n : Name) (xs : Array Expr := #[]) : M Expr := do
  return mkAppN (mkApp (mkConst n) (← get).zoom) xs

partial def intern (t : Expr) : M Expr := do
  if t.isForall then
    return t.updateForallE! (← intern t.bindingDomain!) (← intern t.bindingBody!)
  let n := fn t
  if [``L, ``NZ, ``Pos].contains n then
    return ← zapp n #[← atom (last t)]
  if [``And, ``Or, ``Grow.Le, ``Grow.plus].contains n then
    return mkApp2 t.appFn!.appFn! (← intern (prev t)) (← intern (last t))
  if [``Not, ``Grow.mul].contains n then
    return mkApp t.appFn! (← intern (last t))
  return t

def rule (n : Name) (xs : Array Expr := #[]) (prio : Nat := 0) : M Unit := do
  let p ← zapp n xs
  let t ← intern (← inferType p)
  modify fun s => { s with rules := s.rules.push ⟨t, p, prio⟩ }

def literal? (x : Expr) : Option Nat :=
  if let some n := x.rawNatLit? then some n
  else if fn x == ``OfNat.ofNat then (prev x).rawNatLit?
  else none

def feed (p : Expr) : M Unit := do
  let u := head (← instantiateMVars (← inferType p))
  let neg := u.isAppOf ``Not
  let t := if neg then head (last u) else u
  let n := fn t
  if [``KBound, ``KStrict, ``KLittle, ``KSame].contains n then
    let b := t.getArg! 1
    let x := prev t
    let y := last t
    if n == ``KBound && neg then
      return ← rule ``strictRule #[b, y, x, p]
    let n := if n == ``KBound then ``weakRule
      else if n == ``KStrict then (if neg then ``notStrictRule else ``strictRule)
      else if n == ``KLittle then (if neg then ``notLittleRule else ``littleRule)
      else if neg then ``notSameRule else ``sameRule
    return ← rule n #[b, x, y, p]
  if [``Eq, ``Ne, ``LT.lt, ``LE.le].contains n then
    unless ← isDefEq (t.getArg! 0) (← zapp ``K) do throwError "otame: expected comparison in K"
  if n == ``Ne && literal? (last t) == some 0 then
    return ← rule (if neg then ``notNzRule else ``nzRule) #[prev t, p]
  unless neg do
    if n == ``Eq then return ← rule ``eqRule #[prev t, last t, p]
    if n == ``LT.lt then return ← rule ``ltRule #[prev t, last t, p]
    if n == ``LE.le then return ← rule ``leRule #[prev t, last t, p]
  throwError "otame: not a supported K comparison: {u}"

def learn (n : Name) (xs : Array Expr) : M Unit := do feed (← zapp n xs)

def isOrbital (v : Expr) : M Bool := do
  isDefEq (← inferType v) (← zapp ``Orbital)

def recordSoft (p : Expr) : M Bool := do
  let t := head (← instantiateMVars (← inferType p))
  if t.hasMVar then return false
  let n := fn t
  unless [``SoftZ, ``Gal, ``Ceil].contains n do return false
  let v := last t
  unless ← isOrbital v do return false
  let mut p := p
  if n != ``SoftZ then
    let r ← if n == ``Ceil then zapp ``ceiling else pure (prev t)
    p ← zapp ``Gal.soft #[r, v, p]
  modify fun s => { s with softFacts := s.softFacts.push (v, p) }
  return true

def realScalar (t : Expr) : M Bool := do
  if ← isDefEq (t.getArg! 0) (← zapp ``K) then return true
  unless ← isDefEq (t.getArg! 0) (← zapp ``KC) do
    throwError "otame: expected scalar in K or KC"
  return false

def proj? (x : Expr) : M (Option Expr) := do
  if fn x == ``kProj then return prev x
  if fn x == ``cut then return some (← zapp ``ceiling)
  return none

partial def soft? (x : Expr) : M (Option Expr) := do
  let x := head x
  if let some a := (← get).softCache[x]? then return a
  let a ← go x
  modify fun s => { s with softCache := s.softCache.insert x a }
  return a
where
  go (x : Expr) : M (Option Expr) := do
    for (v, p) in (← get).softFacts do
      if ← isDefEq v x then return p
    let n := fn x
    if [``HAdd.hAdd, ``HSub.hSub].contains n then
      let some p ← soft? (prev x) | return none
      let some q ← soft? (last x) | return none
      return some (← zapp (if n == ``HAdd.hAdd then ``soft_add else ``soft_sub)
        #[prev x, last x, p, q])
    if n == ``Neg.neg then
      let some p ← soft? (last x) | return none
      return some (← zapp ``soft_neg #[last x, p])
    if n == ``HSMul.hSMul then
      let some p ← soft? (last x) | return none
      return some (← zapp (if ← realScalar x then ``soft_real else ``soft_c) #[last x, p, prev x])
    if let some r ← proj? x then
      let some p ← soft? (last x) | return none
      return some (← zapp ``softProj #[(← get).backing, r, last x, p])
    if literal? x == some 0 then return some (← zapp ``softZero)
    return none

def absStep (z : Expr) : M Unit := do
  rule ``absRuleC #[z]
  let n := fn z
  if n == ``kip2 then
    if ← isOrbital (prev z) then
      let some p ← soft? (prev z) | return
      let some q ← soft? (last z) | return
      learn ``ip_bound #[prev z, last z, (← get).backing, p, q]
  else if n == ``HAdd.hAdd then learn ``absAdd #[prev z, last z]
  else if n == ``HSub.hSub then learn ``absSub #[prev z, last z]
  else if n == ``HMul.hMul then learn ``KC.abs_mul #[prev z, last z]
  else if n == ``HSMul.hSMul then
    if ← realScalar z then learn ``absSMul #[prev z, last z]
  else if n == ``Neg.neg then learn ``KC.abs_neg #[last z]
  else if n == ``KC.ofK then learn ``KC.abs_ofK #[last z]
  else if n == ``KC.phase then learn ``KC.abs_phase #[last z]
  else if n == ``KC.I then learn ``KC.abs_I #[]
  else if n == ``DFunLike.coe && fn (prev z) == ``starRingEnd then learn ``KC.abs_conj #[last z]
  else if literal? z == some 0 then learn ``KC.abs_zero #[]
  else if literal? z == some 1 then learn ``KC.abs_one #[]

def sobStep (j v : Expr) : M Unit := do
  rule ``sobPos #[j, v]
  let b := (← get).backing
  let n := fn v
  if n == ``HAdd.hAdd || n == ``HSub.hSub then
    let some p ← soft? (prev v) | return
    let some q ← soft? (last v) | return
    learn (if n == ``HAdd.hAdd then ``sob_add else ``sob_sub) #[prev v, last v, b, p, q, j]
  else if n == ``Neg.neg then learn ``sob_neg #[b, j, last v]
  else if n == ``HSMul.hSMul then
    let name := if ← realScalar v then ``sob_smulK else ``sob_smul
    feed (mkAppN (mkConst name) #[mkApp (mkConst ``Backing.sob) b, (← get).zoom, j, prev v, last v])
  else if let some r ← proj? v then
    let some p ← soft? (last v) | return
    learn ``sobProj #[b, r, last v, p, j]
  else if literal? v == some 0 then learn ``sobZero #[b, j]

def step (e : Expr) : M Unit := do
  let n := fn e
  if n == ``HAdd.hAdd then
    rule ``addRule #[prev e, last e]
    rule ``addReverse #[prev e, last e] 2
  else if n == ``HSub.hSub then learn ``subExpand #[prev e, last e]
  else if n == ``HMul.hMul then rule ``mulRule #[prev e, last e]
  else if n == ``HDiv.hDiv then learn ``divExpand #[prev e, last e]
  else if n == ``Neg.neg then rule ``negRule #[last e]
  else if n == ``Inv.inv then rule ``invRule #[last e]
  else if n == ``abs then rule ``absRule #[last e]
  else if n == ``K.sqrt then rule ``sqrtRule #[last e]
  else if n == ``HPow.hPow && (e.getArg! 1).isConstOf ``Nat then
    if let some (k+1) := literal? (last e) then
      if k < 16 then
        let a := mkRawNatLit (k+1)
        rule ``powRule #[prev e, a, mkRawNatLit k, ← mkEqRefl a]
        if k == 1 then rule ``squareRule #[prev e]
  else if n == ``K.cos then learn ``cosBound #[last e]
  else if n == ``K.sin then learn ``sinBound #[last e]
  else if n == ``KC.re then learn ``reBound #[last e]
  else if n == ``KC.im then learn ``imBound #[last e]
  else if n == ``KC.abs then absStep (head (last e))
  else if n == ``sob then sobStep (prev e) (head (last e))
  else if n == ``knorm2 then
    unless ← isOrbital (last e) do return
    rule ``normPos #[last e]
    if let some p ← soft? (last e) then learn ``sob0mp #[(← get).backing, last e, p]
  else
    match literal? e with
    | some 0 => rule ``zeroRule
    | some 1 => rule ``oneRule
    | some (k+2) => if k < 100000 then rule ``natRule #[mkRawNatLit k]
    | _ => pure ()

def compare : Grow.Compare := fun a b =>
  if a == b then some (mkApp (mkConst ``Grow.Tolerance.sub_self) a)
  else if (last a).isConstOf ``Budget.base then some (mkApp (mkConst ``Grow.sub_base) (last b))
  else none

def solve (ps : Array Expr) : M Expr := do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      discard <| recordSoft d.toExpr
  for p in ps do
    unless (← recordSoft p) do feed p
  let mut i := 0
  repeat
    let some x := (← get).todo[i]? | break
    step x
    i := i + 1
  Grow.solve compare (← get).rules

def refute (ps : Array Expr) : MetaM Expr := do
  let zoom ← synthInstance (mkConst ``Zoom)
  let backing ← synthInstance (mkConst ``Backing)
  withImplicit ((solve ps).run' {zoom, backing})

open Lean.Elab Tactic

/-- Growth estimates with Sobolev norms, in `Static`. See file header. -/
scoped syntax (name := tac) "otame" ppSpace "[" term,* "]" : tactic

@[tactic tac]
public def eval : Tactic := fun stx => withMainContext do
  let ps ← stx[2].getSepArgs.mapM fun t => do
    let p ← instantiateMVars (← elabTerm t none)
    let u ← instantiateMVars (← inferType p)
    if p.hasExprMVar || u.hasMVar then throwError "otame: hints must be fully elaborated"
    return p
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  if t.hasMVar then throwError "otame: goal has metavariables"
  let p ← if t.isFalse then refute ps else do
    let k ← withLocalDeclD `n (mkNot t) fun n => do mkLambdaFVars #[n] (← refute (ps.push n))
    pure (mkApp2 (mkConst ``Classical.byContradiction) t k)
  goal.assign p
  replaceMainGoal []

end

end

open Pack ZoomCalc
variable [Zoom] [Backing]

example (v w : Orbital) (hv : Ceil v) (hw : SoftZ w) (a : knorm2 v = 1) (b : knorm2 w ≺ₖ 1) :
    (kip2 v (w + cut (kip2 w (v - w) • v))).re ≺ₖ 1 := by
  otame [a, b]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Hart.Static.OTame
