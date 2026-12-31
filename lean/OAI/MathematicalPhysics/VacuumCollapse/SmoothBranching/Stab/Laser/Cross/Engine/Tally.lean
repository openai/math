module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Estimate
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# A small tactic for the crossing algebra

`tally [h, ...]`, syntax for use in the crossing proof.

* Checks `Tame`/`Mild` (paired symbol) or `Hot` (at given lit spot).
  Computes by arithmetic, derivative and circle-primitive rules, reducing the
  numerical estimates to monomial costs. Pass hints bounding the atoms, and as
  needed numerical hints for `ugrow`. Leading quantifiers OK. Uses the first
  matching hint (simple defeq, all parameters should be recoverable).
* Hot allows tame hints (using only that they are bounded at that rate — for
  gaining the weight for a **flash** term use an explicit hot hint). The tactic
  automatically knows normalizations from the lane — use the displayed
  `d`, `w`, `L`, `X`, `wt` syntax.
* Flat case: include flatness among hints to ignore levels in tame mode, and
  automatically use unit weights in hot mode.
* May also be used for `Flash`, `Tight` (support), `Mute`, and reality under `bar`.
* Used only locally. Keep ordinary syntax (no fancier operations than in the
  surrounding calculations); proof generator assumes standard instances, syntax
  and sums indexed in the small universe. Like `ugrow`, use with fully
  elaborated targets and hints; proof generator intentionally simple, e.g.
  a mismatch in syntax or instances could give kernel errors instead of
  earlier tactic errors.

Implementation: recursive certificates compute the finite monomialized rate.
Each sum/plus gives alternatives, the largest of which suffices; track a
"choice" continuation predicate so as to prove the desired rate from cost
bounds on each branch. No need to symbolically expand algebra expressions
inside a derivative, commute sums, etc. Levels propagate in the other direction
than rates: a requested weight level implies the level needed in each subproblem.

Certificate generation follows the term with one lemma application per
node; then traverses monomial costs (grows faster — use on small problems).
Weights are unfolded and length hypotheses inferred to feed the growth
checker. Unification for hints is shallow/reducible; unfolds abbreviations to
reach the arithmetic operations. The other predicate solvers (support,
reality etc.) just recurse with predicate rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Tally

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open scoped Extensions.Matrix

open Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

@[expose] public section
noncomputable section

open A

variable {S : Stage} {b : Budget}

/-- Estimate mode. -/
inductive Mode (S : Stage) where
  | tame (l : Level)
  | hot (p : Fire S)

def ok (b : Budget) (m : Mode S) : Hy ℝ → A S → Prop :=
  match m with
  | .tame l => Tame b l
  | .hot p => Hot b p

variable {m : Mode S} {x y : A S} {r t : Hy ℝ}

theorem mono (h : ok b m r x) (hr : r ≲[b] t) : ok b m t x := by
  cases m
  · exact Tame.mono h hr
  · exact Hot.mono h hr

theorem ok_add (h : ok b m r x) (h' : ok b m r y) : ok b m r (x + y) := by
  cases m
  · exact Tame.add h h'
  · exact Hot.add h h'

/-- Test a bound against the finite possibilities. -/
abbrev Cost := (Hy ℝ → Prop) → Prop

abbrev single (r : Hy ℝ) : Cost := fun k => k r
abbrev both (u v : Cost) : Cost := fun k => u k ∧ v k
abbrev every {ι : Type} (c : ι → Cost) : Cost := fun k => ∀ i, c i k
abbrev product (u v : Cost) : Cost := fun k => u fun r => v fun t => k (r * t)
abbrev divide (u : Cost) (r : Hy ℝ) : Cost := fun k => u fun t => k (t / r)

def Cert (b : Budget) (m : Mode S) (x : A S) (c : Cost) : Prop :=
  x = 0 ∨ ∃ r, ok b m r x ∧ ∀ k, c k → k r

variable {u v : Cost}

theorem finish (h : Cert b m x u) (k : u (fun r => r ≲[b] t)) : ok b m t x := by
  rcases h with rfl|⟨r, hr, hu⟩
  · cases m
    · exact Tame.zero
    · exact Hot.zero
  · exact mono hr (hu _ k)

theorem atom (h : ok b m r x) : Cert b m x (single r) :=
  .inr ⟨r, h, fun _ => id⟩

theorem zero (b) (m : Mode S) : Cert b m 0 (fun _ => True) := .inl rfl

theorem num (b) (m : Mode S) (n : ℕ) [n.AtLeastTwo] :
    Cert b m ofNat(n) (single 1) := by
  apply atom; cases m
  · exact Tame.ofNat n
  · exact Hot.ofNat n

theorem one (b) (m : Mode S) : Cert b m 1 (single 1) := by
  apply atom; cases m
  · exact Tame.one
  · exact Hot.one

theorem const (b) (m : Mode S) (c : Hy ℂ) : Cert b m (C c) (single ‖c‖) := by
  apply atom; cases m
  · exact Tame.const (.refl _)
  · exact Hot.const (.refl _)

theorem real (b) (m : Mode S) (r : Hy ℝ) : Cert b m (R r) (single r) := by
  apply atom; cases m
  · exact tame_R
  · exact hot_R

theorem weaken (h : Cert b m x u) (he : ∀ k, v k → u k) :
    Cert b m x v :=
  h.imp_right (by rintro ⟨r, hr, hu⟩; exact ⟨r, hr, fun k hv => hu k (he k hv)⟩)

theorem add (h : Cert b m x u) (h' : Cert b m y v) : Cert b m (x + y) (both u v) := by
  rcases h with rfl|⟨r, hr, hu⟩
  · rw [zero_add]; exact weaken h' fun _ => And.right
  rcases h' with rfl|⟨t, ht, hv⟩
  · rw [add_zero]; exact .inr ⟨r, hr, fun _ h => hu _ h.1⟩
  rcases b.total t r with h|h
  · exact .inr ⟨r, ok_add hr (mono ht h), fun _ h => hu _ h.1⟩
  · exact .inr ⟨t, ok_add (mono hr h) ht, fun _ h => hv _ h.2⟩

theorem mul (h : Cert b m x u) (h' : Cert b m y v) :
    Cert b m (x * y) (product u v) := by
  rcases h with rfl|⟨r, hr, hu⟩
  · exact .inl (zero_mul _)
  rcases h' with rfl|⟨t, ht, hv⟩
  · exact .inl (mul_zero _)
  refine .inr ⟨r * t, ?_, fun k h => hv _ (hu _ h)⟩
  cases m
  · exact Tame.mul_same hr ht
  · exact Hot.mul hr ht

theorem map {m' : Mode S} (h : Cert b m x u)
    (h0 : x = 0 → y = 0) (h' : ∀ r, ok b m r x → ok b m' r y) :
    Cert b m' y u := by
  rcases h with h|⟨r, h, k⟩
  · exact .inl (h0 h)
  · exact .inr ⟨_, h' _ h, k⟩

theorem neg (h : Cert b m x u) : Cert b m (-x) u := by
  refine map h (fun h => by rw [h, neg_zero]) (fun _ g => ?_)
  cases m
  · exact Tame.neg g
  · exact Hot.neg g

theorem sub (h : Cert b m x u) (h' : Cert b m y v) : Cert b m (x - y) (both u v) := by
  rw [sub_eq_add_neg]; exact add h (neg h')

theorem sum {ι : Type} (s : Finset ι) {x : ι → A S} {c : ι → Cost}
    (h : ∀ i, Cert b m (x i) (c i)) : Cert b m (∑ i ∈ s, x i) (every c) :=
  Finset.sum_induction x (fun z => Cert b m z (every c))
    (fun _ _ a a' => weaken (add a a') (fun _ g => ⟨g, g⟩)) (.inl rfl)
    (fun i _ => weaken (h i) (fun _ g => g i))

theorem prim_zero : prim (0 : A S) = 0 := A.ext fun _ => by
  rw [loc_prim, RingHom.map_zero, G.prim_zero]

theorem primitive (h : Cert b m x u) : Cert b m (prim x) u := by
  refine map h (fun h => by rw [h, prim_zero]) (fun _ g => ?_)
  cases m
  · exact Tame.prim g
  · exact Hot.prim g

theorem average (h : Cert b m x u) : Cert b m (mean x) u := by
  refine map h (fun h => by rw [h, mean, prim_zero, D_zero, sub_zero])
    (fun _ g => ?_)
  cases m
  · exact Tame.mean g
  · exact Hot.mean g

theorem angle (h : Cert b m x u) : Cert b m (D 0 x) u := by
  refine map h (fun h => by rw [h, D_zero]) (fun _ g => ?_)
  cases m
  · exact Tame.angle g
  · exact Hot.angle g

variable {l : Level} {p : Fire S}

theorem flat (hf : S.W.Flat) (i : Fin 5) (h : Cert b m x u) :
    Cert b m (D i.succ x) u := by
  refine map h (fun h => by rw [h, D_zero]) (fun _ g => ?_)
  cases m
  · exact Tame.loss_flat g hf i
  · exact Hot.flat_loss g hf i

theorem loss (i : Fin 5) (h : Cert b (.tame l) x u) (hl : l ≠ .c) :
    Cert b (.tame l.next) (D i.succ x) u :=
  map h (fun h => by rw [h, D_zero]) fun _ g => Tame.loss g i hl

theorem hot_loss (i : Fin 5) (h : Cert b (.hot p) x u) :
    Cert b (.hot p) (D i.succ x) (divide u (p.L i)) := by
  rcases h with rfl|⟨r, h, k⟩
  · exact .inl (D_zero _)
  · exact .inr ⟨_, Hot.loss h i, fun _ g => k _ g⟩

theorem tame (h : Tame b l r x) : Cert b (.tame l) x (single r) := atom h

theorem hot (h : Hot b p r x) : Cert b (.hot p) x (single r) := atom h

/-! ### Reality, support, angle independence and flashes -/

theorem flash_mean (h : Flash x) : Flash (mean x) := h.sub flash_D

theorem mute_real (r : Hy ℝ) : Mute (R (S := S) r) := .const

theorem mute_prim (h : Mute x) : Mute (prim x) := by
  intro s; rw [loc_prim, (h s).prim_zero]
  exact .zero

abbrev RealVal (x : A S) := bar x = x

namespace RealVal

theorem zero : RealVal (0 : A S) := RingHom.map_zero _

theorem one : RealVal (1 : A S) := RingHom.map_one _

theorem ofNat (n : ℕ) [n.AtLeastTwo] : RealVal (ofNat(n) : A S) :=
  map_ofNat _ _

theorem add (hx : RealVal x) (hy : RealVal y) : RealVal (x + y) := by
  rw [RealVal, RingHom.map_add, hx, hy]

theorem mul (hx : RealVal x) (hy : RealVal y) : RealVal (x * y) := by
  rw [RealVal, RingHom.map_mul, hx, hy]

theorem neg (hx : RealVal x) : RealVal (-x) := by
  rw [RealVal, RingHom.map_neg, hx]

theorem sub (hx : RealVal x) (hy : RealVal y) : RealVal (x - y) := by
  rw [RealVal, RingHom.map_sub, hx, hy]

theorem sum {ι : Type*} {f : ι → A S} {s : Finset ι} (h : ∀ i, RealVal (f i)) :
    RealVal (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => RealVal.add) zero fun i _ => h i

protected theorem D (i) (h : RealVal x) : RealVal (D i x) := by
  rw [RealVal, bar_D, h]

protected theorem prim (h : RealVal x) : RealVal (prim x) := by
  rw [RealVal, bar_prim, h]

protected theorem mean (h : RealVal x) : RealVal (mean x) := by
  rw [RealVal, bar_mean, h]

end RealVal

end
end

meta section
open Lean Meta

open A

inductive Kind | tame | hot | flash | tight | mute | real | flat
deriving DecidableEq

structure View where
  k : Kind
  s : Expr
  x : Expr
  b : Expr := default
  r : Expr := default
  /-- Level or fire -/
  p : Expr := default

def view? (e : Expr) : MetaM (Option View) := do
  let e ← whnfR e
  let args := e.getAppArgs
  if let some n := e.getAppFn.constName? then
    if n == ``Tame || n == ``Hot then
      if let #[s, b, p, r, x] := args then
        return some { k := if n == ``Tame then .tame else .hot, s, b, p, r, x }
    if let #[s, x] := args then
      if n == ``Flash then return some { k := .flash, s, x }
      if n == ``Tight then return some { k := .tight, s, x }
      if n == ``Mute then return some { k := .mute, s, x }
    if n == ``Window.Flat then return some { k := .flat, s := default, x := e }
    if n == ``Eq then
      if let #[t, lhs, x] := args then
        if t.isAppOfArity ``A 1 &&
            lhs.getAppArgs.any (·.isAppOfArity ``bar 1) then
          -- rough test; actual proof must have bar x = x
          return some { k := .real, s := t.appArg!, x }
  return none

structure Hint where
  k : Kind
  proof : Expr
  type : Expr

structure Hints where
  hints : Array Hint := #[]
  flat? : Option Expr := none
  numbers : Array Expr := #[]

def classify (ps : Array Expr) : MetaM Hints := do
  let mut h : Hints := {}
  for proof in ps do
    let type ← instantiateMVars (← inferType proof)
    match ← forallTelescope type (fun _ e => do return (← view? e).map View.k) with
    | some .flat => h := { h with flat? := some proof }
    | some k => h := { h with hints := h.hints.push ⟨k, proof, type⟩ }
    | none => h := { h with numbers := h.numbers.push proof }
  return h

def same (x y : Expr) : MetaM Bool :=
  withTransparency .reducible (isDefEqGuarded x y)

def hint? (hs : Hints) (g : View) : MetaM (Option (Expr × View)) :=
  hs.hints.findSomeM? fun h => withNewMCtxDepth do
    unless h.k == g.k || (g.k == .hot && h.k == .tame) do return none
    let (xs, _, e) ← forallMetaTelescope h.type
    let some v ← view? e | return none
    unless ← same v.x g.x do return none
    if v.k == .hot then
      unless ← same v.p g.p do return none
    let pf ← instantiateMVars (mkAppN h.proof xs)
    if pf.hasExprMVar then return none
    let some v ← view? (← instantiateMVars e) | return none
    return some (pf, v)

inductive Op
  | zero
  | one
  | num (n : Expr)
  | add (x y : Expr)
  | mul (x y : Expr)
  | sub (x y : Expr)
  | neg (x : Expr)
  | sum (t i f : Expr)
  | d (i x : Expr)
  | prim (x : Expr)
  | mean (x : Expr)
  | real (r : Expr)
  | c (c : Expr)
  | fail

def op (x : Expr) (fuel : Nat := 4) : MetaM Op := do
  let x := x.consumeMData.headBeta
  match x.getAppFn.constName?, x.getAppArgs with
  | some ``HAdd.hAdd, #[_, _, _, _, x, y] => return .add x y
  | some ``HMul.hMul, #[_, _, _, _, x, y] => return .mul x y
  | some ``HSub.hSub, #[_, _, _, _, x, y] => return .sub x y
  | some ``Neg.neg, #[_, _, x] => return .neg x
  | some ``OfNat.ofNat, #[_, n, _] =>
      return match n.rawNatLit? with
      | some 0 => .zero
      | some 1 => .one
      | _ => .num n
  | some ``Finset.sum, #[i, _, _, t, f] => return .sum t i f
  | some ``D, #[_, i, x] => return .d i x
  | some ``prim, #[_, x] => return .prim x
  | some ``mean, #[_, x] => return .mean x
  | some ``R, #[_, r] => return .real r
  | some ``C, #[_, c] => return .c c
  | _, _ =>
    let n + 1 := fuel | return .fail
    let some y ← withTransparency .reducible (unfoldDefinition? x) | return .fail
    op y n

def isZero (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 1).rawNatLit? == some 0

partial def predicate (hs : Hints) (g : View) : MetaM Expr := do
  checkSystem "tally"
  if let some h ← hint? hs g then return h.1
  let k := g.k
  let s := g.s
  let ns := if k == .real then ``RealVal else if k == .flash then ``Flash
            else if k == .tight then ``Tight else ``Mute
  let ideal := k == .flash || k == .tight
  let fail : MetaM Expr := throwError "tally: cannot prove {ns} for {g.x}"
  let go x := predicate hs { g with x }
  match ← op g.x with
  | .zero => mkAppOptM (ns.str "zero") #[s]
  | .one => if !ideal then mkAppOptM (ns.str "one") #[s] else fail
  | .num n => if !ideal then mkAppOptM (ns.str "ofNat") #[s, n, none] else fail
  | .real r =>
    if k == .real then mkAppOptM ``bar_real #[s, r]
    else if k == .mute then mkAppOptM ``mute_real #[s, r]
    else fail
  | .c c => if k == .mute then mkAppOptM ``Mute.const #[s, c] else fail
  | .add x y => mkAppM (ns.str "add") #[← go x, ← go y]
  | .sub x y => mkAppM (ns.str "sub") #[← go x, ← go y]
  | .neg x => mkAppM (ns.str "neg") #[← go x]
  | .mul x y =>
    if !ideal then mkAppM (ns.str "mul") #[← go x, ← go y]
    else if let some p ← observing? (go y) then
      mkAppOptM (ns.str "mul_left") #[s, x, y, p]
    else mkAppOptM (ns.str "mul_right") #[s, x, y, ← go x]
  | .sum t i f =>
    let h ← withLocalDeclD `i i fun j => do mkLambdaFVars #[j] (← go (mkApp f j))
    mkAppOptM (ns.str "sum") #[s, i, f, t, h]
  | .d i x =>
    if k == .flash && isZero i then mkAppOptM ``flash_D #[s, x]
    else if k == .mute then mkAppM ``Mute.D #[← go x, i]
    else mkAppM (ns.str "D") #[i, ← go x]
  | .prim x =>
    if k == .flash then mkAppOptM ``flash_prim #[s, x]
    else if k == .mute then mkAppM ``mute_prim #[← go x]
    else mkAppM (ns.str "prim") #[← go x]
  | .mean x =>
    if k == .mute then mkAppOptM ``mute_mean #[s, x]
    else if k == .flash then mkAppM ``flash_mean #[← go x]
    else mkAppM (ns.str "mean") #[← go x]
  | _ => fail

def decideTrue (p : Expr) : MetaM Expr := do
  unless ← isDefEq (← mkDecide p) (mkConst ``Bool.true) do
    throwError "tally: level mismatch, would need {p}"
  mkDecideProof p

def atomProof (hs : Hints) (g v : View) (pf : Expr) : MetaM Expr := do
  let mut h := pf
  unless ← same v.b g.b do
    h ← mkAppOptM (if v.k == .tame then ``Tame.widen else ``Hot.widen)
      #[g.b, none, none, none, none, h]
  if g.k == .hot then
    if v.k == .tame then h ← mkAppM ``Tame.hot #[h, g.p]
    mkAppM ``hot #[h]
  else
    unless ← same v.p g.p do
      if let some f := hs.flat? then
        h ← mkAppOptM ``Tame.flat #[none, none, none, none, g.p, none, h, f]
      else
        let le ← decideTrue (← mkAppM ``LE.le #[v.p, g.p])
        h ← mkAppM ``Tame.raise #[h, le]
    mkAppM ``tame #[h]

partial def certify (hs : Hints) (g : View) : MetaM Expr := do
  checkSystem "tally"
  if let some (pf, v) ← hint? hs g then return ← atomProof hs g v pf
  let b := g.b
  let isHot := g.k == .hot
  let m ← mkAppOptM (if isHot then ``Mode.hot else ``Mode.tame) #[g.s, g.p]
  let go x := certify hs { g with x }
  match ← op g.x with
  | .zero => mkAppM ``zero #[b, m]
  | .one => mkAppM ``one #[b, m]
  | .num n => mkAppOptM ``num #[none, b, m, n, none]
  | .real r => mkAppM ``real #[b, m, r]
  | .c c => mkAppM ``const #[b, m, c]
  | .add x y => mkAppM ``add #[← go x, ← go y]
  | .mul x y => mkAppM ``mul #[← go x, ← go y]
  | .neg x => mkAppM ``neg #[← go x]
  | .sub x y => mkAppM ``sub #[← go x, ← go y]
  | .sum t i f =>
    let h ← withLocalDeclD `i i fun j => do mkLambdaFVars #[j] (← go (mkApp f j))
    mkAppOptM ``sum #[none, b, m, i, t, f, none, h]
  | .prim x => mkAppM ``primitive #[← go x]
  | .mean x => mkAppM ``average #[← go x]
  | .d i x =>
    if isZero i then return ← mkAppM ``angle #[← go x]
    unless i.isAppOfArity ``Fin.succ 2 do throwError "tally needs 0 or successor index"
    let i := i.appArg!
    if let some f := hs.flat? then mkAppM ``flat #[f, i, ← go x]
    else if isHot then mkAppM ``hot_loss #[i, ← go x]
    else
      let prev ← match (← whnf g.p).constName? with
        | some ``Level.a => pure ``Level.φ
        | some ``Level.b => pure ``Level.a
        | some ``Level.c => pure ``Level.b
        | _ => throwError "tally: cannot differentiate into level {g.p}"
      let p := mkConst prev
      mkAppM ``loss #[i, ← certify hs { g with p, x },
        ← decideTrue (← mkAppM ``Ne #[p, mkConst ``Level.c])]
  | _ => throwError "tally: cannot estimate {g.x}"

def normalize (e : Expr) : MetaM Expr := do
  Meta.transform (← Core.betaReduce e) (post := fun x => do
    if x.isAppOfArity ``Lane.wt 4 then
      let thm ← match (← whnfD (x.getArg! 2)).constName? with
        | some ``Level.a => pure ``Lane.wt_a
        | some ``Level.b => pure ``Lane.wt_b
        | some ``Level.c => pure ``Lane.wt_c
        | some ``Level.φ => pure ``Lane.wt_φ
        | _ => return .done x
      let pf ← mkAppOptM thm #[none, x.getArg! 1, x.getArg! 3]
      return .done (← inferType pf).appArg!
    return .done x)

def lengths (hs : Hints) (p : Expr) (target : Expr) : MetaM (Array Expr) := do
  let out ← IO.mkRef #[]
  let push (e : Expr) := out.modify fun arr => if arr.contains e then arr else arr.push e
  push (← mkAppM ``Lane.facts #[p])
  if let some f := hs.flat? then push (← mkAppM ``Lane.flat #[p, f])
  target.forEach fun e => do
    if (e.isAppOfArity ``Lane.X 4 || e.isAppOfArity ``Lane.L 4) && !e.appArg!.hasLooseBVars then
      let name := if e.isAppOf ``Lane.X then ``Lane.wid else ``Lane.len
      push (← mkAppM name #[p, e.appArg!])
  out.get

partial def bound (hs : Hints) (g : View) (p : Expr) : MetaM Expr := do
  checkSystem "tally"
  let p ← whnfR p
  if p.isAppOfArity ``And 2 then
    return ← mkAppM ``And.intro #[← bound hs g (p.getArg! 0), ← bound hs g (p.getArg! 1)]
  if p.isConstOf ``True then return mkConst ``True.intro
  if p.isForall then
    return ← forallTelescope p fun xs q => do mkLambdaFVars xs (← bound hs g q)
  unless p.isAppOfArity ``Budget.Bound 3 do throwError "tally: unexpected leaf {p}"
  let target ← normalize p
  let ls ← if g.k == .hot then lengths hs (← mkAppM ``Fire.toLane #[g.p]) target else pure #[]
  try
    Grow.prove target (hs.numbers ++ ls)
  catch e =>
    throwError "tally: failed cost check {target}\n{e.toMessageData}"

def run (hs : Hints) (target : Expr) : MetaM Expr :=
  forallTelescope target fun xs ty => do
    let some g ← view? ty | throwError "tally: unrecognized goal {ty}"
    if g.k == .flat then throwError "tally: not a goal"
    if g.k != .tame && g.k != .hot then
      return ← mkLambdaFVars xs (← predicate hs g)
    let cert ← certify hs g
    let f ← mkAppOptM ``finish #[none, none, none, none, g.r, none, cert]
    mkLambdaFVars xs (mkApp f (← bound hs g (← inferType f).bindingDomain!))

open Elab Tactic

scoped elab "tally" "[" args:term,* "]" : tactic =>
  closeMainGoalUsing `tally fun target _ => do
    let ps ← args.getElems.mapM fun stx => elabTerm stx none
    let hs ← classify (← ps.mapM instantiateMVars)
    let pf ← run hs (← instantiateMVars target)
    unless ← isDefEq (← inferType pf) target do throwError "tally: unexpected type"
    return pf

end

section

open A

variable {S : Stage} {p : Fire S} {x : Fin 4 → A S} {y : A S}

example (hx : ∀ i, Mild .φ 1 (x i)) :
    Mild .b 1 (D 0 (∑ i, 2 * dx i (ds (x i)))) := by
  tally [hx]

example (hf : S.W.Flat) (hy : Tame .base .c 1 y) :
    Mild .φ 1 (ds y + 1 + prim y) := by
  tally [hf, hy]

example (hx : ∀ i, Hot S.ω.sub p (p.X i / p.d) (x i)) (hy : Tame .base .c 1 y) :
    Hot S.ω.sub p (1 / p.d) (D 0 (∑ i, dx i (x i * y))) := by
  tally [hx, hy]

example (hy : Mild .a 1 y) :
    ∀ p : Fire S, Hot S.ω.sub p (p.wt .b) (ds (prim y)) := by
  tally [hy.hot_prim]

example (hy : Mute y) : Mute (∑ i, dx i (mean (x i)) * prim (R 3 - (y + C 0) * 2)) := by
  tally [hy]

example (hy : Tight y) : Tight (ds y * (∑ i, D 0 (x i))) := by
  tally [hy]

example : Flash (ds (∑ i, (2 * (dx i y * D 0 (x i)) + prim (x i)))) := by
  tally []

example (hx : ∀ i, bar (x i) = x i) :
    let z := ∑ i, -(ds (mean (x i)) - prim (3 * R 2))
    bar z = z := by
  dsimp only
  tally [hx]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Tally
