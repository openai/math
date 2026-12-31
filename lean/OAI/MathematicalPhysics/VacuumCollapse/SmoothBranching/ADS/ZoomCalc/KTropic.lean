module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tropic
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tropic

/-!
# Tropical bounds on K

`ktropic [h₁, h₂, ...]` lifts the `tropic` solver to K using
`KGrow.View`. As there, include explicit hints for
nonnegativity or positivity. Can be useful for **exact**
bounds with slack factors, including when justifying many
such bounds.

```lean
open ADS ADS.ZoomCalc

example [Zoom] [Request] [Design] (x : K)
    (h : |x| ≤ c 10.9) :
    1 + (|x| * c 2)^300 ≤ K.logSize := by
  ktropic [h, K.real_lt_logSize (c 11)]
```

* Goals and hints as `tropic`: `≤`, `<`, `≥`, `>`, also `False`
  (goal), `=` and `∧` (hints). On K or ℝ.
* K operations: bounds with literals, `+`, `*`, `⁻¹`, `/`,
  `^` (literal natural exponent), `K.sqrt`, `max`, `K.real`,
  `•` (ℝ or K scalar). Absolute value nonnegativity (not
  other rules on it; you might simplify first, e.g. `abs_mul`).
* **Coarse slots**: automatic bounds for `(c q : K)` or
  `(c q : ℝ)` (these casts correspond), when `q` is
  a coarse literal key. Knows lower bound `2 ^ 4096`
  and spacing at power `10^9`.
* No unfolding. Use standard syntax, types and instances,
  no metavariables; write atoms and slots consistently,
  e.g. pick one of `10.9` and `10.90`. Avoid expressions with
  expensive definitional equality.
* API: `ADS.ZoomCalc.KTropic.prove`.

Other tactics (e.g. `kgrow`) can be much better suited for
general arithmetic, price estimates or other uses of the slots.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic

set_option autoImplicit false

open Ultra

public section

/-! ## Coarse slot bounds -/

section
variable [Request] [Design]

set_option exponentiation.threshold 4096 in
lemma huge (q : ℚ) (hq : Slot.Coarse q) : (2:ℝ) ^ 4096 < c q := by
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact Nat.cast_lt.mpr ((Slot.base_step _).trans_le (c_start hq))

set_option exponentiation.threshold 4096 in
lemma gap (p q : ℚ) (hp : Slot.Coarse p) (hq : Slot.Coarse q) (h : p < q) :
    (c p : ℝ) ^ 1000000000 < c q := by
  suffices ∀ i : ℕ, i ≤ 2^4096 → (c p : ℝ)^i < c q from this _ (by decide)
  intro i hi
  have h' : i ≤ c p + 2^4096 := le_trans hi (Nat.le_add_left ..)
  rw [← Nat.cast_pow]
  exact Nat.cast_lt.mpr ((Nat.pow_le_pow_right (c_pos hp) h').trans_lt
    ((Slot.pow_step _).trans_le (c_step hp hq h)))

end

/-! ## Transfer lemmas -/

lemma number [Zoom] (n : ℕ) :
    KGrow.View (n : K) (fun [UIdx] => @OfNat.ofNat ℝ n ⟨(n : ℝ)⟩) := KGrow.nat n

lemma base (p : Prop) : p ↔ Ev p := ev_const.symm

lemma given (p : Prop) (q : Hy Prop) (e : p ↔ Ev q) : p → Ev q := e.mp

lemma finish (t : Prop) (p q : Hy Prop) (e : t ↔ Ev p) (h : Ev q)
    (g : ∀ [UIdx], q → p) : t := e.mpr (h.mono g)

lemma both (p q : Hy Prop) (h : Ev p) (g : Ev q) : Ev (p ∧ q) := h.and g

lemma dummy : Ev ((0:ℝ) ≤ 0) := ev_const.mpr le_rfl

end

meta section
open Lean Meta

/-- An expression over K gets jointly reified in real sequences.
We cache the result and the `KGrow.View` witness. -/
structure View where
  seq : Expr
  pf : Expr

abbrev Cache := PersistentHashMap (Expr × Expr) View
abbrev M := StateRefT Cache MetaM

def call (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

def checkEq (x y : Expr) : MetaM Unit := do
  unless ← isDefEqGuarded x y do throwError "ktropic: can't match {x} and {y}"

/-- Checks arguments, in particular to check instances against parsed terms. -/
def useLemma (n : Name) (args : Array Expr) : MetaM Expr := do
  let mut t := (← getConstInfo n).type
  for i in [:args.size] do
    checkEq (t.bindingDomain!.instantiateRevRange 0 i args) (← inferType args[i]!)
    t := t.bindingBody!
  return call n args

def isK (e : Expr) := e.isAppOfArity ``K 1

partial def view (z a : Expr) : M View := withIncRecDepth do
  let a := a.headBeta.consumeMData
  let key := (z, a)
  if let some v := (← get).find? key then return v
  checkSystem "ktropic"
  let pf ← step z a
  let t ← inferType pf
  checkEq a (t.getArg! 1)
  let v := ⟨t.appArg!, pf⟩
  modify (·.insert key v)
  return v
where
  step (z a : Expr) : M Expr := do
    let op (n : Name) (args : Array Expr) : M Expr :=
      useLemma n (#[z] ++ args)
    let unary (n : Name) (x : Expr) (extra : Array Expr := #[]) : M Expr := do
      let u ← view z x
      op n (#[x, u.seq] ++ extra ++ #[u.pf])
    let binary (n : Name) (x y : Expr) : M Expr := do
      let u ← view z x
      let v ← view z y
      op n #[x, y, u.seq, v.seq, u.pf, v.pf]

    match_expr (meta := false) a with
    | OfNat.ofNat _ n _ =>
      if let some k := n.rawNatLit? then
        if k == 0 then return ← op ``KGrow.zero #[]
        if k == 1 then return ← op ``KGrow.one #[]
        return ← op ``number #[n]
    | OfScientific.ofScientific _ _ m b e => return ← op ``KGrow.scientific #[m, b, e]
    | Nat.cast _ _ n => return ← op ``KGrow.nat #[n]
    | DFunLike.coe _ _ _ _ f x =>
      if f.isAppOfArity ``K.real 1 then return ← op ``KGrow.real #[x]
    | HSMul.hSMul α β _ _ x y =>
      if α.isConstOf ``Real && isK β then return ← unary ``KGrow.smul y #[x]
      if isK α && isK β then return ← binary ``KGrow.mul x y
    | HMul.hMul α β _ _ x y =>
      if isK α && isK β then return ← binary ``KGrow.mul x y
    | HAdd.hAdd α β _ _ x y =>
      if isK α && isK β then return ← binary ``KGrow.add x y
    | HDiv.hDiv α β _ _ x y =>
      if isK α && isK β then return ← binary ``KGrow.div x y
    | HPow.hPow α β _ _ x n =>
      if isK α && β.isConstOf ``Nat && n.nat?.isSome then return ← unary ``KGrow.pow x #[n]
    | Inv.inv _ _ x => return ← unary ``KGrow.inv x
    | _root_.abs _ _ _ x => return ← unary ``KGrow.mag x
    | K.sqrt _ x => return ← unary ``KGrow.root x
    | Max.max _ _ x y => return ← binary ``KGrow.maxV x y
    | _ => pure ()
    op ``KGrow.leaf #[a]

/-- Translate an input comparison to a real comparison and certify
that the former is equivalent to the latter holding eventually. The
view here uses `seq : Hy Prop` and an iff proof. -/
def cmp (p : Expr) : M View := do
  let leaf : M Expr := pure (call ``base #[p])
  let translate (n : Name) (α x y : Expr) : M Expr := do
    if isK α then
      let z := α.appArg!
      let u ← view z x
      let v ← view z y
      useLemma n #[z, x, y, u.seq, v.seq, u.pf, v.pf]
    else leaf
  let e ← match_expr (meta := false) p.headBeta.consumeMData with
    | Eq α x y => translate ``KGrow.eq α x y
    | LE.le α _ x y => translate ``KGrow.le α x y
    | LT.lt α _ x y => translate ``KGrow.lt α x y
    | GE.ge α _ x y => translate ``KGrow.le α y x
    | GT.gt α _ x y => translate ``KGrow.lt α y x
    | _ => leaf
  let t ← inferType e
  checkEq p t.appFn!.appArg!
  return ⟨t.appArg!.appArg!, e⟩

-- Joining translated hints; each term proves an Ev.

def topic (pf : Expr) : MetaM Expr := do return (← inferType pf).appArg!

def join (a b : Expr) : MetaM Expr := do
  return call ``both #[← topic a, ← topic b, a, b]

partial def hint (h : Expr) : M Expr := withIncRecDepth do
  let p ← instantiateMVars (← inferType h)
  unless ← isProp p do throwError "ktropic: expected proposition"
  if p.headBeta.consumeMData.isAppOfArity ``And 2 then
    return ← join (← hint (.proj ``And 0 h)) (← hint (.proj ``And 1 h))
  let u ← cmp p
  return call ``given #[p, u.seq, u.pf, h]

/-! Add hints for coarse slots. Maintain comparisons spanning the sorted
list of recognized keys, in order of discovery. Use the literal key
expression so Tropic can match structurally (so as usual spell
expressions consistently). -/

structure Key where
  q : Rat
  expr : Expr

abbrev Table := PersistentHashMap (Expr × Expr) (List Key)

def registerSlot (seen : IO.Ref Table) (r d : Expr) (k : Key) : IO (Array Expr) := do
  let t ← seen.get
  let ks := (t.find? (r, d)).getD []
  let (before, after) := ks.span (fun j => j.q < k.q)
  if after.head?.any (fun j => j.q == k.q) then return #[]
  seen.set (t.insert (r, d) (before ++ k :: after))
  let step (i j : Key) := call ``gap #[r, d, i.expr, j.expr,
    Market.coarseProof i.q, Market.coarseProof j.q, Market.ltProof i.q j.q]
  let lower := match before.getLast? with
    | some i => step i k
    | none => call ``huge #[r, d, k.expr, Market.coarseProof k.q]
  if let some j := after.head? then return #[lower, step k j]
  return #[lower]

def slotHook : MetaM Tropic.Hook := do
  let seen ← IO.mkRef {}
  return fun atom => do
    if atom.isAppOfArity ``Nat.cast 3 then
      let e := atom.appArg!.headBeta.consumeMData
      if e.isAppOfArity ``c 3 then
        if let some q ← Market.readKey? e.appArg! then
          if q ≤ 200 then
            return ← registerSlot seen (e.getArg! 0) (e.getArg! 1) ⟨q, e.appArg!⟩
    return #[]

/-- Prove a target given the well-typed hints. -/
public def prove (target : Expr) (hs : Array Expr) : MetaM Expr := do
  let target ← instantiateMVars target
  unless ← isProp target do throwError "ktropic: expected proposition"
  withNewMCtxDepth <| StateRefT'.run' (s := ({} : Cache)) do
    let v ← cmp target
    let mut hints := none
    for h in hs do
      let a ← hint (← instantiateMVars h)
      let b ← if let some b := hints then join b a else pure a
      hints := some b
    let givenPf := hints.getD (mkConst ``dummy)
    let q ← topic givenPf
    let solved ← withLocalDeclD `i (mkConst ``UIdx) fun i =>
      withLocalDeclD `h (mkApp q i) fun h => do
        let pf ← Tropic.prove (mkApp v.seq i) #[h] (← slotHook)
        mkLambdaFVars #[i, h] pf
    return call ``finish #[target, v.seq, q, v.pf, givenPf, solved]

open Elab Tactic

/-- Tropical size arithmetic on K. -/
scoped elab &"ktropic" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `ktropic fun p _ => do
    let hints ← hs.getElems.mapM fun h => elabTerm h none
    prove p hints

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
