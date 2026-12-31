module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Suit

/-!
# Scalar comparisons in the bridge scales

An aid to tracking the coarser allowances. Supplied with `Tiny`, we
can compare powers of the grain and of the block scale: in increasing
order of exponents there is always an ample drop. The tactic at the end
of the file runs `klinear` with such false-color contrasts available as
hints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy

set_option autoImplicit false

public section
noncomputable section

open Ultra Set ZoomCalc ZoomCalc.Cart

open Zinc

variable [Request] [Design] [Block] [Grain] [Zoom]
variable {g : Hall K} (t : Tiny g)
include t

omit [Request] [Design] [Block] [Grain] t in
private lemma drop {x : K} {n m : ℕ} (xp : 0 < x) (xs : x ≤ 1e-20) (h : n < m) :
    0 < x ^ m ∧ x ^ m ≤ 1e-20 * x ^ n := by
  refine ⟨pow_pos xp _, (pow_le_pow_of_le_one xp.le (xs.trans (by norm_num)) h).trans ?_⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right xs (pow_nonneg xp.le _)

section
omit [Request] [Design] [Block] t

lemma start :
    p ^ 1 = p ∧ (p:K) ≤ 1e-20 :=
  ⟨pow_one _,p_small⟩

lemma pp (m n : ℕ) (h : m < n) :
    (p:K) ^ n ≤ 1e-20 * p ^ m :=
  (drop p_pos p_small h).2

lemma pb (n : ℕ) :
    (p:K) ^ n = (K.real board.p)^n ∧ p = K.real board.p :=
  ⟨rfl,rfl⟩

end

lemma pd (n : ℕ) (h : n + 1 ≤ 10 ^ 100) :
    0 < g.d ∧ g.d ≤ 1e-20 * p ^ n :=
  ⟨t.d_pos,(t.d_pow _ h).trans ((drop p_pos p_small (Nat.lt_succ_self n)).2)⟩

set_option exponentiation.threshold 4096 in
lemma ds (r : ℚ) (a : Slot.Valid r) :
    0 < g.d ^ s r ∧ g.d ^ s r ≤ 1e-20 * g.d := by
  have n : 1 < s r :=
    lt_of_lt_of_le (lt_trans (by decide) (Slot.base_step _)) (s_start a)
  simpa only [pow_one] using drop t.d_pos t.d_small n

lemma ss (r u : ℚ) (a : Slot.Valid r) (b : Slot.Valid u) (c : r < u) :
    0 < g.d ^ s u ∧ g.d ^ s u ≤ 1e-20 * g.d ^ s r :=
  drop t.d_pos t.d_small ((Slot.lt_step _).trans_le (s_step a b c))

end
end

section

meta section
open Lean Meta

structure Scale where
  grains : Std.HashSet Nat := {1}
  slots : Std.HashMap Rat Expr := ∅
  board : Bool := false

def peekBoard (e : Expr) := e.isAppOf ``Board.p

def peekGrain (e : Expr) := e.isAppOf ``Grain.p || peekBoard e

def peekP (e : Expr) :=
  e.isAppOf ``Zinc.p || peekGrain e || ((e.getAppArgs.back?).any peekGrain)

def scan (exprs : Array Expr) : MetaM Scale := do
  let act : StateT Scale MetaM Unit := exprs.forM fun expr => expr.forEach fun e => do
    if peekBoard e then modify fun s => {s with board := true}
    if e.isAppOfArity ``HPow.hPow 6 then
      let m := e.appArg!
      if m.isAppOfArity ``Block.s 4 then
        if let some q ← Market.readKey? m.appArg! then
          modify fun s => {s with slots := s.slots.insert q m.appArg!}
      else if peekP e.appFn!.appArg! then
        if let some n := m.nat? then
          if n > 0 && n ≤ 10^6 then
            modify fun s => {s with grains := s.grains.insert n}
  return (← act.run {}).2

def hints (t : Expr) (s : Scale) : MetaM (Array Expr) := do
  let ty ← whnf (← inferType t)
  unless ty.isAppOfArity ``Tiny 6 do throwError "expected Tiny"
  let tiny (n : Name) := mkApp (mkAppN (mkConst n) ty.getAppArgs) t
  let g (n : Name) := mkAppN (mkConst n) (ty.getAppArgs.extract 3 5)
  let mut hs := #[g ``start]
  let mut m := mkNatLit 1
  for n in s.grains.toArray.qsort (· < ·) do
    let k := mkNatLit n
    if s.board then hs := hs.push (mkApp (g ``pb) k)
    if n != 1 then
      let h ← mkDecideProof (← mkLt m k)
      hs := hs.push (mkApp3 (g ``pp) m k h)
    m := k
  let r := mkApp (tiny ``pd) m
  let a ← mkDecideProof (← inferType r).bindingDomain!
  hs := hs.push (mkApp r a)
  let mut prev : Option (Rat × Expr) := none
  for (q,e) in s.slots.toArray.qsort (·.1 < ·.1) do
    if let some (p,d) := prev then
      hs := hs.push (mkApp5 (tiny ``ss) d e (Market.validProof p) (Market.validProof q)
        (Market.ltProof p q))
    else
      hs := hs.push (mkApp2 (tiny ``ds) e (Market.validProof q))
    prev := some (q,e)
  return hs

end

public meta section
open Lean Meta Elab Tactic

/-- As `klinear`, with extra hints for powers of `Zinc.p` and hall `d`.
* Also picking up e.g. `board.p`; expands `Zinc.p` during translation.
* Powers must be visible in the input hints or goal (not via
  expansion), or in one of the optional `with` terms, where they need
  not be about your particular `d`.
* Stick to consistent syntax and limited size: standard
  notation and instances, all expressions well typed, metavariable-
  free inputs. Literal positive integer powers (grain),
  `s` of a valid literal key (d).
* Separator factor is 1e-20. -/
scoped syntax &"buoy" (colGt &" report")? (colGt " (" &"expand" " := " "[" ident,* "]" ")")?
  ppSpace term:max (colGt " [" term,* "]")? (colGt " with " "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| buoy $[report%$r]? $[(expand := [$ns,*])]? $t $[[$hs,*]]? $[with [$ws,*]]?) => do
  let expand ← (ns.map (·.getElems) |>.getD #[]).mapM fun n =>
    realizeGlobalConstNoOverloadWithInfo n
  closeMainGoalUsing `buoy fun goal _ => do
    let t ← elabTerm t none
    let hs ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => elabTerm h none
    let ws ← (ws.map (·.getElems) |>.getD #[]).mapM fun w => elabTerm w none
    let s ← scan (← (ws.push goal ++ (← hs.mapM fun e => inferType e)).mapM instantiateMVars)

    let extra ← hints (← instantiateMVars t) s
    ZoomCalc.KLinear.prove goal (hs ++ extra) (expand.push ``Zinc.p) r.isSome

end
end

open Zinc ZoomCalc

example [Request] [Design] [Block] [Grain] [Zoom] {h : Hall K} (t : Tiny h)
    (x : K) (hx : 0 ≤ x) :
    |max (-x) (h.d ^ s 280.1)| / 2 + K.real (board.p ^ 7) ≤
      p ^ 6 ∧ 2 * h.d ^ s 280.1 < h.d ^ s 280 := by
  buoy report t [hx]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy
