module

public import OAI.NumberTheory.HeckeWeil.Flats.Oom.Rules
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Bounding maxima using hints

We use `peak` for maximum over a finite domain.
This file also has some general hints for the tactic, and the syntactic decomposition
(`form`) used in Engine.
-/

public section

namespace OAI.NumberTheory.HeckeWeil.Flats

universe u

/-- Maximum (on a finite domain, default zero). -/
@[expose] noncomputable def peak {α : Type u} (f : α → ℕ) : ℕ := ⨆ i, f i

theorem peak_le {α : Type u} {f : α → ℕ} {n : ℕ} (h : ∀ i, f i ≤ n) : peak f ≤ n :=
  ciSup_le' h

theorem le_peak {α : Type u} [Finite α] (f : α → ℕ) (i : α) : f i ≤ peak f :=
  le_ciSup (Set.finite_range f).bddAbove i

namespace Oom

@[oom_hint] theorem sum_bound {α : Type u} [Fintype α] (f : α → ℕ) :
    ∑ i, f i ≤ Nat.card α * peak f := by
  rw [Nat.card_eq_fintype_card]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => le_peak f i)

@[oom_hint] theorem fcard {α : Type u} [Fintype α] :
    Fintype.card α = Nat.card α := Nat.card_eq_fintype_card.symm

attribute [oom_hint] Nat.card_fin Nat.card_prod Nat.card_sum Nat.card_fun shield_eq
  Nat.mod_le

@[oom_hint] theorem card_bool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]

@[oom_hint] theorem card_unit : Nat.card Unit = 1 := Nat.card_unique

attribute [oom_hint] Finite.card_option Finite.card_subtype_le

@[oom_hint] theorem fin_lt {n : ℕ} (i : Fin n) : i.val < n := i.isLt

@[oom_hint] theorem ite_up (p : Prop) [Decidable p] (x y : ℕ) :
    (if p then x else y) ≤ max x y := by split <;> omega

@[oom_hint] theorem ite_lower (p : Prop) [Decidable p] (x y : ℕ) :
    (if p then x else y) ≥ min x y := by split <;> omega

namespace Push

variable (x y X Y : ℕ)

theorem cLog (h : x ≤ X) : Nat.clog 2 x ≤ Nat.clog 2 X := Nat.clog_monotone _ h

theorem add (h : x ≤ X) (k : y ≤ Y) : x + y ≤ X + Y := Nat.add_le_add h k
theorem mul (h : x ≤ X) (k : y ≤ Y) : x * y ≤ X * Y := Nat.mul_le_mul h k
theorem maxi (h : x ≤ X) (k : y ≤ Y) : max x y ≤ max X Y := by omega
theorem mini (h : x ≤ X) (k : y ≤ Y) : min x y ≤ min X Y := by omega

theorem sub (h : x ≤ X) : x - y ≤ X - y := by omega
theorem sub' (h : x ≤ X) : x - y ≤ X := by omega
theorem div (h : x ≤ X) : x / y ≤ X / y := Nat.div_le_div_right h
theorem div' (h : x ≤ X) : x / y ≤ X := le_trans (Nat.div_le_self ..) h
theorem pow (h : x ≤ X) : x ^ y ≤ X ^ y := Nat.pow_le_pow_left h y
theorem pow' (h : x ≤ X) (k : y ≤ Y) : x ^ y ≤ max 1 (X ^ Y) := by
  apply le_trans (pow x y X h)
  rcases X.eq_zero_or_pos with rfl | hp
  · cases y <;> simp
  exact le_trans (Nat.pow_le_pow_right hp k) (le_max_right ..)

end Push

open Lean Meta

meta section

def rawNum? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]!.rawNatLit?
  else if e.isConstOf ``Nat.zero then some 0
  else e.rawNatLit?

def num? (e : Expr) : Option (Nat × Expr) :=
  if e.isAppOfArity ``shield 1 then
    (rawNum? e.appArg!).map fun n => (n, mkApp (mkConst ``shield_eq) e.appArg!)
  else (rawNum? e).map fun n => (n, nrfl e)

inductive Op
  | add | sub | mul | div | pow | mini | maxi
  deriving Inhabited, BEq

inductive Form
  | num (n : Nat) (eq : Expr)
  | bin (op : Op) (x y : Expr)
  | clog (x : Expr)
  | peak (u : Level) (type f : Expr)
  | atom
  deriving Inhabited

def op? : Name → Option Op
  | ``HAdd.hAdd | ``Add.add | ``Nat.add => some .add
  | ``HSub.hSub | ``Sub.sub | ``Nat.sub => some .sub
  | ``HMul.hMul | ``Mul.mul | ``Nat.mul => some .mul
  | ``HDiv.hDiv | ``Div.div | ``Nat.div => some .div
  | ``HPow.hPow | ``Pow.pow | ``Nat.pow => some .pow
  | ``Max.max | ``Nat.max => some .maxi
  | ``Min.min | ``Nat.min => some .mini
  | _ => none

def form (e : Expr) : Form := Id.run do
  if let some (k, h) := num? e then return .num k h
  if e.isAppOfArity ``Nat.succ 1 then return .bin .add e.appArg! (mkNatLit 1)
  let .app (.app _ x) y := e | return .atom
  let .const name us := e.getAppFn | return .atom
  if let some op := op? name then return .bin op x y
  if name == ``Nat.clog && rawNum? x == some 2 then return .clog y
  if name == ``peak then return .peak us.head! x y
  return .atom

def applyFact (lem : Name) (args : Array Expr) : MetaM Fact := do
  let pf := mkAppN (mkConst lem) args
  let some (c, _) := cmp? (← inferType pf) | throwError "bad fact lemma: {pf}"
  return ⟨c, pf⟩

namespace Peak

-- Push an upper bound through all active peak binders at once.
structure Binder where
  u : Level
  type : Expr
  v : Expr
  deriving Inhabited

structure Ctx where
  hints : Hints
  bs : List Binder := []
  cache : IO.Ref (Std.HashMap Expr (Option Fact))
  fuel : Nat := 160

def Ctx.closed (s : Ctx) (e : Expr) :=
  s.bs.all fun b => !e.containsFVar b.v.fvarId!

def refl (x : Expr) : Fact :=
  ⟨⟨x, x, .le⟩, mkApp (mkConst ``Nat.le_refl) x⟩

def trans (a b : Fact) : Fact :=
  ⟨⟨a.x, b.y, .le⟩, mkApp5 (mkConst ``Nat.le_trans) a.x a.y b.y a.le b.le⟩

def fallback (s : Ctx) (x : Expr) : MetaM (Option Fact) := do
  let mut f := refl x
  for b in s.bs do
    if f.y.containsFVar b.v.fvarId! then
      let .some inst ← trySynthInstance (mkApp (mkConst ``Finite [b.u.succ]) b.type)
        | return none
      let funY ← mkLambdaFVars #[b.v] f.y
      let y := mkApp2 (mkConst ``peak [b.u]) b.type funY
      f := trans f ⟨⟨f.y, y, .le⟩, mkApp4 (mkConst ``le_peak [b.u]) b.type inst funY b.v⟩
  return some f

-- Bound x using syntax and hints until we get an expression not using any of
-- the active peak binders; return a fact. We can bound even through nested peaks.
-- If needed, fall back on peak itself over the relevant indices.
--
-- Order can matter, as we follow one chain of hints.
mutual
partial def bound (s : Ctx) (x : Expr) : MetaM (Option Fact) := do
  if s.closed x then return some (refl x)
  if let some f := (← s.cache.get)[x]? then return f
  if s.fuel == 0 then return none
  s.cache.modify (·.insert x none)
  let f ← core { s with fuel := s.fuel - 1 } x
  s.cache.modify (·.insert x f)
  return f

partial def core (s : Ctx) (x : Expr) : MetaM (Option Fact) := do
  for edge in ← s.hints.edges x true do
    if let some f ← bound s edge.y then return some (trans edge f)
  match form x with
  | .peak u t fn => reduce s x u t fn
  | .clog a =>
    let some f ← bound s a | return none
    return some (← applyFact ``Push.cLog #[a, f.y, f.le])
  | .bin op a b =>
    let some f ← bound s a | return none
    let one lem : MetaM _ := do return some (← applyFact lem #[a, b, f.y, f.le])
    let two lem : MetaM _ := do
      let some g ← bound s b | return none
      return some (← applyFact lem #[a, b, f.y, g.y, f.le, g.le])
    match op with
    | .sub => one (if s.closed b then ``Push.sub else ``Push.sub')
    | .div => one (if s.closed b then ``Push.div else ``Push.div')
    | .pow => if s.closed b then one ``Push.pow else two ``Push.pow'
    | .add => two ``Push.add
    | .mul => two ``Push.mul
    | .mini => two ``Push.mini
    | .maxi => two ``Push.maxi
  | _ => fallback s x

partial def reduce (s : Ctx) (x : Expr) (u : Level) (t fn : Expr) :
    MetaM (Option Fact) := do
  withLocalDeclD `i t fun v => do
    let s := { s with bs := ⟨u, t, v⟩ :: s.bs, cache := ← IO.mkRef {} }
    let some f ← bound s (← s.hints.norm (mkApp fn v)) | return none
    let pf := mkApp4 (mkConst ``peak_le [u]) t fn f.y (← mkLambdaFVars #[v] f.le)
    return some ⟨⟨x, f.y, .le⟩, pf⟩
end

def run (h : Hints) (x : Expr) : MetaM (Option Fact) := do
  let .peak u t fn := form x | return none
  let some f ← reduce { hints := h, cache := ← IO.mkRef {} } x u t fn | return none
  return some { f with y := ← h.norm f.y }

end Peak

end

end Oom
end OAI.NumberTheory.HeckeWeil.Flats
