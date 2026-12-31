module

public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase

/-!
# Exponential arithmetic

Reification of expressions in Col powers and real exponentials / norms,
on top of the backend for comparing exponents
(`SeparatedParameters.Separated`). Used by the tactic `tfast` below.

We reify to a closed code with a denotation (`val`; parametrized by
the parameters and/or scale), definitionally equal to the
expression we started with. Its data support comparison by
reduction on supported expressions: the computed comparisons are
valid at every `Separated` parameter point. In particular, we can
handle expressions not depending on the parameters by specializing
to some fixed such point.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters
open AsymptoticField.StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TFast

open AsymptoticField
open Separate

/-- Codes for natural number expressions (powers). -/
structure Count where
  val : Params → ℕ
  code : Code
  eq : ∀ e, code.val e = val e

def Count.K (q : ℚ) : Count := ⟨fun p => p.K q, .B q, fun _ => rfl⟩

namespace Count

def nat (n : ℕ) : Count :=
  ⟨fun _ => n, Code.nat n, fun _ => rfl⟩

def add (x y : Count) : Count where
  val e := x.val e + y.val e
  code := Code.add x.code y.code
  eq _ := by simp only [Code.add, x.eq, y.eq, Nat.cast_add]

def mul (x y : Count) : Count where
  val e := x.val e * y.val e
  code := Code.mul x.code y.code
  eq _ := by simp only [Code.mul, x.eq, y.eq, Nat.cast_mul]

end Count

/-! ## Real exponential arithmetic -/

def eval (e : Params) : Option Code → ℝ
  | none => 0
  | some q => Real.exp (q.val e)

/--
We maintain a coefficient, either none (stands for zero)
or some exponent code (for an exponential). As `max` etc. need
comparisons, the coefficient is allowed to depend on the
environment. On supported expressions we expect it to reduce to an Option
constructor applied to closed arguments, even in a variable environment.
-/
structure Term where
  val : Params → Scale → ℝ
  coeff : Params → Option Code
  eq : ∀ e [Separated e] s, val e s = eval e (coeff e)

namespace Term

def copy (x : Term) (v : Params → Scale → ℝ) (h : ∀ e s, v e s = x.val e s) : Term :=
  ⟨v, x.coeff, fun e _ s => (h e s).trans (x.eq e s)⟩

def zero : Term where
  val _ _ := 0
  coeff _ := none
  eq _ _ _ := rfl

def exp (q : Code) : Term where
  val e _ := Real.exp (q.val e)
  coeff _ := some q
  eq _ _ _ := rfl

def one : Term where
  val _ _ := 1
  coeff _ := some .zero
  eq _ _ _ := Real.exp_zero.symm

def mul (x y : Term) : Term where
  val e s := x.val e s * y.val e s
  coeff e := match x.coeff e, y.coeff e with
    | some a, some b => some (Code.add a b)
    | _, _ => none
  eq e _ _ := by
    rw [x.eq, y.eq]
    cases x.coeff e <;> cases y.coeff e
    · exact zero_mul _
    · exact zero_mul _
    · exact mul_zero _
    · exact (Real.exp_add ..).symm

def inv (x : Term) : Term where
  val e s := (x.val e s)⁻¹
  coeff e := (x.coeff e).map Code.neg
  eq e _ _ := by
    rw [x.eq]
    cases x.coeff e
    · exact inv_zero
    · exact (Real.exp_neg ..).symm

def div (x y : Term) : Term :=
  (x.mul y.inv).copy (fun e s => x.val e s / y.val e s) fun _ _ => div_eq_mul_inv ..

def rpow (x : Term) (q : Code) : Term where
  val e s := x.val e s ^ q.val e
  coeff e := match x.coeff e with
    | some a => some (Code.mul a q)
    | none => bif q.cmp .zero e == .eq then some .zero else none
  eq e _ _ := by
    rw [x.eq]
    cases x.coeff e with
    | some _ => exact (Real.exp_mul ..).symm
    | none =>
      have h : Rel (q.cmp .zero e) (q.val e) 0 := q.rel .zero _
      change (0 : ℝ) ^ _ = eval e (bif q.cmp .zero e == .eq then some .zero else none)
      generalize q.cmp .zero e = o at h ⊢
      cases o
      · exact Real.zero_rpow (ne_of_lt h)
      · rw [show _ = _ from h, Real.rpow_zero]; exact Real.exp_zero.symm
      · exact Real.zero_rpow (ne_of_gt h)

def pow (x : Term) (n : Count) : Term :=
  (x.rpow n.code).copy (fun e s => x.val e s ^ n.val e)
    fun _ _ => by simp [rpow, n.eq]

def zpow (x : Term) (z : ℤ) : Term :=
  (x.rpow (Code.int z)).copy (fun e s => x.val e s ^ z)
    fun _ _ => (Real.rpow_intCast ..).symm

def sqrt (x : Term) : Term :=
  (x.rpow (.div .one (.nat 2))).copy (fun e s => Real.sqrt (x.val e s))
    fun _ _ => Real.sqrt_eq_rpow ..

def cmp (x y : Term) (p : Params) : Ordering :=
  match x.coeff p, y.coeff p with
  | some a, some b => a.cmp b p
  | none, none => .eq
  | none, _ => .lt
  | _, none => .gt

lemma rel (x y : Term) (p : Params) [Separated p] (s : Scale) :
    Rel (x.cmp y p) (x.val p s) (y.val p s) := by
  rw [x.eq, y.eq, cmp]
  cases x.coeff p <;> cases y.coeff p
  · exact rfl
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · rename_i a b
    have h := a.rel b p
    change Rel (a.cmp b p) _ _
    generalize a.cmp b p = o at *
    cases o
    · exact Real.exp_lt_exp.mpr h
    · exact congrArg Real.exp h
    · exact Real.exp_lt_exp.mpr h

lemma valid (p : Params) [Separated p] (s : Scale) (t : Test) (x y : Term) :
    t.check (x.cmp y p) → t.rel (x.val p s) (y.val p s) :=
  t.valid (x.rel y p s)

def max (x y : Term) : Term where
  val p s := Max.max (x.val p s) (y.val p s)
  coeff p := bif x.cmp y p == .gt then x.coeff p else y.coeff p
  eq p _ s := by
    have h := x.rel y p s
    generalize x.cmp y p = o at *
    cases o
    · exact (max_eq_right (le_of_lt h)).trans (y.eq p s)
    · exact (max_eq_right (le_of_eq h)).trans (y.eq p s)
    · exact (max_eq_left (le_of_lt h)).trans (x.eq p s)

def min (x y : Term) : Term where
  val p s := Min.min (x.val p s) (y.val p s)
  coeff p := bif x.cmp y p == .gt then y.coeff p else x.coeff p
  eq p _ s := by
    have h := x.rel y p s
    generalize x.cmp y p = o at *
    cases o
    · exact (min_eq_left (le_of_lt h)).trans (x.eq p s)
    · exact (min_eq_left (le_of_eq h)).trans (x.eq p s)
    · exact (min_eq_right (le_of_lt h)).trans (y.eq p s)

end Term

/-! ## Colombeau arithmetic
We track the norm and whether the result is an exact power (or zero).
This allows some extra constants like log N in norm comparisons,
without needing lower-order arithmetic. -/

def Exact [Scale] (a : 𝓡) : Prop := a = 0 ∨ ∃ x, a = cpowN x

namespace Exact

variable [Scale] {a b : 𝓡}

theorem one : Exact 1 := .inr ⟨0, cpowN_zero.symm⟩

theorem mul (ha : Exact a) (hb : Exact b) : Exact (a * b) := by
  rcases ha with rfl | ⟨x, rfl⟩
  · exact .inl (zero_mul _)
  rcases hb with rfl | ⟨y, rfl⟩
  · exact .inl (mul_zero _)
  · exact .inr ⟨x + y, (cpowN_add ..).symm⟩

theorem inv (ha : Exact a) : Exact a⁻¹ := by
  rcases ha with rfl | ⟨x, rfl⟩
  · exact .inl inv_zero
  · exact .inr ⟨-x, (cpowN_neg ..).symm⟩

theorem pow (ha : Exact a) (n : ℕ) : Exact (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem zpow (ha : Exact a) (z : ℤ) : Exact (a ^ z) := by
  cases z with
  | ofNat n => exact ha.pow n
  | negSucc n => exact (ha.pow n.succ).inv

theorem inj (ha : Exact a) (hb : Exact b) (h : ‖a‖ = ‖b‖) : a = b := by
  rcases ha with rfl | ⟨x, rfl⟩
  · exact (norm_eq_zero.mp (h.symm.trans norm_zero)).symm
  rcases hb with rfl | ⟨y, rfl⟩
  · exact norm_eq_zero.mp (h.trans norm_zero)
  rw [norm_cpowN, norm_cpowN, Real.exp_eq_exp] at h
  rw [h]

end Exact

/-- Codes for nonnegative elements of Col. `mag` computes the norm;
`exactFlag` certifies membership in `Exact`, a set on which the norm
is injective. -/
structure ColCode where
  val : Params → [Scale] → 𝓡
  mag : Term
  exactFlag : Bool
  nonneg : ∀ e [Scale], 0 ≤ val e
  eq : ∀ e [s : Scale], ‖val e‖ = mag.val e s
  isExact : exactFlag → ∀ e [Scale], Exact (val e)

namespace ColCode

def normCode (x : ColCode) : Term :=
  x.mag.copy (fun e s => ‖@val x e s‖) fun e _ => x.eq e

def zero : ColCode where
  val _ := 0
  mag := .zero
  exactFlag := true
  nonneg _ := le_rfl
  eq _ := norm_zero
  isExact _ _ := .inl rfl

def one : ColCode where
  val _ := 1
  mag := .one
  exactFlag := true
  nonneg _ := zero_le_one
  eq _ := norm_one
  isExact _ _ := .one

def nat (n : ℕ) : ColCode where
  val _ := n
  mag := bif n == 0 then .zero else .one
  exactFlag := false
  nonneg _ := Nat.cast_nonneg n
  eq _ := by
    intro s
    cases h : n == 0
    · exact norm_natCast_col (by simpa using h)
    · rw [eq_of_beq h, Nat.cast_zero]
      exact norm_zero
  isExact := by simp

def exp (q : Code) : ColCode where
  val p := cpowN (q.val p)
  mag := .exp q
  exactFlag := true
  nonneg _ := by exact (cpowN_pos _).le
  eq _ := by exact norm_cpowN _
  isExact _ _ := .inr ⟨_, rfl⟩

def log : ColCode where
  val _ := clogN
  mag := .one
  exactFlag := false
  nonneg _ := by exact clogN_pos.le
  eq _ := by exact norm_clogN
  isExact := by simp

def mul (x y : ColCode) : ColCode where
  val p := x.val p * y.val p
  mag := x.mag.mul y.mag
  exactFlag := x.exactFlag && y.exactFlag
  nonneg p := mul_nonneg (x.nonneg p) (y.nonneg p)
  eq _ := by intro s; rw [norm_mul, x.eq, y.eq]; rfl
  isExact h p := by
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    exact (x.isExact hx p).mul (y.isExact hy p)

def inv (x : ColCode) : ColCode where
  val p := (x.val p)⁻¹
  mag := x.mag.inv
  exactFlag := x.exactFlag
  nonneg p := inv_nonneg.mpr (x.nonneg p)
  eq _ := by intro s; rw [norm_inv, x.eq]; rfl
  isExact h p := (x.isExact h p).inv

def div (x y : ColCode) : ColCode where
  val p := x.val p / y.val p
  mag := x.mag.div y.mag
  exactFlag := x.exactFlag && y.exactFlag
  nonneg p := div_nonneg (x.nonneg p) (y.nonneg p)
  eq _ := by intro s; rw [norm_div, x.eq, y.eq]; rfl
  isExact h p := by
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    intro s
    rw [div_eq_mul_inv]
    exact (x.isExact hx p).mul (y.isExact hy p).inv

def pow (x : ColCode) (n : Count) : ColCode where
  val p := x.val p ^ n.val p
  mag := x.mag.pow n
  exactFlag := x.exactFlag
  nonneg p := pow_nonneg (x.nonneg p) _
  eq _ := by intro s; rw [norm_pow, x.eq]; rfl
  isExact h p := (x.isExact h p).pow _

def zpow (x : ColCode) (z : ℤ) : ColCode where
  val p := x.val p ^ z
  mag := x.mag.zpow z
  exactFlag := x.exactFlag
  nonneg p := zpow_nonneg (x.nonneg p) _
  eq _ := by intro s; rw [norm_zpow, x.eq]; rfl
  isExact h p := (x.isExact h p).zpow z

private lemma monoNorm [Scale] : MonotoneOn norm (Set.Ici (0 : 𝓡)) :=
  fun _ hx _ _ h => AsymptoticField.norm_mono hx h

private lemma exact_choice (x y : ColCode) (h : (x.exactFlag && y.exactFlag)) (p : Params)
    [Scale] {a : 𝓡} (e : a = x.val p ∨ a = y.val p) : Exact a := by
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
  rcases e with rfl | rfl
  · exact x.isExact hx p
  · exact y.isExact hy p

def max (x y : ColCode) : ColCode where
  val p := Max.max (x.val p) (y.val p)
  mag := x.mag.max y.mag
  exactFlag := x.exactFlag && y.exactFlag
  nonneg p := (x.nonneg p).trans (le_max_left ..)
  eq p := by
    intro s
    rw [monoNorm.map_max (x.nonneg p) (y.nonneg p), x.eq, y.eq]
    rfl
  isExact h p := by intro s; exact exact_choice x y h p (max_choice ..)

def min (x y : ColCode) : ColCode where
  val p := Min.min (x.val p) (y.val p)
  mag := x.mag.min y.mag
  exactFlag := x.exactFlag && y.exactFlag
  nonneg p := le_min (x.nonneg p) (y.nonneg p)
  eq p := by
    intro s
    rw [monoNorm.map_min (x.nonneg p) (y.nonneg p), x.eq, y.eq]
    rfl
  isExact h p := by intro s; exact exact_choice x y h p (min_choice ..)

-- If norms compare equal we can only conclude if both exact (or zero).
def check (t : Test) (x y : ColCode) (p : Params) : Bool :=
  let o := x.mag.cmp y.mag p
  t.check o &&
    (o != .eq || x.exactFlag && y.exactFlag || (x.mag.coeff p).isNone)

theorem valid (p : Params) [Separated p] [s : Scale] (t : Test) (x y : ColCode)
    (hc : check t x y p) : t.rel (x.val p) (y.val p) := by
  rw [check] at hc
  obtain ⟨ht, hv⟩ := Bool.and_eq_true_iff.mp hc
  refine t.valid ?_ ht
  have h := x.mag.rel y.mag p s
  rw [← x.eq, ← y.eq] at h
  generalize x.mag.cmp y.mag p = o at *
  cases o
  · exact col_lt (y.nonneg p) h
  · change ‖_‖ = ‖_‖ at h
    simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      Option.isNone_iff_eq_none] at hv
    rcases hv with ⟨hx, hy⟩ | hx
    · exact (x.isExact hx p).inj (y.isExact hy p) h
    · have hz : ‖x.val p‖ = 0 := by rw [x.eq, x.mag.eq, hx]; rfl
      exact (norm_eq_zero.mp hz).trans (norm_eq_zero.mp (h.symm.trans hz)).symm
  · exact col_lt (x.nonneg p) h

end ColCode

/-- A scale parameter to supply if not available (i.e., when
comparing real exponentials directly). -/
@[implicit_reducible] def arbitraryScale : Scale :=
  Scale.ofNat (fun i => i + 2) (by intro; omega) (fun m => by
    have h : Ev i, m ≤ i := Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop m)
    exact h.mono fun i hi => hi.trans (Nat.le_add_right ..))

end HarmonicTransfer.TFast
end

public meta section
namespace HarmonicTransfer.TFast

open AsymptoticField Lean Meta Elab Tactic
open Separate.Build

private def heads : NameSet :=
  [``Max.max, ``Min.min, ``Real.sqrt, ``Norm.norm, ``Real.exp, ``cpowN, ``clogN].foldl
    (fun s k => s.insert k) ops

private def fixed := Mode.const heads
private def symbolic := Mode.sep heads

private partial def count (m : Mode) (x : Expr) : MetaM Expr := withIncRecDepth do
  if m.symbolic && x.hasFVar then
    match_expr ← m.head x with
    | Params.K _ i => return mkApp (mkConst ``Count.K) i
    | HAdd.hAdd _ _ _ _ x y =>
      return mkApp2 (mkConst ``Count.add) (← count m x) (← count m y)
    | HMul.hMul _ _ _ _ x y =>
      return mkApp2 (mkConst ``Count.mul) (← count m x) (← count m y)
    | _ => pure ()
  return mkApp (mkConst ``Count.nat) x

private partial def build (m : Mode) (col : Bool) (x : Expr) : M Expr :=
  let ns := if col then ``ColCode else ``Term
  cached ns x <| withIncRecDepth do
    let fail {α : Type} : M α := throwError "unsupported exponential expression{indentExpr x}"
    let e ← m.head x
    let c (f : Name) := mkConst (ns ++ f)
    let binary (f : Name) (x y : Expr) :=
      return mkApp2 (c f) (← build m col x) (← build m col y)
    match_expr e with
    | OfNat.ofNat _ n _ =>
      if n.rawNatLit? == some 0 then return c `zero
      if n.rawNatLit? == some 1 then return c `one
      if !col then fail
      else return mkApp (c `nat) n
    | Nat.cast _ _ n =>
      if !col then fail else return mkApp (c `nat) n
    | HMul.hMul _ _ _ _ x y => binary `mul x y
    | HDiv.hDiv _ _ _ _ x y => binary `div x y
    | Inv.inv _ _ x => return mkApp (c `inv) (← build m col x)
    | Max.max _ _ x y => binary `max x y
    | Min.min _ _ x y => binary `min x y
    | HPow.hPow _ α _ _ x y =>
      let x ← build m col x
      if ← isDefEq α (mkConst ``Nat) then return mkApp2 (c `pow) x (← count m y)
      if ← isDefEq α (mkConst ``Int) then return mkApp2 (c `zpow) x y
      if col then fail else return mkApp2 (c `rpow) x (← reify m y)
    | _ =>
      if col then
        match_expr e with
        | cpowN _ q => return mkApp (c `exp) (← reify m q)
        | clogN _ => return c `log
        | _ => fail
      else
        match_expr e with
        | Real.exp q => return mkApp (c `exp) (← reify m q)
        | Real.sqrt x => return mkApp (c `sqrt) (← build m col x)
        | Norm.norm _ _ x => return mkApp (mkConst ``ColCode.normCode) (← build m true x)
        | _ => fail

/-- Reify a constant real exponential or norm expression as a `Term`.
Untyped; caller must check generated expression. -/
def reify (x : Expr) : MetaM Expr := do
  closeCode (← (build fixed false x).run' {})

def getScale : MetaM Expr := do
  if let .some s ← trySynthInstance (mkConst ``Scale) then return s
  return mkConst ``arbitraryScale

def prove (target : Expr) : MetaM Expr := withDefault do
  let target ← instantiateMVars target
  if target.hasMVar then throwError "tfast: unresolved metavariables"
  let cmp ← whnfHeadPred target fun e => return (parse? e).isNone
  let some (t, α, x, y) := parse? cmp | throwError "tfast: expected comparison"
  let codes (m : Mode) : MetaM (Name × Expr × Expr) := do
    let run (valid : Name) (f : Expr → M Expr) := StateRefT'.run' (do
      return (valid, ← closeCode (← f x), ← closeCode (← f y))) {}
    if ← isDefEq α (mkConst ``Real) then
      try run ``Term.valid (build m false)
      catch e =>
        try run ``Separate.Code.valid (Separate.Build.reify m)
        catch _ => throw e
    else run ``ColCode.valid (build m true)
  -- Prefer the mode without parameters (fixed parameter point;
  -- no need to have an instance of Separated in scope).
  let ((p, hp), valid, x', y') ←
    try pure ((mkConst ``Separate.point, mkConst ``Separate.point_separated), ← codes fixed)
    catch e =>
      let pt ← try instancePoint catch _ => throw e
      pure (pt, ← codes symbolic)
  let mut fn := mkApp2 (mkConst valid) p hp
  if valid != ``Separate.Code.valid then fn := mkApp fn (← getScale)
  Separate.Build.prove target fn t x' y'

/-- Compare constants built from powers of N in the asymptotic field
(or the real exponents and norms). Supports comparisons ≤ < ≥ > = ≠.

* A real norm expression uses `Real.exp` (of a rational exponent),
  norm of an asymptotic real expression, 0, 1, multiplication, division,
  inversion, natural/integer powers, real (rational) powers, sqrt, max, min.
* An asymptotic real expression uses `cpowN` (of a rational exponent),
  0, 1, multiplication, division, inversion, natural/integer powers,
  max, min. Also `clogN` and naturals if only comparing norms or with a
  strict power gain.
* Rational expressions in ℝ (for exponents or direct comparison) use
  numerals, decimals, + - * / and inverse.
* Also supports separated parameters: assuming
  `[p : Params] [Separated p]`, supports `p.B`, `p.S`, casts
  of `p.K`, and literal natural powers in rational expressions.
  Denominators there must simplify to monomials. On exponential
  expressions, also supports natural powers involving `p.K`
  (with +, ×). As in `separate`, avoid large polynomial expansions etc.

Use on ground comparisons (modulo scale and parameters) with modest
expressions/numbers only. Unfolds definitions. Example:
```
example [Scale] : ‖cpowN 0.14‖ ^ 2 < ‖cpowN (0.28 + 1e-40)‖ := by tfast
```
-/
elab &"tfast" : tactic =>
  closeMainGoalUsing `tfast fun target _ => prove target

end HarmonicTransfer.TFast

end

end OAI.MathematicalPhysics.NavierStokes
