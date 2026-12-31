module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Linear
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Exact scale inequalities for the gas module

`gscale [hints]`: for K inequalities, close via order-of-magnitude arithmetic.
In particular it allows signed bounds, with absolute values and positive factors.
Cf. `kgrow` for more general reasoning; here we need no prices/budgets, but want
cheap handling of long products and good numerical bounds on logarithms.

We use linear constraints on logs as in `ugrow`, passed to its LP + propositional
backend. Signs and zero tests are propagated with Horn clauses. Only sums need
case splits: for a nonzero sum, one addend has the same sign and contributes at
least half the magnitude.

See tactic docs below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped KArith

open Ultra Ultra.Grow
variable [Zoom]

def U (x : K) := 0 ≤ x
def D (x : K) := x ≤ 0
def N (x : K) := x ≠ 0

def w (x : K) : Seq := @reprK _ x.log

local infix:50 " ≪ₛ " => Le Tolerance.exact

private def Tracks (s : Seq) (x : K) := Ev (s inferInstance = reprK x)
private theorem zero : Tracks nil 0 := reprK_zero.mono fun h => h.symm
private theorem atom (x : K) : Tracks (w x) x.log := .of_forall rfl

def Same (a b : Seq) := a ≪ₛ b ∧ b ≪ₛ a

section
variable {x y : K} {s t : Seq}

private theorem Tracks.add (h : Tracks s x) (g : Tracks t y) : Tracks (plus s t) (x + y) := by
  filter_upwards [h, g, reprK_add x y] with i h g e
  exact (congrArg₂ _ h g).trans e.symm

private theorem Tracks.nsmul (h : Tracks s x) (n : ℕ) : Tracks (mul n s) (n * x) := by
  filter_upwards [h, reprK_mul (n : K) x, reprK_natCast n] with i h e d
  rw [mul, h, e, d]

private theorem Tracks.iff (h : Tracks s x) (g : Tracks t y) : s ≪ₛ t ↔ x ≤ y := by
  change Ev (s inferInstance ≤ t inferInstance) ↔ _
  rw [← reprK_le]
  exact Filter.eventually_congr <| (h.and g).mono fun p => by rw [p.1, p.2]

private theorem same (h : Tracks s x) (g : Tracks t y) (e : x = y) : Same s t :=
  ⟨(h.iff g).mpr e.le, (g.iff h).mpr e.ge⟩
end

/-! ## Rules -/

variable (x y z : K)

lemma clash : N x → U x → D x → False := fun h a b => h (le_antisymm b a)

def Smaller := N x → N y ∧ w x ≪ₛ w y
def Prior := (U x → U y ∧ Smaller x y) ∧ (D y → D x ∧ Smaller y x)
def Magn := (N x → N y) ∧ (N y → N x) ∧ Same (w x) (w y)

variable {x y} in
private lemma smaller (h : |x| ≤ |y|) : Smaller x y :=
  fun p => ⟨abs_pos.mp ((abs_pos.mpr p).trans_le h), ((atom x).iff (atom y)).mpr <| by
    simpa only [K.log_abs] using K.log_le_log (abs_pos.mpr p) h⟩

lemma prior (h : x ≤ y) : Prior x y :=
  ⟨fun p => ⟨le_trans p h, smaller <| (abs_of_nonneg p).le.trans (h.trans (le_abs_self _))⟩,
   fun p => ⟨h.trans p, smaller <| (abs_of_nonpos p).le.trans ((neg_le_neg h).trans (neg_le_abs _))⟩⟩

variable {x y} in
private lemma smaller' (h : |x| < |y|) : N y ∧ (N x → ¬ w y ≪ₛ w x) :=
  ⟨abs_pos.mp ((abs_nonneg _).trans_lt h),
   fun p => (not_congr ((atom y).iff (atom x))).mpr (not_le.mpr <| by
    simpa only [K.log_abs] using K.log_lt_log (abs_pos.mpr p) h)⟩

lemma strict (h : x < y) : Prior x y ∧ (U x → N y ∧ (N x → ¬ w y ≪ₛ w x)) ∧
    (D y → N x ∧ (N y → ¬ w x ≪ₛ w y)) := by
  refine ⟨prior _ _ h.le, ?_, ?_⟩ <;> intro p <;> apply smaller'
  · exact (abs_of_nonneg p).le.trans_lt (h.trans_le (le_abs_self _))
  · exact (abs_of_nonpos p).le.trans_lt ((neg_lt_neg h).trans_le (neg_le_abs _))

variable {x y} in
private lemma magn (h : |x| = |y|) : Magn x y :=
  ⟨fun p => (smaller h.le p).1, fun p => (smaller h.ge p).1,
   same (atom _) (atom _) <| by rw [← K.log_abs, h, K.log_abs]⟩

lemma equal (h : x = y) : Prior x y ∧ Prior y x ∧ Magn x y :=
  ⟨prior _ _ h.le, prior _ _ h.ge, magn (congrArg _ h)⟩

lemma absRule (h : |x| = y) : U y ∧ Magn x y := by
  subst y
  exact ⟨abs_nonneg _, magn (abs_abs _).symm⟩

lemma negRule (h : -x = y) : Magn x y ∧ (U x → D y) ∧ (D x → U y) ∧ (D y → U x) ∧ (U y → D x) := by
  subst y
  exact ⟨magn (abs_neg _).symm, neg_nonpos.mpr, neg_nonneg.mpr, neg_nonpos.mp, neg_nonneg.mp⟩

def Copy := (U x → U y) ∧ (D x → D y)
def Flip := (U x → D y) ∧ (D x → U y)

lemma invRule (h : x⁻¹ = y) :
    (N x → N y) ∧ (N y → N x) ∧ Copy x y ∧ Copy y x ∧ Same nil (plus (w x) (w y)) := by
  subst y
  exact ⟨inv_ne_zero, mt inv_eq_zero.mpr,
    ⟨inv_nonneg.mpr, inv_nonpos.mpr⟩, ⟨inv_nonneg.mp, inv_nonpos.mp⟩,
    same zero ((atom _).add (atom _)) (by rw [K.log_inv, add_neg_cancel])⟩

def Orient :=
  (U x → Copy y z ∧ (N x → Copy z y)) ∧
  (D x → Flip y z ∧ (N x → Flip z y))

private lemma orient (h : x * y = z) : Orient x y z := by
  subst z
  constructor
  · intro p
    refine ⟨⟨mul_nonneg p, mul_nonpos_of_nonneg_of_nonpos p⟩, fun q => ?_⟩
    have t := le_iff_lt_or_eq.mp p |>.resolve_right (Ne.symm q)
    exact ⟨(mul_nonneg_iff_of_pos_left t).mp, fun hy =>
      (mul_le_mul_iff_right₀ t).mp (by rw [mul_zero]; exact hy)⟩
  · intro p
    refine ⟨⟨mul_nonpos_of_nonpos_of_nonneg p, mul_nonneg_of_nonpos_of_nonpos p⟩, fun q => ?_⟩
    have t := le_iff_lt_or_eq.mp p |>.resolve_right q
    exact ⟨fun hy => (mul_le_mul_left_of_neg t).mp (by rw [mul_zero]; exact hy),
      fun hy => (mul_le_mul_left_of_neg t).mp (by rw [mul_zero]; exact hy)⟩

def Product :=
  (N z → N x ∧ N y) ∧
  (N x → N y → N z ∧ Same (w z) (plus (w x) (w y))) ∧
  Orient x y z ∧ Orient y x z

lemma prodRule (h : x * y = z) : Product x y z := by
  subst z
  exact ⟨mul_ne_zero_iff.mp,
    fun p q => ⟨mul_ne_zero p q, same (atom _) ((atom _).add (atom _)) (K.log_mul p q)⟩,
    orient _ _ _ rfl, orient _ _ _ (mul_comm ..)⟩

lemma powRule (n : ℕ) (h : x ^ n = y) (hn : Nat.ble 1 n = true) :
    (N x → N y) ∧ (N y → N x) ∧ (U x → U y) ∧ Same (w y) (mul n (w x)) := by
  have hn : 0 < n := Nat.le_of_ble_eq_true hn
  subst y
  exact ⟨pow_ne_zero n, (pow_ne_zero_iff hn.ne').mp, (pow_nonneg · _),
    same (atom _) ((atom _).nsmul n) (K.log_pow _ _)⟩

lemma evenRule (n : ℕ) (h : x ^ n = y) (hn : Nat.beq (n%2) 0 = true) : U y := by
  subst y
  exact (Nat.even_iff.mpr (Nat.eq_of_beq_eq_true hn)).pow_nonneg _

lemma sqrtRule (h : x.sqrt = y) : U y ∧ (U x → Product y y x) := by
  subst y
  exact ⟨K.sqrt_nonneg _, fun p => prodRule _ _ _ (by rw [← sq, K.sq_sqrt p])⟩

abbrev two : K := 2

def Chief := N x ∧ Copy y x ∧ w y ≪ₛ plus (w two) (w x)

variable {x y z} in
private lemma chief (h : x + y = z) (g : |y| ≤ |x|) (p : N z) : Chief x z := by
  have h₁ := abs_le.mp g
  have h₂ : |z| ≤ |2 * x| := by
    rw [abs_mul, abs_of_nonneg (by karith : (0 : K) ≤ 2), ← h]
    exact (abs_add_le x y).trans (by karith [g])
  have n := smaller h₂ p
  obtain ⟨nt, nx⟩ := mul_ne_zero_iff.mp n.1
  refine ⟨nx, ?_, ((atom _).iff ((atom _).add (atom _))).mpr ?_⟩
  · unfold Copy U D
    constructor
    · intro hz
      have g' : 0 < z := hz.lt_of_ne (Ne.symm p)
      by_contra! hx
      rw [abs_of_neg hx] at h₁
      karith [g', h, h₁]
    · intro hz
      have g' : z < 0 := hz.lt_of_ne p
      by_contra! hx
      rw [abs_of_pos hx] at h₁
      karith [g', h, h₁]
  · rw [← K.log_mul nt nx]
    exact ((atom _).iff (atom _)).mp n.2

def Part :=
  (U y → Prior x z) ∧ (D y → Prior z x)
def Total :=
  Part x y z ∧ Part y x z ∧ (N z → Chief x z ∨ Chief y z)

lemma addRule (h : x + y = z) : Total x y z := by
  refine ⟨?_, ?_, fun p => (le_total _ _).imp (fun g => chief h g p)
      (fun g => chief ((add_comm ..).trans h) g p)⟩
  all_goals constructor <;> (first | unfold U | unfold D) <;> intro he <;> apply prior <;> karith [h, he]

/-! ## Literal constraints -/

lemma twoPos : ¬ w two ≪ₛ nil :=
  fun h => by
    have h := ((atom _).iff zero).mp h
    rw [← K.log_one] at h
    exact (K.log_lt_log (by karith) (by unfold two; karith)).not_ge h

lemma zeroRule (h : x = 0) : U x ∧ D x :=
  ⟨h.ge, h.le⟩

lemma oneRule (h : x = 1) : U x ∧ N x ∧ Same nil (w x) := by
  subst x
  exact ⟨zero_le_one, one_ne_zero, same zero (atom _) K.log_one.symm⟩

def five : K := 5

lemma literal (m q a b c : ℕ) (h : x = m) (p : Nat.ble 1 m = true)
    (l : Nat.ble (2^a * 5^b) (m^q) = true)
    (u : Nat.ble (m^q) (2^c * 5^b) = true) :
    U x ∧ N x ∧
      plus (mul a (w two)) (mul b (w five)) ≪ₛ mul q (w x) ∧
      mul q (w x) ≪ₛ plus (mul c (w two)) (mul b (w five)) := by
  subst x
  have eq (n : ℕ) :
      K.log (2^n * 5^b) = n * K.log 2 + b * K.log 5 := by
    rw [K.log_mul (by positivity) (by positivity), K.log_pow, K.log_pow]
  have t n := ((atom (2 : K)).nsmul n).add ((atom (5 : K)).nsmul b)
  have r := (atom (m : K)).nsmul q
  have p := Nat.le_of_ble_eq_true p
  have l := Nat.le_of_ble_eq_true l
  have u := Nat.le_of_ble_eq_true u
  have p' : 0 < (m : K) := Nat.cast_pos.mpr p
  refine ⟨p'.le, p'.ne', ((t _).iff r).mpr ?_, (r.iff (t _)).mpr ?_⟩ <;>
    rw [← eq, ← K.log_pow]
  · exact K.log_le_log (by positivity) (by exact_mod_cast l)
  · exact K.log_le_log (by positivity) (by exact_mod_cast u)

/-! ## Reification helpers -/

namespace Op
abbrev zeroK : K := 0
abbrev oneK : K := 1
abbrev lit (n : ℕ) : K := n
abbrev add := x+y
abbrev sub := x-y
abbrev neg := -x
abbrev mul := x*y
abbrev div := x/y
abbrev inv := x⁻¹
abbrev pow (n : ℕ) := x^n
abbrev mag := |x|
abbrev dec (m : ℕ) (t : Bool) (n : ℕ) : K := OfScientific.ofScientific m t n
abbrev eqK := x = y
abbrev leK := x ≤ y
abbrev ltK := x < y

lemma subEq : x + neg y = sub x y := (sub_eq_add_neg ..).symm
lemma divEq : x * inv y = div x y := (div_eq_mul_inv ..).symm
lemma refl : x = x := rfl
lemma powZero : pow x 0 = 1 := pow_zero _
lemma posDec (m n : ℕ) : dec m false n = ((m*10^n : ℕ) : K) := by
  rw [dec, NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
  norm_cast

lemma negDec (m n : ℕ) : lit m * inv (lit (10^n)) = dec m true n := by
  rw [dec, NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat, div_eq_mul_inv]

omit [Zoom] in
lemma tt : true = true := rfl

lemma ltBack : (y ≤ x → False) → x < y := lt_of_not_ge
lemma leBack : (y < x → False) → x ≤ y := le_of_not_gt

lemma litZero : lit 0 = 0 := Nat.cast_zero
lemma zeroCast (h : x = lit 0) : x = 0 := h.trans litZero

end Op

end
end

meta section

open Lean Meta Ultra Ultra.Grow

structure Book where
  raw : Std.HashMap Expr Expr := {}
  atoms : Array Expr := #[]
  registered : Std.HashSet Expr := {}
  rules : Array Rule := #[]

abbrev Build := StateRefT Book MetaM
class Scope where
  zoom : Expr

section
variable [Scope]

def callK (n : Name) (args : Array Expr := #[]) : Expr :=
  mkAppN (mkApp (mkConst n) Scope.zoom) args

def refl (x : Expr) := callK ``Op.refl #[x]
def ttPf := mkConst ``Op.tt

-- Export positive rules; inline groupings like `Prior`.

partial def expand (env : Environment) (e : Expr) : Expr :=
  let n := e.getAppFn.constName?.getD .anonymous
  if [``Prior, ``Smaller, ``Magn, ``Same, ``Copy, ``Flip, ``Orient,
     ``Product, ``Chief, ``Part, ``Total].contains n then
    if let some v := (env.find? n).bind (·.value?) then
      expand env (mkAppN v e.getAppArgs).headBeta
    else e
  else if n == ``And || n == ``Or then
    mkAppN e.getAppFn (e.getAppArgs.map (expand env))
  else if e.isForall then
    e.updateForallE! e.bindingDomain! (expand env e.bindingBody!)
  else e

def push (n : Name) (args : Array Expr) : Build Unit := do
  let e := callK n args
  let type := (← getConstInfo n).type
  let argv := e.getAppArgs
  let body := argv.foldl (fun t _ => t.bindingBody!) type
  let target := expand (← getEnv) (body.instantiateRev argv)
  modify fun s => { s with rules := s.rules.push { type := target, proof := e } }

def note (x : Expr) (act : Build Unit) : Build Expr := do
  unless (← get).registered.contains x do
    modify fun s => { s with registered := s.registered.insert x }
    push ``clash #[x]
    act
  return x

def fresh (x : Expr) : Build Expr := do
  unless ← isDefEq (callK ``K #[]) (← inferType x) do throwError "expected K in {x}"
  for y in (← get).atoms do
    if ← isDefEq x y then return y
  modify fun s => { s with atoms := s.atoms.push x }
  note x (pure ())

-- Approximate the integer's log after factoring off powers of 5;
-- enclose remaining factor to 1/q in log base two.

def numeral (x : Expr) (m : Nat) (e : Expr) (k : Nat) : Build Expr :=
  note x do
    if m == 0 then
      push ``zeroRule #[x, callK ``Op.zeroCast #[x, e]]
    else
      if m.log2 > 4000 then throwError "gscale: numeral too large"
      let q := min 32 (4000 / (m.log2 + 1)) |>.max 1
      let r := (m / 5^k)^q
      let a := r.log2
      let c := if 2^a == r then a else a+1
      push ``literal #[x, mkRawNatLit m, mkRawNatLit q, mkRawNatLit a, mkRawNatLit (k*q),
        mkRawNatLit c, e, ttPf, ttPf, ttPf]

def fives (n : Nat) : Nat := Id.run do
  let mut q := n
  let mut k := 0
  for _ in [:2000] do
    if q == 0 || q % 5 != 0 then break
    k := k+1
    q := q/5
  return k

def lit (n : Nat) : Build Expr :=
  let x := callK ``Op.lit #[mkRawNatLit n]
  numeral x n (refl x) (fives n)

def unary (op lem : Name) (x : Expr) : Build Expr :=
  let y := callK op #[x]
  note y (push lem #[x, y, refl y])

def binary (op lem : Name) (x y : Expr) : Build Expr :=
  let z := callK op #[x, y]
  note z (push lem #[x, y, z, refl z])

def decimal (m : Nat) (b : Bool) (n : Nat) : Build Expr := do
  if n > 1000 then throwError "gscale: decimal exponent too large"
  let x := callK ``Op.dec #[mkRawNatLit m, toExpr b, mkRawNatLit n]
  let lemmaArgs := #[mkRawNatLit m, mkRawNatLit n]
  if b then
    note x do
      push ``prodRule #[← lit m, ← unary ``Op.inv ``invRule (← lit (10^n)), x,
        callK ``Op.negDec lemmaArgs]
  else numeral x (m*10^n) (callK ``Op.posDec lemmaArgs) (fives (m*10^n))

def power (x : Expr) (n : Nat) : Build Expr :=
  let a := mkRawNatLit n
  let y := callK ``Op.pow #[x, a]
  note y do
    if n == 0 then push ``oneRule #[y, callK ``Op.powZero #[x]]
    else
      push ``powRule #[x, y, a, refl y, ttPf]
      if n%2 == 0 then push ``evenRule #[x, y, a, refl y, ttPf]

def number (e : Expr) := e.rawNatLit? <|> e.nat?

-- Rebuild the arithmetic expression in standardized spelling.
-- Check defeq against original propositions before using proofs.

partial def parse (x : Expr) : Build Expr := withIncRecDepth do
  checkSystem "gscale"
  if let some y := (← get).raw[x]? then return y
  let y ← step x.headBeta.consumeMData
  modify fun s => { s with raw := s.raw.insert x y }
  return y
where
  step (x : Expr) : Build Expr := do
    match_expr x with
    | HAdd.hAdd _ _ _ _ a b => binary ``Op.add ``addRule (← parse a) (← parse b)
    | HMul.hMul _ _ _ _ a b => binary ``Op.mul ``prodRule (← parse a) (← parse b)
    | Neg.neg _ _ a => unary ``Op.neg ``negRule (← parse a)
    | Inv.inv _ _ a => unary ``Op.inv ``invRule (← parse a)
    | abs _ _ _ a => unary ``Op.mag ``absRule (← parse a)
    | K.sqrt _ a => unary ``K.sqrt ``sqrtRule (← parse a)
    | HSub.hSub _ _ _ _ a b =>
      let a ← parse a
      let b ← parse b
      let z := callK ``Op.sub #[a, b]
      note z do
        push ``addRule #[a, ← unary ``Op.neg ``negRule b, z, callK ``Op.subEq #[a, b]]
    | HDiv.hDiv _ _ _ _ a b =>
      let a ← parse a
      let b ← parse b
      let z := callK ``Op.div #[a, b]
      note z do
        push ``prodRule #[a, ← unary ``Op.inv ``invRule b, z, callK ``Op.divEq #[a, b]]
    | HPow.hPow _ _ _ _ a b =>
      if let some n := number b then power (← parse a) n else fresh x
    | OfNat.ofNat _ n _ =>
      match number n with
      | some 0 =>
        let z := callK ``Op.zeroK #[]
        note z (push ``zeroRule #[z, refl z])
      | some 1 =>
        let z := callK ``Op.oneK #[]
        note z (push ``oneRule #[z, refl z])
      | some n => lit n
      | _ => fresh x
    | OfScientific.ofScientific _ _ m b n =>
      if let (some i, some j) := (number m, number n) then decimal i (b.isConstOf ``Bool.true) j
      else fresh x
    | _ =>
      if x.getAppFn.isConst then
        if let some y ← withReducible (unfoldDefinition? x) then return ← parse y
      fresh x

def consistent (t : Expr) (name : Name) (x y : Expr) : Build Unit := do
  unless ← withTransparency .default (isDefEq t (callK name #[x, y])) do
    throwError "not K or unsupported syntax: {t}"

def readCmp (t : Expr) : Build (Bool × Expr × Expr) := do
  if let some (_, a, b) := t.lt? then
    let x ← parse a
    let y ← parse b
    consistent t ``Op.ltK x y
    return (true, x, y)
  if let some (_, a, b) := t.le? then
    let x ← parse a
    let y ← parse b
    consistent t ``Op.leK x y
    return (false, x, y)
  throwError "expected K inequality: {t}"

def input (s : Bool) (x y h : Expr) : Build Unit :=
  push (if s then ``strict else ``prior) #[x, y, h]

partial def hint (t h : Expr) : Build Unit := withIncRecDepth do
  checkSystem "gscale"
  let t := t.headBeta.consumeMData
  if let some (_, a, b) := t.eq? then
    let x ← parse a
    let y ← parse b
    consistent t ``Op.eqK x y
    push ``equal #[x, y, h]
  else if t.lt?.isSome || t.le?.isSome then
    let (s, x, y) ← readCmp t
    input s x y h
  else
    match_expr ← withTransparency .default (whnf t) with
    | And a b =>
      hint a (.proj ``And 0 h)
      hint b (.proj ``And 1 h)
    | _ => throwError "unsupported hint: {t}"

def solve (t : Expr) (hints : Array Expr) : Build Expr := do
  push ``twoPos #[]
  let f := callK ``five #[]
  discard <| numeral f 5 (refl f) 0
  for h in hints do
    hint (← instantiateMVars (← inferType h)) h
  let (s, x, y) ← readCmp t
  let a := mkFVar (← mkFreshFVarId)
  input (!s) y x a
  let cmp : Compare := fun t u =>
    if t == u then some (mkApp (mkConst ``Tolerance.sub_self) t) else none
  let p ← Grow.solve cmp (← get).rules
  let dom := callK (if s then ``Op.leK else ``Op.ltK) #[y, x]
  return callK (if s then ``Op.ltBack else ``Op.leBack) #[x, y,
    mkLambda `h .default dom (p.abstract #[a])]

end

open Lean.Elab Tactic

/-- Multiplicative scale solver (K, exact). Give explicit hypotheses as for
`karith`. Goals `<`, `≤`; hints these or `=`, or conjunctions.
Supports products/quotients, abs, nat powers, sqrt. For sums uses
the sign interaction of summands and that one summand accounts for
at least half of a nonzero sum; not e.g. cancellation or distribution.
Incomplete. Literal magnitudes: powers/products of 2 and 5 exact, others
roughly 2–3% loss for ordinary naturals; log base 2 of 5 between
2.3125 and 2.34375. Use ordinary syntax and instances, avoid metavariables
or large expressions. -/
scoped syntax "gscale" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| gscale $[[$hs,*]]?) =>
  closeMainGoalUsing `gscale fun goal _ => do
    let hyps ← (hs.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
    let t := (← instantiateMVars goal).headBeta.consumeMData
    let _sc : Scope := ⟨← synthInstance (mkConst ``Zoom)⟩
    withNewMCtxDepth <| withImplicit do
      let p ← (solve t (← hyps.mapM instantiateMVars)).run' {}
      unless (← getPostponed).isEmpty do throwError "unsolved universe constraint"
      instantiateMVars p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GScale
