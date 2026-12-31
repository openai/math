module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# A small arithmetic verifier for torus exponents

Fast fragment of slot price arithmetic needed for raw vacuum solver
estimates: compare fixed linear combinations of integer slots, including
min and max.

`tune_time` tactic. Expects an inequality on ℝ, with real numerals,
slots `(s 400 : ℝ)` etc, add/sub/neg, min/max, multiply or divide
by small numerals (including decimals). Also equality. Fixed prices,
no variables. Use on ordinary expressions with canonical instances.
Head unfolds abbreviations. A fixed denominator suffices in typical use.
See also general `price`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Tempo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

@[expose] public section

/-! ## Tags

Encode a linear combination directly as an integer evaluated at
well-separated sample slots; as long as the coefficient mass is small
enough its sign gives the true sign.
-/

def B : ℕ := 2^64

structure Tag where
  p : ℕ
  n : ℕ
  size : ℕ

def unit (k i : ℕ) : Tag := ⟨k * B^i, 0, k⟩
def neg (x : Tag) : Tag := ⟨x.n, x.p, x.size⟩
def add (x y : Tag) : Tag := ⟨x.p + y.p, x.n + y.n, x.size + y.size⟩
def sub (x y : Tag) : Tag := add x (neg y)
def good (x : Tag) : Bool := Nat.ble x.n x.p
def hi (x y : Tag) : Tag :=
  let z := bif good (sub x y) then x else y
  ⟨z.p, z.n, x.size + y.size⟩
def lo (x y : Tag) : Tag := neg (hi (neg x) (neg y))

end

public section
noncomputable section

/-! ## Lexicographic comparison -/

abbrev I := Fin 1002

def radix (i : I) : ℝ := B^i.val

def weight [Request] [Design] [Block] (i : I) : ℝ :=
  if i.val = 0 then 1 else s ((i.val - 1 : ℕ) : ℚ)

def evalW (w : I → ℝ) (x : I → ℤ) : ℝ := ∑ i, x i * w i

def mass (x : I → ℤ) : ℝ := ∑ i, |(x i : ℝ)|

structure Rapid (w : I → ℝ) : Prop where
  pos (i) : 0 < w i
  gap (i j) : i < j → B * w i ≤ w j

lemma b_one : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by decide)
lemma b_pos : 0 < (B:ℝ) := one_pos.trans_le b_one

lemma rapid_radix : Rapid radix where
  pos _ := pow_pos b_pos _
  gap i j h := by
    rw [radix, radix, ← pow_succ']
    exact pow_le_pow_right₀ b_one h

set_option exponentiation.threshold 5000 in
lemma rapid_weight [Request] [Design] [Block] : Rapid weight := by
  have valid (i : I) : Slot.Valid ((i.val - 1 : ℕ) : ℚ) := by
    refine ⟨Nat.cast_nonneg _, ?_, ?_⟩
    · exact_mod_cast (show i.val - 1 ≤ 1000 from Nat.sub_le_iff_le_add.mpr
        (Nat.le_of_lt_succ i.isLt))
    · rw [Rat.den_natCast]; decide
  have big (i : I) : B ≤ s ((i.val - 1 : ℕ) : ℚ) :=
    le_trans (show (2:ℕ)^64 ≤ 2^4096 from Nat.pow_le_pow_right (by decide) (by decide))
      ((Slot.base_step _).le.trans (s_start (valid i)))
  constructor
  · intro i; rw [weight]; split
    · exact one_pos
    · exact Nat.cast_pos.mpr (s_pos (valid i))
  · intro i j h; rw [weight, weight]
    rw [ite_eq_right (Nat.ne_zero_of_lt h)]
    split
    · rw [mul_one]; exact_mod_cast big j
    · rename_i n
      have q : i.val - 1 < j.val - 1 := by change i.val < j.val at h; omega
      have d := s_step (valid i) (valid j) (Nat.cast_lt.mpr q)
      rw [← Nat.cast_mul]
      apply Nat.cast_le.mpr
      refine le_trans ?_ ((Slot.pow_step _).le.trans d)
      refine le_trans (Nat.mul_le_mul_right _ (big i)) ?_
      rw [← pow_two]
      exact pow_le_pow_right₀ (s_pos (valid i)) (le_add_left
        (Nat.le_self_pow (by decide) 2))

lemma eval_pos {x : I → ℤ} (h : mass x < B) (j) (p : 0 < x j) (t : ∀ i, j < i → x i = 0)
    {w} (g : Rapid w) : 0 < evalW w x := by
  have each (i) :
      (if i = j then w j else 0) - |(x i : ℝ)| * (w j / B) ≤ x i * w i := by
    rcases lt_trichotomy i j with l|e|l
    · rw [ite_eq_right l.ne, zero_sub, neg_mul_eq_neg_mul]
      calc
        _ ≤ -|(x i : ℝ)| * w i := mul_le_mul_of_nonpos_left
          ((le_div_iff₀' b_pos).mpr (g.gap _ _ l)) (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le _) (g.pos _).le
    · subst i; rw [ite_eq_left rfl]
      apply le_trans (sub_le_self _ (mul_nonneg (abs_nonneg _) (div_nonneg (g.pos _).le b_pos.le)))
      exact le_mul_of_one_le_left (g.pos _).le (by exact_mod_cast (show (1:ℤ) ≤ x j by omega))
    · rw [ite_eq_right l.ne', t i l]; simp
  apply lt_of_lt_of_le _ (Finset.sum_le_sum fun i _ => each i)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ← Finset.sum_mul, sub_pos, ← mul_div_assoc, div_lt_iff₀' b_pos]
  exact mul_lt_mul_of_pos_right h (g.pos _)

lemma mass_neg (x) : mass (-x) = mass x := by simp [mass]
lemma mass_add (x y) : mass (x+y) ≤ mass x + mass y := by
  simp only [mass, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _

lemma eval_neg (w x) : evalW w (-x) = -evalW w x := by simp [evalW]
lemma eval_add (w x y) : evalW w (x+y) = evalW w x + evalW w y := by
  simp [evalW, add_mul, Finset.sum_add_distrib]

lemma sign_agree {x : I → ℤ} (h : mass x < B) {w u} (g : Rapid w) (k : Rapid u) :
    0 ≤ evalW w x ↔ 0 ≤ evalW u x := by
  by_cases p : ∀ i, x i = 0
  · simp [evalW, p]
  obtain ⟨i,n⟩ := not_forall.mp p
  let s := Finset.univ.filter fun i => x i ≠ 0
  have e : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, n⟩⟩
  let j := s.max' e
  have t (m) (l : j < m) : x m = 0 := by
    by_contra hm
    exact l.not_ge (s.le_max' m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
  rcases (show x j ≠ 0 from (Finset.mem_filter.mp (s.max'_mem e)).2).lt_or_gt with l|l
  · have neg {w} (r : Rapid w) : evalW w x < 0 := by
      rw [← neg_pos, ← eval_neg]
      refine eval_pos (by rwa [mass_neg]) j (by simpa) ?_ r
      intro m hm; simp [t m hm]
    exact iff_of_false (neg g).not_ge (neg k).not_ge
  · exact iff_of_true (eval_pos h j l t g).le (eval_pos h j l t k).le

/-! ## Verification lemmas -/

def value (t : Tag) : ℝ := t.p - (t.n : ℝ)

lemma value_neg (t) : value (neg t) = -value t := by simp [value, neg]
lemma value_add (t u) : value (add t u) = value t + value u := by
  simp [value, add]; ring
lemma good_iff (t) : good t = true ↔ 0 ≤ value t := by
  simp [good, value]

variable [Request] [Design] [Block]

def Enc (x : ℝ) (t : Tag) : Prop :=
  t.size < B → ∃ c, mass c ≤ t.size ∧ evalW weight c = x ∧ evalW radix c = value t

def Pack (k : ℕ) (x : ℝ) (t : Tag) : Prop := Enc (k*x) t

variable {x y : ℝ} {t u : Tag}

lemma sound (h : Enc x t) (l : t.size < B) : good t = true ↔ 0 ≤ x := by
  obtain ⟨c,m,g,v⟩ := h l
  rw [good_iff, ← v, ← g]
  exact sign_agree (lt_of_le_of_lt m (Nat.cast_lt.mpr l)) rapid_radix rapid_weight

lemma encNeg (h : Enc x t) : Enc (-x) (neg t) := by
  intro l; obtain ⟨c,m,g,v⟩ := h l
  exact ⟨-c, by rw [mass_neg]; exact m, by rw [eval_neg,g], by rw [eval_neg,v,value_neg]⟩

lemma encAdd (h : Enc x t) (p : Enc y u) : Enc (x+y) (add t u) := by
  intro l; change t.size+u.size < B at l
  obtain ⟨c,m,g,v⟩ := h (lt_of_le_of_lt (Nat.le_add_right _ _) l)
  obtain ⟨d,n,k,w⟩ := p (lt_of_le_of_lt (Nat.le_add_left _ _) l)
  refine ⟨c+d, ?_, by rw [eval_add,g,k], by rw [eval_add,v,w,value_add]⟩
  simp only [add, Nat.cast_add]
  exact (mass_add ..).trans (add_le_add m n)

lemma encMax (h : Enc x t) (p : Enc y u) : Enc (max x y) (hi t u) := by
  intro l; change t.size+u.size < B at l
  have c : Enc (x-y) (sub t u) := encAdd h (encNeg p)
  have d := sound c l
  rw [sub_nonneg] at d
  cases v : good (sub t u) with
  | true =>
    rw [max_eq_left (d.mp v)]
    obtain ⟨a,m,g,w⟩ := h (lt_of_le_of_lt (Nat.le_add_right _ _) l)
    exact ⟨a, m.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)), g,
      by simpa [value, hi, v] using w⟩
  | false =>
    rw [max_eq_right (le_of_not_ge (by simp [← d, v]))]
    obtain ⟨a,m,g,w⟩ := p (lt_of_le_of_lt (Nat.le_add_left _ _) l)
    exact ⟨a, m.trans (Nat.cast_le.mpr (Nat.le_add_left _ _)), g,
      by simpa [value, hi, v] using w⟩

section
variable (k : ℕ)

/-- Proof combinators. -/
lemma Pneg (x t) (h : Pack k x t) : Pack k (-x) (neg t) := by
  rw [Pack, mul_neg]; exact encNeg h

lemma Padd (x t y u) (h : Pack k x t) (p : Pack k y u) :
    Pack k (x+y) (add t u) := by rw [Pack, mul_add]; exact encAdd h p

lemma Psub (x t y u) (h : Pack k x t) (p : Pack k y u) :
    Pack k (x-y) (sub t u) :=
  Padd _ _ _ _ _ h (Pneg _ _ _ p)

lemma Pmax (x t y u) (h : Pack k x t) (p : Pack k y u) :
    Pack k (max x y) (hi t u) := by
  rw [Pack, mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  exact encMax h p

lemma Pmin (x t y u) (h : Pack k x t) (p : Pack k y u) :
    Pack k (min x y) (lo t u) := by
  rw [← neg_neg (min ..), neg_inf]
  exact Pneg _ _ _ (Pmax _ _ _ _ _ (Pneg _ _ _ h) (Pneg _ _ _ p))

lemma atom (k : ℕ) (i : I) : Enc (k * weight i) (unit k i.val) := by
  intro _
  refine ⟨fun j => if j=i then k else 0, ?_, ?_, ?_⟩
  · simp [mass, unit, apply_ite abs]
  · simp [evalW, ite_mul]
  · simp [evalW, ite_mul, unit, value, radix]

lemma Pslot (i : ℕ) (h : i.ble 1000 = true) :
    Pack k (s i) (unit k (i+1)) := by
  rw [Nat.ble_eq] at h
  simpa [Pack, weight] using atom k ⟨i+1, by omega⟩

lemma PzeroMul (x) : Pack 0 x (unit 0 0) := by
  simpa [Pack] using atom 0 0

omit [Request] [Design] [Block] in
section

def Ratio (k : ℕ) (a : ℝ) (m : ℕ) : Prop := k * a = (m : ℝ)

lemma Rzero : Ratio k 0 0 := by simp [Ratio]
lemma Rone : Ratio k 1 k := by simp [Ratio]
lemma Rnat (a : ℕ) : Ratio k a (k*a) := by simp [Ratio]
lemma Rsci (a e m : ℕ) (h : k*a=m*10^e) :
    Ratio k (OfScientific.ofScientific a true e) m := by
  rw [Ratio, NNRatCast.ofScientific_eq_ite, ite_eq_left rfl]
  simp
  rw [← mul_div_assoc, div_eq_iff (by positivity)]
  exact_mod_cast h

end

lemma Plit (a m) (h : Ratio k a m) : Pack k a (unit m 0) := by
  rw [Pack, h]
  simpa [weight] using atom m 0

lemma Pmul (x t a m) (e : Ratio k a m) (h : Pack m x t) : Pack k (a*x) t := by
  rw [Pack, ← mul_assoc, e]; exact h

lemma Pmul' (x t a m) (e : Ratio k a m) (h : Pack m x t) : Pack k (x*a) t := by
  rw [mul_comm]; exact Pmul _ _ _ _ _ e h

lemma PmulN (x t a m) (e : Ratio k a m) (h : Pack m x t) : Pack k (-a*x) (neg t) := by
  rw [neg_mul]; exact Pneg _ _ _ (Pmul _ _ _ _ _ e h)

lemma PmulN' (x t a m) (e : Ratio k a m) (h : Pack m x t) : Pack k (x * -a) (neg t) := by
  rw [mul_comm]; exact PmulN _ _ _ _ _ e h

lemma Pdiv (x t a m) (e : Ratio m a k) (h : Pack m x t) (p : Nat.ble 1 k = true) :
    Pack k (x / a) t := by
  rw [Nat.ble_eq] at p
  have ha : a ≠ 0 := fun hz => (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt p)) (by
    rw [← e,hz,mul_zero])
  rw [Pack, ← e, mul_assoc, mul_div_cancel₀ _ ha]
  exact h

lemma ordered (x t y u) (h : Pack k x t) (p : Pack k y u)
    (q : Nat.ble 1 k = true) (z : Nat.ble (u.size+t.size+1) B = true) :
    good (sub u t) = true ↔ x ≤ y := by
  rw [Nat.ble_eq] at q z
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr q
  rw [sound (Psub k _ _ _ _ p h) z, mul_nonneg_iff_of_pos_left kp, sub_nonneg]

lemma Ple (x t y u) (h : Pack k x t) (p : Pack k y u)
    (q : Nat.ble 1 k = true) (z : Nat.ble (u.size+t.size+1) B = true)
    (g : good (sub u t) = true) :
    x ≤ y := (ordered k x t y u h p q z).mp g

lemma Plt (x t y u) (h : Pack k x t) (p : Pack k y u)
    (q : Nat.ble 1 k = true) (z : Nat.ble (t.size+u.size+1) B = true)
    (g : good (sub t u) = false) :
    x < y := by rw [← not_le, ← ordered k y u x t p h q z, g]; decide

lemma Peq (x t y u) (h : Pack k x t) (p : Pack k y u)
    (q : Nat.ble 1 k = true) (z : Nat.ble (u.size+t.size+1) B = true)
    (g : good (sub u t) = true) (g' : good (sub t u) = true) :
    x = y :=
  le_antisymm (Ple k x t y u h p q z g)
    (Ple k y u x t p h q (by rwa [add_comm t.size]) g')

end

end
end

/-! ## Tactic -/

meta section
open Lean Meta

private def bRefl (b : Bool) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr b)

private def nRefl (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit n)

/-- A tag expression, pack proof, and parallel calculation (for diagnostics). -/
private structure Cert where
  tag : Expr
  proof : Expr
  code : Int
  size : Nat

private abbrev Ctx := Array Expr

private def topScale : Nat := 27 * 10^10

private def atomCert (k i : Nat) (pf : Expr) : Cert where
  tag := mkApp2 (mkConst ``unit) (mkRawNatLit k) (mkRawNatLit i)
  proof := pf
  code := (k : Int) * 2^(64*i)
  size := k

private structure Lit where
  n : Nat
  d : Nat
  exp : Option Nat := none

private def parseLit (x : Expr) : Option Lit := do
  if x.isAppOfArity ``OfNat.ofNat 3 then
    let n ← x.appFn!.appArg!.rawNatLit?
    guard (n < 10^20)
    return { n, d := 1 }
  if x.isAppOfArity ``OfScientific.ofScientific 5 then
    let e ← x.appArg!.rawNatLit?
    guard (e ≤ 10 && x.appFn!.appArg!.isConstOf ``Bool.true)
    let n ← x.appFn!.appFn!.appArg!.rawNatLit?
    guard (n < 10^20)
    return { n, d := 10^e, exp := some e }
  none

private def Lit.ratio (l : Lit) (k m : Nat) : MetaM Expr := do
  unless k*l.n == m*l.d do throwError "tempo: denominator"
  if let some e := l.exp then
    return mkApp5 (mkConst ``Rsci) (mkRawNatLit k) (mkRawNatLit l.n) (mkRawNatLit e)
      (mkRawNatLit m) (nRefl (k*l.n))
  return match l.n with
    | 0 => mkApp (mkConst ``Rzero) (mkRawNatLit k)
    | 1 => mkApp (mkConst ``Rone) (mkRawNatLit k)
    | n => mkApp2 (mkConst ``Rnat) (mkRawNatLit k) (mkRawNatLit n)

private def signed (a : Expr) : Option (Expr × Bool × Lit) := do
  if a.isAppOfArity ``Neg.neg 3 then return (a.appArg!, true, ← parseLit a.appArg!)
  return (a, false, ← parseLit a)

private abbrev Check := StateRefT (Std.HashMap (Expr × Nat) Cert) MetaM

private def mulStep (inst : Ctx) (recCall : Nat → Expr → Check Cert)
    (k : Nat) (x a : Expr) (sign left : Bool) (l : Lit) : Check Cert := do
  let m := k*l.n/l.d
  let ratio ← l.ratio k m
  let c ← recCall m x
  let th := if sign then (if left then ``PmulN else ``PmulN') else
    (if left then ``Pmul else ``Pmul')
  return {
    tag := if sign then mkApp (mkConst ``neg) c.tag else c.tag
    proof := mkAppN (mkAppN (mkConst th) inst) #[mkRawNatLit k,x,c.tag,a,mkRawNatLit m,
      ratio,c.proof]
    code := if sign then -c.code else c.code
    size := c.size }

private def step (inst : Ctx) (recCall : Nat → Expr → Check Cert)
    (k : Nat) (x : Expr) : Check Cert := do
  let x := x.consumeMData
  if k == 0 then
    return atomCert 0 0 (mkApp (mkAppN (mkConst ``PzeroMul) inst) x)
  unless k < 10^20 do throwError "tempo: scale"
  let pf (n : Name) := mkApp (mkAppN (mkConst n) inst) (mkRawNatLit k)
  if x.isAppOfArity ``Nat.cast 3 && x.appArg!.isAppOfArity ``Block.s 4 then
    let q := x.appArg!.appArg!
    if q.isAppOfArity ``OfNat.ofNat 3 then
      if let some i := q.appFn!.appArg!.rawNatLit? then
        if i ≤ 1000 then
          return atomCert k (i+1) (mkApp2 (pf ``Pslot) (mkRawNatLit i) (bRefl true))
    throwError "tempo: slot index"
  let pair (th tag : Name) (op : Int → Int → Int) : Check Cert := do
    let a := x.appFn!.appArg!
    let b := x.appArg!
    let c ← recCall k a
    let d ← recCall k b
    return {
      tag := mkApp2 (mkConst tag) c.tag d.tag
      proof := mkAppN (pf th) #[a,c.tag,b,d.tag,c.proof,d.proof]
      code := op c.code d.code
      size := c.size + d.size }
  if x.isAppOfArity ``HAdd.hAdd 6 then return ← pair ``Padd ``add (· + ·)
  if x.isAppOfArity ``HSub.hSub 6 then return ← pair ``Psub ``sub (· - ·)
  if x.isAppOfArity ``Max.max 4 then return ← pair ``Pmax ``hi max
  if x.isAppOfArity ``Min.min 4 then return ← pair ``Pmin ``lo min
  if x.isAppOfArity ``Neg.neg 3 then
    let c ← recCall k x.appArg!
    return ⟨mkApp (mkConst ``neg) c.tag,
      mkApp3 (pf ``Pneg) x.appArg! c.tag c.proof, -c.code, c.size⟩
  if x.isAppOfArity ``HMul.hMul 6 then
    let a := x.appFn!.appArg!
    if let some (e,s,l) := signed a then
      return ← mulStep inst recCall k x.appArg! e s true l
    if let some (e,s,l) := signed x.appArg! then
      return ← mulStep inst recCall k a e s false l
    throwError "tempo: need numeral factor"
  if x.isAppOfArity ``HDiv.hDiv 6 then
    let some l := parseLit x.appArg! | throwError "tempo: need numeral divisor"
    let m := k*l.d/l.n
    let ratio ← l.ratio m k
    let a := x.appFn!.appArg!
    let c ← recCall m a
    let proof := mkAppN (pf ``Pdiv) #[a,c.tag,x.appArg!,mkRawNatLit m,ratio,c.proof,bRefl true]
    return { c with proof }
  if let some l := parseLit x then
    let m := k*l.n/l.d
    return atomCert m 0 (mkApp3 (pf ``Plit) x (mkRawNatLit m) (← l.ratio k m))
  if let some x' ← withReducible (unfoldDefinition? x) then return ← recCall k x'
  throwError "tempo: unsupported: {x}"

private def check (inst : Ctx) : Nat → Nat → Expr → Check Cert
  | 0, _, _ => throwError "tempo: depth"
  | d+1, k, x => do
    if let some c := (← get)[(x,k)]? then return c
    let c ← step inst (check inst d) k x
    modify (·.insert (x,k) c)
    return c

open Elab Tactic

private def build (goal : Expr) : MetaM Expr := do
  let eq := goal.isAppOfArity ``Eq 3
  let lt := goal.isAppOfArity ``LT.lt 4
  unless (eq || lt || goal.isAppOfArity ``LE.le 4) do
    throwError "tempo: expected ≤, < or ="
  unless ← isDefEq (goal.getAppArgs[0]!) (mkConst ``Real) do
    throwError "tempo: expected ℝ"
  let x := goal.appFn!.appArg!
  let y := goal.appArg!
  let r ← synthInstance (mkConst ``Request)
  let s ← synthInstance (mkApp (mkConst ``Design) r)
  let b ← synthInstance (mkApp2 (mkConst ``Block) r s)
  let inst := #[r,s,b]
  let run : Check (Cert × Cert) := do
    return (← check inst 128 topScale x, ← check inst 128 topScale y)
  let (c,d) ← run.run' ∅
  unless c.size+d.size < 2^64 do throwError "tempo: mass bound exceeded"
  let h := if eq then ``Peq else if lt then ``Plt else ``Ple
  let ok : Bool := if eq then c.code == d.code else if lt then c.code < d.code else c.code ≤ d.code
  unless ok do throwError "tempo: false"
  let t := bRefl true
  let e := mkAppN (mkAppN (mkConst h) inst)
    #[mkRawNatLit topScale,x,c.tag,y,d.tag,c.proof,d.proof,t,t,bRefl (!lt)]
  return if eq then mkApp e t else e

/-- Prove ≤ / < / = on ℝ involving integer slots and small numeric
coefficients. See module documentation. Uses the current instances of
Request, Design, Block; expects canonical instances and notation.
As with other syntax-driven procedures, misuse may lead to kernel errors. -/
scoped elab "tune_time" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    if t.hasMVar then throwError "tempo: unresolved metavariables"
    g.assign (← build t)
  replaceMainGoal []

end
end

section
open ADS
variable [Request] [Design] [Block]
example : (s 400 : ℝ) - 2*(s 300:ℝ) ≤
    min ((s 400:ℝ)+(s 250:ℝ)/3-1) (2*(s 400:ℝ) - 0.3*(s 250:ℝ)) := by tune_time

example : (s 1000:ℝ) > 0 := by
  change 0 < _
  tune_time
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Tempo
