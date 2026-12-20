module
public import OAI.NumberTheory.HeckeWeil.Money.Linear

/-!
# Product and power rules

For a product:

* The full sign logic, including zero. Clauses are chosen to enable propagation.
* If result is positive or negative: an additive relation in log space.
  No need to branch on signs of the factors for this!
* Positive rational scaling (coefficient as left argument) is also a
  linear relation in value space.

Powers, square root, etc. are similar. For real powers (those not reduced
to literal natural powers): target nonnegative bases. Make use of the
actual `Real.log` of each quantity, to be able to apply rules such as
`rpLog` uniformly in the nonnegative case. A power with literal rational
exponent gives a linear equation in logs directly; otherwise we use
the generated exponent-times-log term.

For the interplay between value and log spaces, see `Bridge`.
-/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.Money.DB
open NormLemma

theorem mulNN (x y : ℝ) : 0 ≤ x → 0 ≤ y → 0 ≤ x * y := mul_nonneg
theorem mulBB (x y : ℝ) : x ≤ 0 → y ≤ 0 → 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos
theorem mulNB (x y : ℝ) : 0 ≤ x → y ≤ 0 → x * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
theorem mulBN (x y : ℝ) : x ≤ 0 → 0 ≤ y → x * y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg

theorem mulPP (x y : ℝ) : 0 < x → 0 < y → 0 < x * y := mul_pos
theorem mulMM (x y : ℝ) : x < 0 → y < 0 → 0 < x * y := mul_pos_of_neg_of_neg
theorem mulPM (x y : ℝ) : 0 < x → y < 0 → x * y < 0 := mul_neg_of_pos_of_neg
theorem mulMP (x y : ℝ) : x < 0 → 0 < y → x * y < 0 := mul_neg_of_neg_of_pos

theorem mulLogP (x y : ℝ) (p : 0 < x * y) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (left_ne_zero_of_mul p.ne') (right_ne_zero_of_mul p.ne')

theorem mulLogM (x y : ℝ) (p : x * y < 0) :
    Real.log (x * y) = Real.log x + Real.log y :=
  Real.log_mul (left_ne_zero_of_mul p.ne) (right_ne_zero_of_mul p.ne)

theorem square (x : ℝ) : 0 ≤ x * x := mul_self_nonneg _

/-- Same sign (including zero). Gives four clauses. -/
structure Same (x y : ℝ) : Prop where
  nn : 0 ≤ x → 0 ≤ y
  pos : 0 < x → 0 < y
  np : x ≤ 0 → y ≤ 0
  neg : x < 0 → y < 0

theorem scaleSame (a b : ℕ) (x : ℝ) : Same x (qp a b * x) := by
  have p := qp_pos a b
  exact ⟨mul_nonneg p.le, mul_pos p, mul_nonpos_of_nonneg_of_nonpos p.le, mul_neg_of_pos_of_neg p⟩

theorem mulScale (a b : ℕ) (x : ℝ) :
    scale b.succ (qp a b * x) = scale a.succ x := by
  unfold scale
  rw [← mul_assoc, qp_def, mul_div_cancel₀ _ (by positivity)]

theorem invSame (x : ℝ) : Same x x⁻¹ :=
  ⟨inv_nonneg.mpr, inv_pos.mpr, inv_nonpos.mpr, inv_neg''.mpr⟩

theorem oddSame (x : ℝ) (k : ℕ) : Same x (x ^ (k.add k).succ) := by
  have o : Odd (k.add k).succ := ⟨k, by change k + k + 1 = _; rw [two_mul]⟩
  exact ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, o.pow_nonpos, o.pow_neg⟩

theorem evenNN (x : ℝ) (k : ℕ) : 0 ≤ x ^ (k.add k) :=
  (show Even (k.add k) from ⟨k, rfl⟩).pow_nonneg _

theorem evenPos (x : ℝ) (n : ℕ) (h : 0 < x) : 0 < x ^ n := pow_pos h _

theorem evenNeg (x : ℝ) (k : ℕ) (h : x < 0) : 0 < x ^ (k.add k) :=
  lt_of_le_of_ne (evenNN x k) (pow_ne_zero _ h.ne).symm

theorem powZero (x : ℝ) (k : ℕ) (h : 0 ≤ x) (g : x ≤ 0) : x ^ k.succ ≤ 0 := by
  rw [le_antisymm g h, zero_pow k.succ_ne_zero]

theorem powLog (x : ℝ) (n : ℕ) :
    Real.log (x ^ n) = scale n (Real.log x) := Real.log_pow _ _

/- Real powers. Treat nonnegative bases. -/

theorem rpNN (x y : ℝ) (h : 0 ≤ x) : 0 ≤ x ^ y := Real.rpow_nonneg h _
theorem rpPos (x y : ℝ) (h : 0 < x) : 0 < x ^ y := Real.rpow_pos_of_pos h _
theorem rpZero (x y : ℝ) (h : 0 ≤ y) (g : y ≤ 0) : x ^ y = 1 := by
  rw [le_antisymm g h, Real.rpow_zero]

theorem rpZeroPos (x y : ℝ) (p : 0 < y) (h : 0 ≤ x) (g : x ≤ 0) :
    x ^ y ≤ 0 := by rw [le_antisymm g h, Real.zero_rpow p.ne']

theorem rpZeroNeg (x y : ℝ) (p : y < 0) (h : 0 ≤ x) (g : x ≤ 0) :
    x ^ y ≤ 0 := by rw [le_antisymm g h, Real.zero_rpow p.ne]

private theorem log_rp (x y : ℝ) (h : 0 ≤ x) : Real.log (x ^ y) = y * Real.log x := by
  rcases eq_or_lt_of_le h with h | h
  · subst x
    by_cases hy : y = 0
    · simp [hy]
    · simp [Real.zero_rpow hy]
  · exact Real.log_rpow h _

theorem rpLog (x y z : ℝ) (e : y * Real.log x = z) (h : 0 ≤ x) : Real.log (x ^ y) = z :=
  (log_rp x y h).trans e

theorem rpQ (x : ℝ) (a b : ℕ) (h : 0 ≤ x) :
    scale b.succ (Real.log (x ^ qp a b)) = scale a.succ (Real.log x) := by
  rw [log_rp x _ h, mulScale]

theorem rpM (x : ℝ) (a b : ℕ) (h : 0 ≤ x) :
    scale b.succ (Real.log (x ^ (-qp a b))) = scale a.succ (-Real.log x) := by
  rw [log_rp x _ h, neg_mul, ← mul_neg, mulScale]

theorem sqrtP (x : ℝ) : 0 < x → 0 < √x := Real.sqrt_pos.mpr

theorem sqrtB (x : ℝ) (h : x ≤ 0) : √x ≤ 0 := by rw [Real.sqrt_eq_zero_of_nonpos h]

theorem sqrtLog (x : ℝ) (h : 0 ≤ x) : scale 2 (Real.log (√x)) = Real.log x := by
  rw [← powLog, Real.sq_sqrt h]

theorem logZero (x : ℝ) (h : 0 ≤ x) (g : x ≤ 0) : Real.log x = 0 := by
  rw [le_antisymm g h, Real.log_zero]

meta section
open Lean
open Lin (ofId)

/-- Sign clauses for y having the same sign as x. -/
def same (pf : Expr) (i j : Nat) (redundant := false) : M Unit := do
  let x := ofId i
  let y := ofId j
  let v := (← read).arena.v
  let h := (head · #[v i, v j, pf])
  clause (h ``Same.pos) #[.lt 0 x] (.lt 0 y) redundant
  clause (h ``Same.np) #[.le x 0] (.le y 0) redundant (some 0)
  clause (h ``Same.neg) #[.lt x 0] (.lt y 0) redundant
  clause (h ``Same.nn) #[.le 0 x] (.le 0 y) redundant (some 0)

def mulRules (k i j : Nat) : M Unit := do
  let w ← read
  let z := ofId k
  let x := ofId i
  let y := ofId j
  let v := w.arena.v
  let h := (head · #[v i, v j])
  if let some q := (w.arena.term i).posQ? then
    let args := (qpArgs q).push (v j)
    -- Leave out of bag row pool, as with literal coefficients themselves.
    tell (head ``mulScale args) (.eq (.mul q.den z) (.mul q.num.natAbs y))
    same (head ``scaleSame args) j k true
  else
    if i == j then tell (head ``square #[v i]) (.le 0 z)
    clause (h ``mulPP) #[.lt 0 x, .lt 0 y] (.lt 0 z)
    clause (h ``mulNB) #[.le 0 x, .le y 0] (.le z 0) false (some 1)
    clause (h ``mulBN) #[.le x 0, .le 0 y] (.le z 0) false (some 0)
    clause (h ``mulMM) #[.lt x 0, .lt y 0] (.lt 0 z)
    clause (h ``mulPM) #[.lt 0 x, .lt y 0] (.lt z 0)
    clause (h ``mulMP) #[.lt x 0, .lt 0 y] (.lt z 0)
    clause (h ``mulNN) #[.le 0 x, .le 0 y] (.le 0 z)
    clause (h ``mulBB) #[.le x 0, .le y 0] (.le 0 z) false (some 1)
  if w.logs then
    let out := Fact.eq (ofId (w.l k)) (ofId (w.l i) + ofId (w.l j))
    imp (h ``mulLogP) #[.lt 0 z] out true
    imp (h ``mulLogM) #[.lt z 0] out

def invRules (k i : Nat) : M Unit := do
  let w ← read
  let h := (head · #[w.arena.v i])
  same (h ``invSame) i k
  if w.logs then
    tell (h ``Real.log_inv) (.eq (ofId (w.l k)) (-ofId (w.l i))) true

def powRules (k i n : Nat) : M Unit := do
  let w ← read
  let z := ofId k
  let x := ofId i
  let h := fun name m => head name #[w.arena.v i, mkRawNatLit m]
  if n % 2 != 0 then
    same (h ``oddSame (n / 2)) i k
  else
    tell (h ``evenNN (n / 2)) (.le 0 z)
    clause (h ``evenPos n) #[.lt 0 x] (.lt 0 z)
    clause (h ``evenNeg (n / 2)) #[.lt x 0] (.lt 0 z)
    clause (h ``powZero (n - 1)) #[.le 0 x, .le x 0] (.le z 0) false (some 1)
  if w.logs then
    tell (h ``powLog n) (.eq (ofId (w.l k)) (.mul n (ofId (w.l i)))) true

/-- Real power (after normalization; in particular, exponent not literal zero). -/
def rpRules (k i j : Nat) : M Unit := do
  let w ← read
  let z := ofId k
  let x := ofId i
  let y := ofId j
  let v := w.arena.v
  let h := (head · #[v i, v j])
  let q? := w.arena.rat? j
  clause (h ``rpPos) #[.lt 0 x] (.lt 0 z)
  clause (h ``rpNN) #[.le 0 x] (.le 0 z)
  if !q?.any (· < 0) then
    clause (h ``rpZeroPos) #[.lt 0 y, .le 0 x, .le x 0] (.le z 0) false (some 2)
  if !q?.any (· > 0) then
    clause (h ``rpZeroNeg) #[.lt y 0, .le 0 x, .le x 0] (.le z 0) false (some 2)
  if q?.isNone then
    imp (h ``rpZero) #[.le 0 y, .le y 0] (.eq z one)
  if w.logs then
    let lk := ofId (w.l k)
    if let some q := q? then
      let lx := ofId (w.l i)
      let pf := head (if q < 0 then ``rpM else ``rpQ) (#[v i] ++ qpArgs q)
      imp pf #[.le 0 x] (.eq (.mul q.den lk) (.mul q.num.natAbs (if q < 0 then -lx else lx))) true
    else
      let r := w.powers[k]!
      imp (mkApp2 (h ``rpLog) r.e r.proof) #[.le 0 x] (.eq lk (ofId r.id)) true

def sqrtRules (k i : Nat) : M Unit := do
  let w ← read
  let x := ofId i
  let z := ofId k
  let h := (head · #[w.arena.v i])
  tell (h ``Real.sqrt_nonneg) (.le 0 z)
  clause (h ``sqrtP) #[.lt 0 x] (.lt 0 z)
  clause (h ``sqrtB) #[.le x 0] (.le z 0) false (some 0)
  if w.logs then
    imp (h ``sqrtLog) #[.le 0 x] (.eq (.mul 2 (ofId (w.l k))) (ofId (w.l i))) true

/-- Unary port with log-transparent operation. -/
def shareLog (k i : Nat) (name : Name) : M Unit := do
  let w ← read
  if let (some lk, some li) := (w.l? k, w.l? i) then
    tell (head name #[w.arena.v i]) (.eq (ofId lk) (ofId li)) true

def termRules (k : Nat) : M Unit := do
  let w ← read
  let z := ofId k
  match w.arena.op k with
  | .atom _ => pure ()
  | .zero => red (mkConst ``zeroNN) #[] (.le 0 0)
  | .const q => constRules z q
  | .neg x => negRules z x; shareLog k x ``Real.log_neg_eq_log
  | .add x y => addRules z x y
  | .abs x => absRules z x; shareLog k x ``Real.log_abs
  | .max x y => maxRules z x y
  | .floor x => floorRules z x
  | .mul x y => mulRules k x y
  | .inv x => invRules k x
  | .pow x n => powRules k x n
  | .rpow x y => rpRules k x y
  | .sqrt x => sqrtRules k x
  | .exp x =>
    let e := #[w.arena.v x]
    tell (head ``Real.exp_pos e) (.lt 0 z)
    if w.logs then tell (head ``Real.log_exp e) (.eq (ofId (w.l k)) (ofId x)) true
  | .log x =>
    imp (head ``logZero #[w.arena.v x]) #[.le 0 (ofId x), .le (ofId x) 0] (.eq z 0)

/-- Generate basic theory, extra rules, and process inputs. -/
def basic : M Unit := do
  let w ← read
  for i in w.live do termRules i
  for r in w.extra do post r true
  for f in w.inputs do inputRules f
  units
  if let some l := w.l? 0 then tell (mkConst ``Real.log_zero) (.eq (ofId l) 0) true

end
end OAI.NumberTheory.HeckeWeil.Money.DB
