module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Poly

/-!
Positivity of a sparse polynomial. Charge each problematic term against
a fraction of a good term of higher degree in `k.u`. Uses either

* a numeric comparison and the standing `k.umin`, or
* an asymptotic request of the form `c ≤ k.u` (`c` independent of k).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

@[expose] public section
noncomputable section

namespace P

lemma sign_mul (a b : Bool) (x y : ℝ) (h : Sign a x) (g : Sign b y) :
    Sign (a && b) (x*y) := by
  have f := mul_nonneg (sign_nonstrict _ _ h) (sign_nonstrict _ _ g)
  cases a <;> cases b
  · exact f
  · exact f
  · exact f
  · exact mul_pos h g

lemma sign_join (a b : Bool) (x y : ℝ) (h : Sign a x) (g : Sign b y) :
    Sign (a || b) (join x y) := by
  cases a <;> cases b
  · exact add_nonneg h g
  · exact add_pos_of_nonneg_of_pos h g
  · exact add_pos_of_pos_of_nonneg h g
  · exact add_pos h g

lemma sign_unit : Sign true 1 := zero_lt_one
lemma sign_nil : Sign false 0 := le_refl 0

lemma sign_fac (a b : Bool) (x : ℝ) (i : ℕ) (m : ℝ)
    (h : Sign a x) (g : Sign b m) : Sign (a && b) (fac x i m) :=
  sign_mul a b _ _ (by
    cases a
    · exact pow_nonneg h i
    · exact pow_pos h i) g

lemma fac_even (x : ℝ) (i : ℕ) (m : ℝ) (h : 0 ≤ m) :
    0 ≤ fac x (2*i) m :=
  mul_nonneg (by rw [pow_mul]; positivity) h


lemma sign_wt (k : Knob) (c : ℤ) (d : ℕ) (m : ℝ) (b : Bool)
    (hc : decide (0 < c) = true) (hm : Sign b m) : Sign b (wt k c d m) := by
  have cp : 0 < (c:ℝ) := Int.cast_pos.mpr (of_decide_eq_true hc)
  have hp : 0 < (c:ℝ)*(k.u:ℝ)^d := by positivity
  cases b
  · exact mul_nonneg hp.le hm
  · exact mul_pos hp hm

lemma head_le (x y p : ℝ) (g : 0 ≤ y) (h : join x y ≤ p) : x ≤ p :=
  le_trans (le_add_of_nonneg_right g) h
lemma tail_le (x y p : ℝ) (g : 0 ≤ x) (h : join x y ≤ p) : y ≤ p :=
  le_trans (le_add_of_nonneg_left g) h
lemma le_self (x : ℝ) : x ≤ x := le_rfl

/-- Charge the term `x` against 1/(n+1) of `y`. -/
def Pay (n : ℕ) (x y : ℝ) : Prop := -((n:ℝ)+1)*x ≤ y

def AtLeast (k : Knob) (r : ℝ) := r ≤ (k.u : ℝ)

def cost (n : ℕ) (b g : ℤ) (x y : ℝ) :=
  -((n:ℝ)+1)*(b:ℝ)*x / ((g:ℝ)*y)

private lemma u_one (k : Knob) : 1 ≤ (k.u:ℝ) :=
  Nat.one_le_cast.mpr k.u_pos

lemma payNumeric (k : Knob) (n : ℕ) (b g : ℤ) (d e : ℕ) (x : ℝ) (i : ℕ)
    (hg : decide (0 < g) = true)
    (hi : decide (d+i ≤ e) = true)
    (h : decide (-((n:ℤ)+1) * b ≤
      g * ((1000000000000 ^ i : ℕ):ℤ)) = true) (hx : 0 ≤ x) :
    Pay n (wt k b d x) (wt k g e x) := by
  have h' := Int.cast_le (R := ℝ) |>.mpr (of_decide_eq_true h)
  push_cast at h'
  have hu : (1000000000000:ℝ) ≤ k.u := by exact_mod_cast k.umin
  have gp : 0 < (g:ℝ) := Int.cast_pos.mpr (of_decide_eq_true hg)
  unfold Pay wt
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hx
  refine le_trans (mul_le_mul_of_nonneg_right h' (by positivity)) ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ gp.le
  calc
    _ ≤ (k.u:ℝ)^i * (k.u:ℝ)^d := by gcongr
    _ ≤ _ := by
      rw [mul_comm, ← pow_add]
      exact pow_le_pow_right₀ (u_one k) (of_decide_eq_true hi)


lemma payGrowing (k : Knob) (n : ℕ) (b g : ℤ) (d e : ℕ) (x y : ℝ)
    (hg : decide (0 < g) = true)
    (hi : decide (d < e) = true)
    (hy : 0 < y)
    (h : AtLeast k (cost n b g x y)) :
    Pay n (wt k b d x) (wt k g e y) := by
  have gp : 0 < (g:ℝ)*y := mul_pos (Int.cast_pos.mpr (of_decide_eq_true hg)) hy
  unfold AtLeast cost at h
  rw [div_le_iff₀ gp] at h
  unfold Pay wt
  calc
    _ = -((n:ℝ)+1)*(b:ℝ)*x * (k.u:ℝ)^d := by ac_rfl
    _ ≤ (k.u:ℝ)*((g:ℝ)*y) * (k.u:ℝ)^d :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = (g:ℝ)*y * (k.u:ℝ)^(d+1) := by rw [pow_succ]; ac_rfl
    _ ≤ (g:ℝ)*y * (k.u:ℝ)^e :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (u_one k)
        (of_decide_eq_true hi)) gp.le
    _ = _ := by ac_rfl


lemma payFactor (k : Knob) (n : ℕ) (b g : ℤ) (d e : ℕ)
    (x y z x' y' : ℝ) (hx : x*z = x') (hy : y*z = y') (hz : 0 ≤ z)
    (h : Pay n (wt k b d x) (wt k g e y)) :
    Pay n (wt k b d x') (wt k g e y') := by
  unfold Pay wt
  rw [← hx, ← hy]
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hz
  simpa only [Pay, wt, ← mul_assoc] using h

def Bill (n j : ℕ) (p b : ℝ) := -((n:ℝ)+1)*b ≤ j*p

lemma bill0 (n : ℕ) (p : ℝ) : Bill n 0 p 0 := by simp [Bill]

lemma charge (n j : ℕ) (p x g b : ℝ)
    (h : Pay n x g) (hg : g ≤ p) (a : Bill n j p b) :
    Bill n (j+1) p (join x b) := by
  unfold Bill join
  rw [Nat.cast_add, Nat.cast_one, add_comm (j:ℝ), add_mul, one_mul, mul_add]
  exact add_le_add (le_trans h hg) a

lemma settle (n : ℕ) (s : Bool) (p b x : ℝ)
    (h : Sign s p) (g : Bill n n p b) (e : p+b=x) : Sign s x := by
  have t : p ≤ ((n:ℝ)+1)*x := by rw [← e]; unfold Bill at g; linarith
  have a : 0 < (n:ℝ)+1 := by positivity
  cases s
  · exact nonneg_of_mul_nonneg_right (le_trans h t) a
  · exact pos_of_mul_pos_right (lt_of_lt_of_le h t) a.le

end P
end
end

open Lean
public meta section

def Mon.sign? (db : PosDB) : Mon → Option Sign
  | .unit => some ⟨true, mkConst ``P.sign_unit⟩
  | .fac x n m _ => do
    let sm ← m.sign? db
    if let some sx := db.get? x.e then
      return ⟨sx.strict && sm.strict, call ``P.sign_fac
        #[boolE sx.strict, boolE sm.strict, x.e,natE n,m.e,sx.pf,sm.pf]⟩
    if n % 2 == 0 then
      return ⟨false, call ``P.fac_even #[x.e,natE (n/2),m.e,sm.weaken m.e]⟩
    none

/-- Factor common powers. -/
partial def Mon.factor (s t : Mon) : Mon × Mon × Mon :=
  match s,t with
  | .fac x i a _, .fac y j b _ =>
    match compare x.id y.id with
    | .lt =>
      let (u,v,w) := factor a t
      (cons x i u, v, w)
    | .gt =>
      let (u,v,w) := factor s b
      (u, cons y j v, w)
    | .eq =>
      let (u,v,w) := factor a b
      (if i ≤ j then u else cons x (i-j) u,
       if j ≤ i then v else cons x (j-i) v,
       cons x (min i j) w)
  | _, _ => (s,t,.unit)


namespace Charge

structure Row where
  t : Term
  sign : Sign -- monomial
  le : Expr -- ≤ total

structure Pool where
  p : Poly
  sign : Sign
  rows : Expr → Expr → List Row -- total, proof p ≤ total

def Pool.cons (tail : Pool) (t : Term) (s : Sign) : Pool :=
  let e := tail.p.e
  let st : Sign := ⟨s.strict, call ``P.sign_wt
    #[t.k,intE t.c,natE t.d,t.m.e,boolE s.strict,boolRefl,s.pf]⟩
  let sy := tail.sign
  { p := Poly.cons t tail.p
    sign := ⟨st.strict || sy.strict, call ``P.sign_join
      #[boolE st.strict,boolE sy.strict,t.e,e,st.pf,sy.pf]⟩
    rows := fun p h =>
      ⟨t,s,call ``P.head_le #[t.e,e,p,sy.weaken e,h]⟩ ::
        tail.rows p (call ``P.tail_le #[t.e,e,p,st.weaken t.e,h]) }

/-- Split into nonnegative terms and the rest. -/
def split (db : PosDB) : Poly → Pool × Poly
  | .zero => (⟨.zero, ⟨false, mkConst ``P.sign_nil⟩, fun _ _ => []⟩, .zero)
  | .term t p _ =>
    let (g,b) := split db p
    if t.c ≤ 0 then (g, Poly.cons t b)
    else match t.m.sign? db with
    | some s => (g.cons t s,b)
    | none => (g, Poly.cons t b)


def args (n : Nat) (b g : Term) :=
  #[b.k,natE n,intE b.c,intE g.c,natE b.d,natE g.d]

def numeric? (n : Nat) (b : Term) (r : Row) : Option Expr := do
  let g := r.t
  guard (b.d < g.d && b.m.e == g.m.e)
  let z := -((n:Int)+1)*b.c
  let i := min 256 (min (g.d-b.d) (z.natAbs.log2 / 39 + 1))
  guard (z ≤ g.c * ((1000000000000 ^ i : Nat) : Int))
  return call ``P.payNumeric (args n b g ++
    #[g.m.e,natE i,boolRefl,boolRefl,boolRefl,r.sign.weaken g.m.e])

variable {M : Type → Type} [Monad M]
/-- `ask c` may return a proof of `AtLeast k c` where k is the knob in use. -/
def asym? (ask : Expr → M (Option Expr)) (n : Nat) (b g : Term)
    (x y : Mon) (s : Sign) : M (Option Expr) := do
  if !s.strict then return none
  let cost := call ``P.cost #[natE n,intE b.c,intE g.c,x.e,y.e]
  let some h ← ask cost | return none
  return some (call ``P.payGrowing (args n b g ++
    #[x.e,y.e,boolRefl,boolRefl,s.pf,h]))


def pair? (db : PosDB) (ask : Expr → M (Option Expr)) (n : Nat)
    (rows : List Row) (b : Term) : M (Option (Row × Expr)) := do
  for r in rows do
    if let some h := numeric? n b r then return some (r,h)
  for r in rows do
    let g := r.t
    if b.d < g.d then
      if let some h ← asym? ask n b g b.m g.m r.sign then return some (r,h)
      let (x,y,z) := b.m.factor g.m
      if let .unit := z then continue
      let some sz := z.sign? db | continue
      let some sy := y.sign? db | continue
      if let some h ← asym? ask n b g x y sy then
        return some (r, call ``P.payFactor (args n b g ++
          #[x.e,y.e,z.e,b.m.e,g.m.e,(x.mul z).2,(y.mul z).2,sz.weaken z.e,h]))
  return none

def bill? (db : PosDB) (ask : Expr → M (Option Expr)) (n : Nat)
    (rows : List Row) (p : Expr) : Poly → M (Option (Nat × Expr))
  | .zero => pure (some (0,call ``P.bill0 #[natE n,p]))
  | .term b t _ => do
    let some (r,h) ← pair? db ask n rows b | return none
    let some (j,a) ← bill? db ask n rows p t | return none
    return some (j+1,call ``P.charge #[natE n,natE j,p,b.e,r.t.e,t.e,h,r.le,a])

end Charge


def Poly.sign? {M : Type → Type} [Monad M] (db : PosDB)
    (ask : Expr → M (Option Expr)) (x : Poly) : M (Option Sign) := do
  let (g,b) := Charge.split db x
  if b.isZero then return some g.sign
  if g.p.isZero then return none
  let p := g.p.e
  let rows := g.rows p (call ``P.le_self #[p])
  let n := b.size
  let some (_,a) ← Charge.bill? db ask n rows p b | return none
  let h := call ``P.settle
    #[natE n,boolE g.sign.strict,p,b.e,x.e,g.sign.pf,a,(g.p.add b).2]
  return some ⟨g.sign.strict,h⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
