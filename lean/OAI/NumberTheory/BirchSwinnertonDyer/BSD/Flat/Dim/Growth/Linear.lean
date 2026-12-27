module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Params
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Helpers for `grow`: linear forms over natural-valued functions.
We will work directly with functions `ℕ → ℚ`, proving sign properties,
etc., eventually w.r.t. the `large` filter.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Flat.Dim.Growth
namespace L

@[expose] public section

abbrev Fn := ℕ → ℕ
abbrev Lin := ℕ → ℚ

def val (a : Fn) : Lin := fun n => a n
def con (r : ℚ) : Lin := fun _ => r
def add (x y : Lin) : Lin := fun n => x n + y n
def scl (r : ℚ) (x : Lin) : Lin := fun n => r*x n
def sub (x y : Lin) : Lin := fun n => x n - y n

def term (r : ℚ) (a : Fn) (t : Lin) : Lin := fun n => r * a n + t n

end

public section

-- Normalizing.
lemma atom (a : Fn) : val a = term (P.num 1 0) a (con (P.num 0 0)) := by
  funext n; simp [val, term, con, P.num_one, P.num_zero]

lemma conNorm (r s : ℚ) (h : r=s) : con r = con s := by rw [h]

lemma add0 (x : Lin) : add x (con (P.num 0 0)) = x := by
  funext n; simp [add, con, P.num_zero]

lemma zeroadd (x : Lin) : add (con (P.num 0 0)) x = x := by
  funext n; simp [add, con, P.num_zero]

lemma addCon (a b c : ℚ) (h : a+b=c) : add (con a) (con b) = con c := funext fun _ => h

lemma addL (c : ℚ) (a : Fn) (t x s : Lin) (h : add t x=s) :
    add (term c a t) x = term c a s := by
  rw [← h]; funext n; simp [term, add, add_assoc]

lemma addR (x : Lin) (c : ℚ) (a : Fn) (t s : Lin) (h : add x t=s) :
    add x (term c a t) = term c a s := by
  rw [← h]; funext n; simp [term, add, add_left_comm]

lemma addBoth (c d : ℚ) (a : Fn) (t u : Lin) (e : ℚ) (s : Lin)
    (h : c+d=e) (k : add t u=s) :
    add (term c a t) (term d a u) = term e a s := by
  rw [← h,← k]; funext n; unfold term add; ring

lemma addCancel (c d : ℚ) (a : Fn) (t u s : Lin) (h : c+d=P.num 0 0) (k : add t u=s) :
    add (term c a t) (term d a u) = s := by
  rw [addBoth _ _ _ _ _ _ _ h k]
  funext n; simp [term, P.num_zero]

lemma zeroScl (x : Lin) : scl (P.num 0 0) x = con (P.num 0 0) := by
  funext n; simp [scl, con, P.num_zero]

lemma oneScl (x : Lin) : scl (P.num 1 0) x = x := by
  funext n; simp [scl, P.num_one]

lemma sclCon (a b c : ℚ) (h : a*b=c) : scl a (con b) = con c := funext fun _ => h

lemma scale (c d : ℚ) (a : Fn) (t : Lin) (e : ℚ) (s : Lin)
    (h : c*d=e) (k : scl c t=s) :
    scl c (term d a t) = term e a s := by
  rw [← h,← k]; funext n; simp [scl, term, mul_add, mul_assoc]

lemma normalizeAdd (w x y z t : Lin) (h : w=y) (k : x=z) (l : add y z=t) :
    add w x=t := by rw [h,k,l]

lemma normalizeScl (a : ℚ) (x : Lin) (b : ℚ) (y t : Lin)
    (h : a=b) (k : x=y) (l : scl b y=t) : scl a x=t := by rw [h,k,l]

lemma normalizeSub (w x y z zn t : Lin)
    (h : w=y) (k : x=z) (l : scl (P.num (-1) 0) z=zn) (m : add y zn=t) :
    sub w x=t := by
  rw [h,k,← m,← l]; funext n
  simp [sub, add, scl, P.num, sub_eq_add_neg]

end

/-! Signs. In addition to ordinary positive and nonnegative signs, we use the
"big" sign (eventually grows at least like log n with positive coefficient).
This also helps bootstrap: if a log is big then the original function dominates
log n, in particular is big. -/

@[expose] public section

def Pos (x : Lin) := ∀ᶠ n in large, 0 < x n
def NN (x : Lin) := ∀ᶠ n in large, 0 ≤ x n

def Big (x : Lin) :=
  ∃ r : ℚ, 0 < r ∧ ∀ᶠ n in large, r * n.log2 ≤ x n

def Le (x y : Lin) := NN (sub y x)
def Lt (x y : Lin) := Pos (sub y x)

/-- a is negligible compared to b. -/
def Little (a b : Fn) :=
  ∀ c : ℚ, ∀ᶠ n in large, c * a n < b n

end

public section

lemma Le.ev {x y : Lin} (h : Le x y) : ∀ᶠ n in large, x n ≤ y n :=
  Eventually.mono h fun _ => sub_nonneg.mp

lemma Lt.ev {x y : Lin} (h : Lt x y) : ∀ᶠ n in large, x n < y n :=
  Eventually.mono h fun _ => sub_pos.mp

lemma bigLn : Big (val Nat.log2) :=
  ⟨1, by decide, Eventually.of_forall fun _ => by simp [val]⟩

lemma Big.unbounded {x : Lin} (h : Big x) (r : ℚ) : ∀ᶠ n in large, r < x n := by
  obtain ⟨s,hs,h⟩ := h
  let k := ⌊r/s⌋₊ + 1
  have hk : r/s < (k:ℚ) := by simpa [k] using (Nat.lt_floor_add_one (r/s))
  filter_upwards [h, (eventually_ge_atTop (2^k)).filter_mono large_le_atTop] with n hn g
  have n0 : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2^k) g
  have : (k:ℚ) ≤ n.log2 := by exact_mod_cast (Nat.le_log2 n0.ne').mpr g
  exact lt_of_lt_of_le ((div_lt_iff₀' hs).mp (hk.trans_le this)) hn

lemma big_pos (x : Lin) (h : Big x) : Pos x := h.unbounded 0

lemma pos_nn (x : Lin) (h : Pos x) : NN x := Eventually.mono h fun _ => le_of_lt

lemma pos_norm (x y : Lin) (e : x=y) (h : Pos y) : Pos x := e ▸ h
lemma nn_norm (x y : Lin) (e : x=y) (h : NN y) : NN x := e ▸ h
lemma big_norm (x y : Lin) (e : x=y) (h : Big y) : Big x := e ▸ h

lemma pos_con (c : ℚ) (h : 0 < c) : Pos (con c) := Eventually.of_forall fun _ => h
lemma nn_con (c : ℚ) (h : 0 ≤ c) : NN (con c) := Eventually.of_forall fun _ => h

lemma nn_term (c : ℚ) (a : Fn) (t : Lin) (h : 0 ≤ c) (k : NN t) :
    NN (term c a t) :=
  Eventually.mono k fun _ ht => add_nonneg (by positivity) ht

lemma pos_term (c : ℚ) (a : Fn) (t : Lin) (h : 0 ≤ c) (k : Pos t) :
    Pos (term c a t) :=
  Eventually.mono k fun _ ht => add_pos_of_nonneg_of_pos (by positivity) ht

-- Prove a hero wins against potentially negative lower-order terms.
def Mild (a : Fn) (x : Lin) :=
  ∀ r : ℚ, 0 < r → ∀ᶠ n in large, -(r * a n) ≤ x n

def Great (a : Fn) (x : Lin) :=
  ∃ r : ℚ, 0 < r ∧ ∀ᶠ n in large, r * a n ≤ x n

lemma hero_done (a : Fn) (x : Lin) (h : Big (val a)) (k : Great a x) :
    Big x := by
  obtain ⟨r,hr,h⟩ := h; obtain ⟨s,hs,k⟩ := k
  refine ⟨s*r, by positivity, ?_⟩
  filter_upwards [h,k] with n hn kn
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hn hs.le).trans kn

lemma hero_con (a : Fn) (c : ℚ) (h : Big (val a)) : Mild a (con c) := by
  intro r hr
  filter_upwards [h.unbounded (-c/r)] with n hn
  exact neg_le.mp ((div_lt_iff₀' hr).mp hn).le

lemma hero_step (a : Fn) (c : ℚ) (t : Lin) (h : 0 < c) (k : Mild a t) :
    Great a (term c a t) := by
  have h' : 0 < c / 2 := by positivity
  refine ⟨_,h',?_⟩
  filter_upwards [k _ h'] with n hn
  unfold term; linarith

lemma mild_nn (a : Fn) (c : ℚ) (b : Fn) (t : Lin) (h : 0 ≤ c) (k : Mild a t) :
    Mild a (term c b t) :=
  fun r hr => (k r hr).mono fun _ hk => le_add_of_nonneg_of_le (by positivity) hk

lemma great_nn (a : Fn) (c : ℚ) (b : Fn) (t : Lin) (h : 0 ≤ c) (k : Great a t) :
    Great a (term c b t) := by
  obtain ⟨r,hr,k⟩ := k
  exact ⟨_,hr,k.mono fun _ hk => le_add_of_nonneg_of_le (by positivity) hk⟩

private lemma little_aux {a b : Fn} (h : Little b a) (c r : ℚ) (hr : 0 < r) :
    ∀ᶠ n in large, -(r/2 * a n) ≤ c * b n := by
  filter_upwards [h (-c/(r/2))] with n hn
  rw [div_mul_eq_mul_div, neg_mul, div_lt_iff₀' (by positivity)] at hn
  exact neg_le.mp hn.le

lemma mild_little (a : Fn) (c : ℚ) (b : Fn) (t : Lin) (h : Little b a) (k : Mild a t) :
    Mild a (term c b t) := by
  intro r hr
  filter_upwards [little_aux h c r hr, k (r/2) (by positivity)] with n hn kn
  unfold term; linarith

lemma great_little (a : Fn) (c : ℚ) (b : Fn) (t : Lin) (h : Little b a) (k : Great a t) :
    Great a (term c b t) := by
  obtain ⟨r,hr,k⟩ := k
  refine ⟨r/2, by positivity, ?_⟩
  filter_upwards [little_aux h c r hr,k] with n hn kn
  unfold term; linarith

end
end L

public meta section
open Lean

/-- Normalized scalar. -/
structure Scalar where
  raw : Expr
  p : Poly
  eq : Expr
  deriving Inhabited

def Scalar.ofPoly (p : Poly) : Scalar :=
  ⟨p.e, p, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Rat) p.e⟩

def Scalar.parse (u : SortTag) (x : Expr) : ScalarM Scalar := do
  let (p,h) ← parseScalar u x
  return ⟨u.cast x,p,h⟩

/-- Normalized linear form, in basis functions identified by IDs. -/
structure Basis where
  idx : Nat
  f : Expr
  deriving Inhabited, BEq, Hashable

inductive LC
  | cn (c : Poly)
  | tm (c : Poly) (a : Basis) (tail : LC) (e : Expr)
  deriving Inhabited, BEq, Hashable

def LC.e : LC → Expr
  | .cn c => call ``L.con #[c.e]
  | .tm _ _ _ e => e

structure Lin where
  raw : Expr
  p : LC
  eq : Expr
  deriving Inhabited

def Lin.con (x : Scalar) : Lin :=
  ⟨call ``L.con #[x.raw], .cn x.p, call ``L.conNorm #[x.raw,x.p.e,x.eq]⟩

def LC.cons (c : Poly) (a : Basis) (t : LC) : LC :=
  .tm c a t (call ``L.term #[c.e,a.f,t.e])

def Basis.val (a : Basis) : Lin :=
  ⟨call ``L.val #[a.f], .cons 1 a (.cn 0), call ``L.atom #[a.f]⟩

def LC.asLin (p : LC) : Lin :=
  ⟨p.e,p,mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``L.Lin) p.e⟩

partial def LC.add (x y : LC) : LC × Expr := Id.run do
  if x == .cn 0 then return (y, call ``L.zeroadd #[y.e])
  if y == .cn 0 then return (x, call ``L.add0 #[x.e])
  let left (c : Poly) (a : Basis) (t : LC) : LC × Expr :=
    let (s,h) := t.add y
    (.cons c a s, call ``L.addL #[c.e, a.f, t.e, y.e, s.e, h])
  let right (c : Poly) (a : Basis) (t : LC) : LC × Expr :=
    let (s,h) := x.add t
    (.cons c a s, call ``L.addR #[x.e, c.e, a.f, t.e, s.e, h])
  match x,y with
  | .cn c, .cn d =>
    let (e,p) := c.add d
    return (.cn e, call ``L.addCon #[c.e,d.e,e.e,p])
  | .tm c a t _, .cn _ => return left c a t
  | .cn _, .tm d b u _ => return right d b u
  | .tm c a t _, .tm d b u _ =>
    match compare a.idx b.idx with
    | .gt => return left c a t
    | .lt => return right d b u
    | .eq =>
      let (s,h) := t.add u
      let (e,p) := c.add d
      if e == 0 then
        return (s, call ``L.addCancel #[c.e,d.e,a.f,t.e,u.e,s.e,p,h])
      return (.cons e a s, call ``L.addBoth
        #[c.e,d.e,a.f,t.e,u.e,e.e,s.e,p,h])

def LC.scale (c : Poly) (x : LC) : LC × Expr :=
  if c == 0 then (.cn 0, call ``L.zeroScl #[x.e])
  else if c == 1 then (x, call ``L.oneScl #[x.e])
  else match x with
    | .cn d =>
      let (e,p) := c.mul d
      (.cn e, call ``L.sclCon #[c.e,d.e,e.e,p])
    | .tm d a t _ =>
      let (e,p) := c.mul d
      let (s,h) := t.scale c
      (.cons e a s, call ``L.scale #[c.e,d.e,a.f,t.e,e.e,s.e,p,h])

def Lin.add (x y : Lin) : Lin :=
  let (s,h) := x.p.add y.p
  ⟨call ``L.add #[x.raw,y.raw], s,
   call ``L.normalizeAdd #[x.raw,y.raw,x.p.e,y.p.e,s.e,x.eq,y.eq,h]⟩

def Lin.sub (x y : Lin) : Lin :=
  let (z,p) := y.p.scale (.cn (-1))
  let (s,h) := x.p.add z
  ⟨call ``L.sub #[x.raw,y.raw], s,
   call ``L.normalizeSub #[x.raw,y.raw,x.p.e,y.p.e,z.e,s.e,x.eq,y.eq,p,h]⟩

def Lin.scl (c : Scalar) (x : Lin) : Lin :=
  let (s,h) := x.p.scale c.p
  ⟨call ``L.scl #[c.raw,x.raw], s,
   call ``L.normalizeScl #[c.raw,x.raw,c.p.e,x.p.e,s.e,c.eq,x.eq,h]⟩

instance : Add Lin := ⟨Lin.add⟩
instance : Sub Lin := ⟨Lin.sub⟩

def LC.terms : LC → List (Poly × Basis)
  | .cn _ => []
  | .tm c a t _ => (c,a) :: t.terms

def LC.constant : LC → Poly
  | .cn c => c
  | .tm _ _ t _ => t.constant

def LC.coeff (a : Basis) : LC → Poly
  | .cn _ => 0
  | .tm c b t _ => if a == b then c else t.coeff a

/-- Componentwise maximum fallback. All basis functions are nonnegative. -/
def LC.joint (x y : LC) : ScalarM LC := do
  let c ← polyMax x.constant y.constant
  let bases := ((x.terms ++ y.terms).map Prod.snd).eraseDups.mergeSort (fun a b => a.idx ≤ b.idx)
  let mut p : LC := .cn c
  for a in bases do
    let k ← polyMax (x.coeff a) (y.coeff a)
    if k != 0 then p := .cons k a p
  return p

def LC.reasonable (x : LC) :=
  ok x.constant && x.terms.length ≤ 64 && x.terms.all (fun t => ok t.fst)
where ok (p : Poly) := p.terms.length ≤ 24 && p.reasonable

end
end BSD.Flat.Dim.Growth

end OAI.NumberTheory.BirchSwinnertonDyer
