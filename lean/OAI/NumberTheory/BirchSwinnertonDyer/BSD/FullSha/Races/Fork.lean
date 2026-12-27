module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Mag.Grade
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Scalar

/-!
Grade comparison engine for `races`.

A grade is typically a simple pair of real expressions (`leaf`). It can
also be a max or min, e.g., the maximum of grades as an upper bound for
a sum. We try to settle the order immediately; otherwise keep a fork.
Operations distribute across forks. Comparison is polarity-aware:
to bound below a max, we can use either child.

If scaling (exponentiation) has unknown sign, fork orientation can also
become unknown. We cap tree size to avoid exponential costs here.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

open Mag

@[expose] public section
noncomputable section
namespace F

def Fork (u d : Bool) (g a b : Grade) :=
  (g = a ∨ g = b) ∧
  (u = true → g ≤ a ∧ g ≤ b) ∧
  (d = true → a ≤ g ∧ b ≤ g)

lemma fork_min (a b : Grade) : Fork true false (min a b) a b :=
  ⟨min_choice .., fun _ => ⟨min_le_left .., min_le_right ..⟩, by simp⟩

lemma fork_max (a b : Grade) : Fork false true (max a b) a b :=
  ⟨max_choice .., by simp, fun _ => ⟨le_max_left .., le_max_right ..⟩⟩

inductive Mode | le | lt | fast

def Rel : Mode → Grade → Grade → Prop
  | .le => (· ≤ ·)
  | .lt => (· < ·)
  | .fast => (fast · < fast ·)


lemma leaf_fast (m : Mode) (a b c d : ℝ) (h : a < c) :
    Rel m (pair a b) (pair c d) := by
  cases m with
  | le => exact Prod.Lex.le_iff.mpr (.inl h)
  | lt => exact Prod.Lex.lt_iff.mpr (.inl h)
  | fast => exact h

lemma leaf_lt (a b c d : ℝ) (h : a ≤ c) (w : b < d) :
    Rel .lt (pair a b) (pair c d) :=
  Prod.Lex.lt_iff.mpr (h.lt_or_eq.imp_right fun e => ⟨e,w⟩)

lemma leaf_le (a b c d : ℝ) (h : a ≤ c) (w : b ≤ d) :
    Rel .le (pair a b) (pair c d) :=
  Prod.Lex.le_iff.mpr (h.lt_or_eq.imp_right fun e => ⟨e,w⟩)

lemma refl (g : Grade) : Rel .le g g := le_refl _

private lemma fast_mono : Monotone fast := by
  intro a b h
  rcases Prod.Lex.le_iff.mp h with t | ⟨e,_⟩
  · exact t.le
  · exact e.le

private lemma le_rel {m : Mode} {a b c : Grade} (h : a ≤ b) (w : Rel m b c) : Rel m a c := by
  cases m
  · exact h.trans w
  · exact h.trans_lt w
  · exact (fast_mono h).trans_lt w

private lemma rel_le {m : Mode} {a b c : Grade} (w : Rel m a b) (h : b ≤ c) : Rel m a c := by
  cases m
  · exact le_trans w h
  · exact lt_of_lt_of_le w h
  · exact lt_of_lt_of_le w (fast_mono h)


section
variable (m : Mode) (u d : Bool) (g a b : Grade) (hf : Fork u d g a b)
include hf

lemma l_both (t : Grade) (p : Rel m a t) (q : Rel m b t) : Rel m g t := by
  rcases hf.1 with rfl | rfl <;> assumption

lemma l_left (t : Grade) (f : u = true) (p : Rel m a t) : Rel m g t :=
  le_rel (hf.2.1 f).1 p

lemma l_right (t : Grade) (f : u = true) (p : Rel m b t) : Rel m g t :=
  le_rel (hf.2.1 f).2 p

lemma r_both (t : Grade) (p : Rel m t a) (q : Rel m t b) : Rel m t g := by
  rcases hf.1 with rfl | rfl <;> assumption

lemma r_left (t : Grade) (f : d = true) (p : Rel m t a) : Rel m t g :=
  rel_le p (hf.2.2 f).1

lemma r_right (t : Grade) (f : d = true) (p : Rel m t b) : Rel m t g :=
  rel_le p (hf.2.2 f).2

end

lemma min_lr (a b : Grade) (p : Rel .le a b) : min a b = a := min_eq_left p
lemma min_rl (a b : Grade) (p : Rel .le b a) : min a b = b := min_eq_right p
lemma max_lr (a b : Grade) (p : Rel .le a b) : max a b = b := max_eq_right p
lemma max_rl (a b : Grade) (p : Rel .le b a) : max a b = a := max_eq_left p
lemma grade_refl (a : Grade) : a = a := rfl


/-! Operations on forks. -/

private lemma plus_mono_l (t : Grade) : Monotone (fun g => plus g t) := by
  intro a b h
  apply Prod.Lex.le_iff.mpr
  simp only [plus, pair, fast, slow, ofLex_toLex]
  simpa using Prod.Lex.le_iff.mp h

private lemma plus_mono_r (t : Grade) : Monotone (plus t) := by
  intro a b h
  apply Prod.Lex.le_iff.mpr
  simp only [plus, pair, fast, slow, ofLex_toLex]
  simpa using Prod.Lex.le_iff.mp h

lemma scale_zero (g : Grade) : scale g 0 = pair 0 0 := by simp [scale]

private lemma scale_mono (t : ℝ) (ht : 0 ≤ t) : Monotone (fun g => scale g t) := by
  intro a b h
  rcases ht.eq_or_lt with rfl | p
  · simp [scale_zero]
  apply Prod.Lex.le_iff.mpr
  rcases Prod.Lex.le_iff.mp h with f | ⟨e,f⟩
  · exact .inl (mul_lt_mul_of_pos_right f p)
  · exact .inr ⟨congrArg (· * t) e, mul_le_mul_of_nonneg_right f ht⟩

private lemma scale_anti (t : ℝ) (ht : t ≤ 0) : Antitone (fun g => scale g t) := by
  intro a b h
  rcases ht.eq_or_lt with rfl | p
  · simp [scale_zero]
  apply Prod.Lex.le_iff.mpr
  rcases Prod.Lex.le_iff.mp h with f | ⟨e,f⟩
  · exact .inl (mul_lt_mul_of_neg_right f p)
  · exact .inr ⟨congrArg (· * t) e.symm, mul_le_mul_of_nonpos_right f ht⟩


section
variable (u d : Bool) (g a b : Grade) (hf : Fork u d g a b)
include hf

private lemma map (f : Grade → Grade) : f g = f a ∨ f g = f b :=
  hf.1.imp (congrArg f) (congrArg f)

private lemma mono (f : Grade → Grade) (hf' : Monotone f) (x y : Grade)
    (p : f a = x) (q : f b = y) : Fork u d (f g) x y := by
  subst x y
  exact ⟨map _ _ _ _ _ hf _,
    fun h => ⟨hf' (hf.2.1 h).1, hf' (hf.2.1 h).2⟩,
    fun h => ⟨hf' (hf.2.2 h).1, hf' (hf.2.2 h).2⟩⟩

lemma plus_l (t x y : Grade) (p : plus a t = x) (q : plus b t = y) :
    Fork u d (plus g t) x y :=
  mono _ _ _ _ _ hf _ (plus_mono_l t) _ _ p q

lemma plus_r (t x y : Grade) (p : plus t a = x) (q : plus t b = y) :
    Fork u d (plus t g) x y :=
  mono _ _ _ _ _ hf _ (plus_mono_r t) _ _ p q

lemma scale_pos (t : ℝ) (x y : Grade) (p : scale a t = x) (q : scale b t = y) (h : 0 ≤ t) :
    Fork u d (scale g t) x y :=
  mono _ _ _ _ _ hf _ (scale_mono t h) _ _ p q


lemma scale_neg (t : ℝ) (x y : Grade) (p : scale a t = x) (q : scale b t = y) (h : t ≤ 0) :
    Fork d u (scale g t) x y := by
  subst x y
  have m := scale_anti t h
  exact ⟨map _ _ _ _ _ hf (scale · t),
    fun v => ⟨m (hf.2.2 v).1, m (hf.2.2 v).2⟩,
    fun v => ⟨m (hf.2.1 v).1, m (hf.2.1 v).2⟩⟩

lemma scale_any (t : ℝ) (x y : Grade) (p : scale a t = x) (q : scale b t = y) :
    Fork false false (scale g t) x y := by
  subst x y
  exact ⟨map _ _ _ _ _ hf (scale · t), by simp⟩

end


/-! Leaf simplification. -/

lemma add0 (x : ℝ) : x + 0 = x := add_zero _
lemma zeroAdd (x : ℝ) : 0 + x = x := zero_add _
lemma zeroMul (x : ℝ) : 0 * x = 0 := zero_mul _
lemma oneMul (x : ℝ) : 1 * x = x := one_mul _
lemma plus_pair (a b c d x y : ℝ) (p : a+c=x) (q : b+d=y) :
    plus (pair a b) (pair c d) = pair x y := by subst x y; rfl
lemma scale_pair (a b t x y : ℝ) (p : a*t=x) (q : b*t=y) :
    scale (pair a b) t = pair x y := by subst x y; rfl
lemma plus_zero (g : Grade) : plus g (pair 0 0) = g := by simp [plus,pair,fast,slow]
lemma zero_plus (g : Grade) : plus (pair 0 0) g = g := by simp [plus,pair,fast,slow]
lemma scale_one (g : Grade) : scale g 1 = g := by simp [scale,pair,fast,slow]

end F
end
end

open Lean Meta Qq

public meta section

/-- Comparison mode. -/
inductive Mode | le | lt | fast
  deriving BEq

def Mode.expr : Mode → Expr
  | .le => mkConst ``F.Mode.le
  | .lt => mkConst ``F.Mode.lt
  | .fast => mkConst ``F.Mode.fast

/-- Tree of grade options with exact root `G.e`. `leaf` has expression
`pair f l`; `unknown` also terminal; fork has proof of `F.Fork`. -/
inductive G
  | leaf (f l : Expr)
  | fork (e : Expr) (u d : Bool) (a b : G) (pf : Expr) (size : Nat)
  | unknown (e : Expr)
  deriving Inhabited


namespace G

def e : G → Expr
  | .leaf f l => call ``pair #[f,l]
  | .fork t .. | .unknown t => t

def size : G → Nat
  | .fork _ _ _ _ _ _ n => n
  | _ => 1

def limit := 32

private structure Branch where
  root : Expr
  u : Bool
  d : Bool
  a : G
  b : G
  pf : Expr

private def branch? : G → Option Branch
  | .fork t u d a b pf _ => some ⟨t,u,d,a,b,pf⟩
  | _ => none

private def Branch.args (br : Branch) : Array Expr :=
  #[boolE br.u, boolE br.d, br.root, br.a.e, br.b.e, br.pf]

private def cmpLeaf (m : Mode) (a b c d : Expr) : ScalarM (Option Expr) := do
  let some h ← Scalar.compare? a c | return none
  if h.cmp == .lt then return some (call ``F.leaf_fast #[m.expr,a,b,c,d,h.pf])
  if m == .fast then return none
  let some l ← Scalar.compare? b d | return none
  if m == .le then return some (call ``F.leaf_le #[a,b,c,d,h.le a c,l.le b d])
  if l.cmp == .lt then return some (call ``F.leaf_lt #[a,b,c,d,h.le a c,l.pf])
  return none


/-- Try to prove `F.Rel m x y` (defeq ≤, <, or fast-<). -/
partial def cmp (m : Mode) (x y : G) : ScalarM (Option Expr) := do
  Core.checkSystem "races grade comparison"
  if x.e == y.e then
    return if m == .le then some (call ``F.refl #[x.e]) else none

  -- Do AND-splits in preference to OR-splits.
  let l := x.branch?
  let r := y.branch?
  if let some b := l then
    if !b.u || r.all (·.d) then return ← split true b y
  if let some b := r then return ← split false b x

  match x,y with
  | .leaf a b, .leaf c d => cmpLeaf m a b c d
  | _,_ => return none
where
  split (left : Bool) (b : Branch) (t : G) : ScalarM (Option Expr) := do
    let args := #[m.expr] ++ b.args ++ #[t.e]
    let go z := if left then cmp m z t else cmp m t z
    if (if left then b.u else b.d) then
      if let some h ← go b.a then
        return some (call (if left then ``F.l_left else ``F.r_left)
          (args ++ #[boolRefl,h]))
      let some h ← go b.b | return none
      return some (call (if left then ``F.l_right else ``F.r_right)
        (args ++ #[boolRefl,h]))
    let some h ← go b.a | return none
    let some w ← go b.b | return none
    return some (call (if left then ``F.l_both else ``F.r_both) (args ++ #[h,w]))


/-!
Grade operations return the new grade and a proof
`rawOperation = new.e`. This is used to simplify leaves
and to collapse forks where possible.
-/

def zero : G := .leaf zeroR zeroR

private def unchanged (a : G) : G × Expr :=
  (a, call ``F.grade_refl #[a.e])

private def mkFork (t : Expr) (u d : Bool) (a b : G) (pf : Expr) : G × Expr :=
  let n := a.size + b.size
  unchanged <| if n > limit then .unknown t else .fork t u d a b pf n

private def joinE (small : Bool) (x y : Q(Grade)) : Expr :=
  if small then q(min $x $y) else q(max $x $y)

/-- Min if `small`, else max. -/
def join (small : Bool) (x y : G) : ScalarM (G × Expr) := do
  if let some h ← cmp .le x y then
    return ((if small then x else y),
      call (if small then ``F.min_lr else ``F.max_lr) #[x.e,y.e,h])
  if let some h ← cmp .le y x then
    return ((if small then y else x),
      call (if small then ``F.min_rl else ``F.max_rl) #[x.e,y.e,h])
  return mkFork (joinE small x.e y.e) small (!small) x y
    (call (if small then ``F.fork_min else ``F.fork_max) #[x.e,y.e])

private def raw (x : Expr) : Expr × Expr := (x, call ``P.refl #[x])

private def leafAdd (x y : Expr) : Expr × Expr :=
  if x == zeroR then (y, call ``F.zeroAdd #[y])
  else if y == zeroR then (x, call ``F.add0 #[x])
  else raw (addR x y)


private def leafMul (x t : Expr) : Expr × Expr :=
  if x == zeroR then (zeroR, call ``F.zeroMul #[t])
  else if x == oneR then (t, call ``F.oneMul #[t])
  else raw (mulR x t)

partial def add (x y : G) : G × Expr := Id.run do
  if x.e == zero.e then return (y, call ``F.zero_plus #[y.e])
  if y.e == zero.e then return (x, call ``F.plus_zero #[x.e])
  let z := call ``plus #[x.e,y.e]
  if x.size * y.size > limit then return unchanged (.unknown z)
  if let some b := x.branch? then return split z b y true
  if let some b := y.branch? then return split z b x false
  match x,y with
  | .leaf a b, .leaf c d =>
    let (f,p) := leafAdd a c
    let (l,q) := leafAdd b d
    return (.leaf f l, call ``F.plus_pair #[a,b,c,d,f,l,p,q])
  | _,_ => return unchanged (.unknown z)
where
  split (z : Expr) (br : Branch) (t : G) (left : Bool) : G × Expr :=
    let go g := if left then add g t else add t g
    let (a,p) := go br.a
    let (b,q) := go br.b
    mkFork z br.u br.d a b
      (call (if left then ``F.plus_l else ``F.plus_r)
        (br.args ++ #[t.e,a.e,b.e,p,q]))


partial def mul (x : G) (t : Expr) : ScalarM (G × Expr) := do
  if t == zeroR then return (zero, call ``F.scale_zero #[x.e])
  if t == oneR then return (x, call ``F.scale_one #[x.e])
  if let .leaf a b := x then
    let (f,p) := leafMul a t
    let (l,q) := leafMul b t
    return (.leaf f l, call ``F.scale_pair #[a,b,t,f,l,p,q])
  let z := call ``scale #[x.e,t]
  let some br := x.branch? | return unchanged (.unknown z)
  let (a,p) ← mul br.a t
  let (b,q) ← mul br.b t
  let args := br.args ++ #[t,a.e,b.e,p,q]
  if let some h ← Scalar.compare? zeroR t then
    return mkFork z br.u br.d a b
      (call ``F.scale_pos (args.push (h.le zeroR t)))
  if let some h ← Scalar.compare? t zeroR then
    return mkFork z br.d br.u a b
      (call ``F.scale_neg (args.push (h.le t zeroR)))
  return mkFork z false false a b (call ``F.scale_any args)

end G
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
