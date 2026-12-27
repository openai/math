module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Fork

/-!
Magnitude expressions, signed endpoints, gate request generation
for `races`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

open Mag

public section
namespace I

lemma via_inv (x y : ℝ) (h : x ^ (-1:ℝ) = y) : x⁻¹ = y :=
  (Real.rpow_neg_one x).symm.trans h

lemma min_self' (x : ℝ) : min x x = x := min_self _
lemma max_self' (x : ℝ) : max x x = x := max_self _

end I
end

open Lean Meta Qq

public meta section

structure Pt where
  k : Expr
  s : Expr
  deriving Inhabited

/-- A positive magnitude. In `mag s g a`, the grade `g` and amplitude
`a` can use parameters fixed before the stage frame (including k itself),
but **not** s (or local variables introduced after s). -/
structure M where
  pt : Pt
  g : G
  a : Expr
  deriving Inhabited

inductive Tip
  | hi (m : M)
  | zero
  | lo (m : M)
  deriving Inhabited

/-- Certified upper bound on a real x, i.e. proof of `x ≤ tip`.
Unlike grade and amplitude, x and the proof can freely depend on
the current point s and on later variables. Proofs may also use gate and knob
request placeholders, filled in (if used) at the end of the tactic. -/
structure Cert where
  tip : Tip
  pf : Expr
  deriving Inhabited

/-- Optional certificates for x and -x. -/
structure Box where
  x : Expr
  up : Option Cert := none
  dn : Option Cert := none
  deriving Inhabited

structure StageState where
  pt : Pt
  cutoff : Nat
  requests : Std.HashMap Expr MVarId := ∅
  hints : Std.HashMap Expr Box := ∅
  memo : Std.HashMap Expr Box := ∅

abbrev StageM := StateRefT StageState ScalarM


def Pt.ok (p : Pt) (gate : Expr) := call ``Gate.ok #[p.k,gate,p.s]

def askGate (gate : Expr) : StageM Expr := do
  if let some m := (← get).requests[gate]? then return mkMVar m
  let h ← mkFreshExprMVar (some ((← get).pt.ok gate)) .syntheticOpaque
  modify fun s => {s with requests := s.requests.insert gate h.mvarId!}
  return h

namespace M

private def data (m : M) := #[m.g.e,m.a]
def args (m : M) := #[m.pt.k,m.pt.s,m.g.e,m.a]
def v (m : M) := call ``mag m.args
def pos (m : M) := call ``Mag.pos m.args

def one (p : Pt) : M := ⟨p, .zero, mkConst ``Amp.one⟩
def constant (p : Pt) (x : Expr) : M := ⟨p, .zero, call ``Amp.exactOf #[x]⟩

private def gate (m n : M) : StageM Expr :=
  askGate (call ``Gate.cmp (#[m.pt.k] ++ m.data ++ n.data))

/-- If we can prove g < h, get strict inequality of magnitudes (via gate). -/
def strict? (m n : M) : StageM (Option Expr) := do
  let some h ← G.cmp .lt m.g n.g | return none
  return some (call ``Mag.strict (m.args ++ n.data ++ #[← gate m n, h]))

-- Operations return new magnitude with equality, e.g.
-- m.v * n.v = result.v

def double (m : M) : M × Expr :=
  (⟨m.pt, m.g, call ``Amp.double #[m.a]⟩, call ``double_mag m.args)

def half (m : M) : M × Expr :=
  (⟨m.pt, m.g, call ``Amp.half #[m.a]⟩, call ``half_mag m.args)


def mul (m n : M) : M × Expr :=
  let (g,h) := m.g.add n.g
  (⟨m.pt,g,call ``Amp.mul #[m.a,n.a]⟩,
   call ``mul_mag (m.args ++ n.data ++ #[g.e,h]))

def pow (m : M) (t : Expr) : StageM (M × Expr) := do
  let (g,h) ← m.g.mul t
  return (⟨m.pt,g,call ``Amp.pow #[m.a,t]⟩,
    call ``pow_mag (m.args ++ #[t,g.e,h]))

def inv (m : M) : StageM (M × Expr) := do
  let (n,h) ← m.pow (negR oneR)
  return (n, call ``I.via_inv #[m.v,n.v,h])

def join (small : Bool) (m n : M) : StageM (M × Expr) := do
  if m.v == n.v then
    return (m, call (if small then ``I.min_self' else ``I.max_self') #[m.v])
  let (g,h) ← G.join small m.g n.g
  let a := call (if small then ``Amp.lower else ``Amp.upper) (m.data ++ n.data)
  return (⟨m.pt,g,a⟩, call (if small then ``min_mag else ``max_mag)
    (m.args ++ n.data ++ #[← gate m n, g.e,h]))

end M


def Tip.v : Tip → Expr
  | .hi m => m.v
  | .lo m => negR m.v
  | .zero => zeroR

def Cert.v (c : Cert) := c.tip.v
end

/-! Signed endpoints. -/

public section
namespace I

lemma lo_np (x : ℝ) (p : 0 < x) : -x ≤ 0 := neg_nonpos.mpr p.le

lemma min_neg (x y z : ℝ) (h : max x y = z) :
    min (-x) (-y) = -z := by rw [← h, min_neg_neg]
lemma max_neg (x y z : ℝ) (h : min x y = z) :
    max (-x) (-y) = -z := by rw [← h, max_neg_neg]

lemma trans (x y z : ℝ) : x ≤ y → y ≤ z → x ≤ z := le_trans
lemma refl (x : ℝ) : x ≤ x := le_rfl

lemma add0 (x : ℝ) : x + 0 ≤ x := (add_zero _).le
lemma zeroAdd (x : ℝ) : 0 + x ≤ x := (zero_add _).le

lemma addHi (x y z t : ℝ) (h : max x y = z) (e : z + z = t) : x + y ≤ t := by
  subst z t
  exact add_le_add (le_max_left ..) (le_max_right ..)

lemma addLo (x y z : ℝ) (h : max x y = z) (px : 0 < x) (py : 0 < y) :
    -x + -y ≤ -z := by
  rw [← neg_add, ← h, neg_le_neg_iff]
  exact max_le (le_add_of_nonneg_right py.le) (le_add_of_nonneg_left px.le)


lemma addMixed (x y : ℝ) (p : 0 < y) : x + -y ≤ x :=
  add_le_of_nonpos_right (neg_nonpos.mpr p.le)

lemma addMixedAway (x y z : ℝ) (e : y/2 = z) (h : x < z) :
    x + -y ≤ -z := by linarith

lemma addSwap (x y z : ℝ) (h : x+y ≤ z) : y+x ≤ z := (add_comm y x).trans_le h

end I
end

public meta section
namespace Tip

private def lo_np (m : M) := call ``I.lo_np #[m.v,m.pos]
private def hi_nn (m : M) := call ``P.lt_le #[zeroR,m.v,m.pos]
private def lo_hi (m n : M) := call ``I.trans #[negR m.v,zeroR,n.v,lo_np m,hi_nn n]

def np? : Tip → Option Expr
  | .lo m => some (lo_np m)
  | .zero => some (call ``I.refl #[zeroR])
  | .hi _ => none


def join (small : Bool) (x y : Tip) : StageM (Tip × Expr) := do
  let lr h := ((if small then x else y),
    call (if small then ``P.minLR else ``P.maxLR) #[x.v,y.v,h])
  let rl h := ((if small then y else x),
    call (if small then ``P.minRL else ``P.maxRL) #[x.v,y.v,h])
  match x,y with
  | .hi m, .hi n =>
    let (z,h) ← M.join small m n
    return (.hi z,h)
  | .lo m, .lo n =>
    let (z,h) ← M.join (!small) m n
    return (.lo z, call (if small then ``I.min_neg else ``I.max_neg) #[m.v,n.v,z.v,h])
  | .lo m, .hi n => return lr (lo_hi m n)
  | .hi n, .lo m => return rl (lo_hi m n)
  | .lo m, .zero => return lr (lo_np m)
  | .zero, .lo m => return rl (lo_np m)
  | .zero, .hi m => return lr (hi_nn m)
  | .hi m, .zero => return rl (hi_nn m)
  | .zero, .zero => return lr (call ``I.refl #[zeroR])

private def mixed (m n : M) : StageM Cert := do
  let (g,p) := n.half
  if let some h ← m.strict? g then
    return ⟨.lo g, call ``I.addMixedAway #[m.v,n.v,g.v,p,h]⟩
  return ⟨.hi m, call ``I.addMixed #[m.v,n.v,n.pos]⟩


/-- Bound x+y, exploiting signs and dominance. -/
def add (x y : Tip) : StageM Cert := do
  match x,y with
  | _, .zero => return ⟨x, call ``I.add0 #[x.v]⟩
  | .zero, _ => return ⟨y, call ``I.zeroAdd #[y.v]⟩
  | .hi m, .hi n =>
    let (g,p) ← M.join false m n
    let (t,q) := g.double
    return ⟨.hi t, call ``I.addHi #[m.v,n.v,g.v,t.v,p,q]⟩
  | .lo m, .lo n =>
    let (g,p) ← M.join false m n
    return ⟨.lo g, call ``I.addLo #[m.v,n.v,g.v,p,m.pos,n.pos]⟩
  | .hi m, .lo n => mixed m n
  | .lo m, .hi n =>
    let c ← mixed n m
    return ⟨c.tip, call ``I.addSwap #[y.v,x.v,c.v,c.pf]⟩

end Tip
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
