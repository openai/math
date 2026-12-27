module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Magnitude

/-!
Interval arithmetic with signed magnitude certificates for `races`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

public section
namespace I

lemma neg_le (x y : ℝ) (h : x ≤ y) : -y ≤ -x := neg_le_neg h
lemma neg_eq (x y : ℝ) (h : x = y) : -x = -y := congrArg Neg.neg h
lemma symm (x y : ℝ) (h : x = y) : y = x := h.symm
lemma nn_np (x : ℝ) (h : 0 ≤ x) : -x ≤ 0 := neg_nonpos.mpr h
lemma np_nn (x : ℝ) (h : -x ≤ 0) : 0 ≤ x := neg_nonpos.mp h
lemma negneg (x : ℝ) : - -x ≤ x := (neg_neg x).le
lemma neg0 : -(0:ℝ) ≤ 0 := (neg_zero).le
lemma both_zero (x : ℝ) (h : x ≤ 0) (g : 0 ≤ x) : x = 0 := h.antisymm g

lemma away_neg (x m : ℝ) (h : x ≤ -m) (p : 0 < m) : x < 0 :=
  h.trans_lt (neg_neg_of_pos p)
lemma away_pos (x m : ℝ) (h : -x ≤ -m) (p : 0 < m) : 0 < x :=
  p.trans_le (neg_le_neg_iff.mp h)

lemma better (x s t u : ℝ) (h : x ≤ s) (g : x ≤ t) (e : min s t = u) : x ≤ u :=
  (le_min h g).trans_eq e


lemma add (x y s t : ℝ) (h : x ≤ s) (g : y ≤ t) : x+y ≤ s+t := add_le_add h g
lemma negAdd (x y : ℝ) : -(x+y) ≤ -x + -y := (neg_add x y).le
lemma sub (x y : ℝ) : x-y = x + -y := sub_eq_add_neg ..

lemma maximum (x y s t u : ℝ) (h : x ≤ s) (g : y ≤ t) (e : max s t = u) :
    max x y ≤ u := (max_le_max h g).trans_eq e
lemma negMaxL (x y : ℝ) : -max x y ≤ -x := neg_le_neg (le_max_left ..)
lemma negMaxR (x y : ℝ) : -max x y ≤ -y := neg_le_neg (le_max_right ..)
lemma minimum (x y : ℝ) : min x y = -max (-x) (-y) := by rw [max_neg_neg, neg_neg]
lemma absolute (x : ℝ) : |x| = max x (-x) := rfl

-- Product via clipping.
lemma clipL (x y : ℝ) (h : x ≤ 0) : max x 0 * max y 0 ≤ 0 := by
  rw [max_eq_right h, zero_mul]
lemma clipR (x y : ℝ) (h : y ≤ 0) : max x 0 * max y 0 ≤ 0 := by
  rw [max_eq_right h, mul_zero]
lemma clipMul (x y s t u : ℝ) (h : x ≤ s) (g : y ≤ t) (p : 0 < s) (q : 0 < t)
    (e : s * t = u) : max x 0 * max y 0 ≤ u :=
  (mul_le_mul (max_le h p.le) (max_le g q.le) (le_max_right ..) p.le).trans_eq e


lemma via_clip (x y : ℝ) :
    x * y ≤ max (max x 0 * max y 0) (max (-x) 0 * max (-y) 0) := by
  rcases le_total 0 y with h | h
  · exact (mul_le_mul (le_max_left ..) (le_max_left ..) h
      (le_max_right ..)).trans (le_max_left ..)
  · rw [← neg_mul_neg x y]
    exact (mul_le_mul (le_max_left ..) (le_max_left ..) (neg_nonneg.mpr h)
      (le_max_right ..)).trans (le_max_right ..)

lemma mul_away (x y s t u : ℝ) (h : x ≤ -s) (g : -y ≤ -t) (p : 0 < s) (q : 0 < t)
    (e : s * t = u) : x * y ≤ -u := by
  apply le_neg_of_le_neg
  rw [← neg_mul, ← e]
  have f := le_neg_of_le_neg h
  exact mul_le_mul f (neg_le_neg_iff.mp g) q.le (p.le.trans f)

lemma mul_swap (x y : ℝ) : x*y ≤ y*x := (mul_comm ..).le
lemma negMul (x y : ℝ) : -(x*y) ≤ -x * y := (neg_mul ..).ge

end I
end

open Lean Meta Qq

public meta section


def eqLe (x y h : Expr) := call ``P.eq_le #[x,y,h]
def eqSymm (x y h : Expr) := call ``I.symm #[x,y,h]
def absR (x : Q(ℝ)) : Expr := q(|$x|)

namespace Cert

/-- Transport along x ≤ y. -/
def via (x y h : Expr) (b : Cert) : Cert :=
  ⟨b.tip, call ``I.trans #[x,y,b.v,h,b.pf]⟩

def np? (x : Expr) (c : Cert) : Option Expr := do
  if let .zero := c.tip then return c.pf
  let p ← c.tip.np?
  return call ``I.trans #[x,c.v,zeroR,c.pf,p]

def lo? (c : Cert) : Option (M × Expr) :=
  if let .lo m := c.tip then some (m,c.pf) else none

def hi? (c : Cert) : Option (M × Expr) :=
  if let .hi m := c.tip then some (m,c.pf) else none

def nn (x h : Expr) : Cert :=
  ⟨.zero, call ``I.nn_np #[x,h]⟩


private def rank (c : Cert) : Nat :=
  match c.tip with
  | .lo .. => 0
  | .zero => 1
  | .hi .. => 2

private def grade? (c : Cert) : Option Expr :=
  match c.tip with
  | .zero => none
  | .hi m | .lo m => some m.g.e

/-- Combine two bounds. If tied (sign and syntactic grade), prefers a. -/
def better (x : Expr) (a? b? : Option Cert) : StageM (Option Cert) := do
  let some a := a? | return b?
  let some b := b? | return a?
  if b.rank < a.rank then return b?
  if a.rank < b.rank || a.grade? == b.grade? then return a?
  let (t,h) ← Tip.join true a.tip b.tip
  return some ⟨t, call ``I.better #[x,a.v,b.v,t.v,a.pf,b.pf,h]⟩

def maximum (x y : Expr) (a b : Cert) : StageM Cert := do
  let (t,h) ← Tip.join false a.tip b.tip
  return ⟨t, call ``I.maximum #[x,y,a.v,b.v,t.v,a.pf,b.pf,h]⟩

def add (x y : Expr) (a? b? : Option Cert) : StageM (Option Cert) := do
  let some a := a? | return none
  let some b := b? | return none
  let h := call ``I.add #[x,y,a.v,b.v,a.pf,b.pf]
  return some (via (addR x y) (addR a.v b.v) h (← a.tip.add b.tip))

end Cert


namespace Box

def nx (b : Box) := negR b.x

def unknown (x : Expr) : Box := {x}

def zero : Box :=
  ⟨zeroR, some ⟨.zero,call ``I.refl #[zeroR]⟩, some ⟨.zero,mkConst ``I.neg0⟩⟩

def exactMag (x : Expr) (m : M) (h : Expr) : Box :=
  let p := eqLe x m.v h
  let q := eqLe (negR x) (negR m.v) (call ``I.neg_eq #[x,m.v,h])
  ⟨x,some ⟨.hi m,p⟩,some ⟨.lo m,q⟩⟩

def one (p : Pt) : Box :=
  exactMag oneR (.one p) (call ``Mag.exact_one #[p.k,p.s])

def nn (x h : Expr) : Box :=
  ⟨x,none,some (.nn x h)⟩

def np? (b : Box) : Option Expr :=
  b.up.bind (Cert.np? b.x)

def nn? (b : Box) : Option Expr := do
  let p ← b.dn.bind (Cert.np? b.nx)
  return call ``I.np_nn #[b.x,p]

def zero? (b : Box) : Option Expr := do
  return call ``I.both_zero #[b.x,← b.np?,← b.nn?]

def neg? (b : Box) : Option Expr := do
  let (m,p) ← b.up.bind Cert.lo?
  return call ``I.away_neg #[b.x,m.v,p,m.pos]

def pos? (b : Box) : Option Expr := do
  let (m,p) ← b.dn.bind Cert.lo?
  return call ``I.away_pos #[b.x,m.v,p,m.pos]


/-- Get upper bound for y given y ≤ x. -/
def upper (y h : Expr) (b : Box) : Option Cert :=
  b.up.map (Cert.via y b.x h)

/-- Get lower bound for y given x ≤ y. -/
def lower (y h : Expr) (b : Box) : Option Cert :=
  b.dn.map (Cert.via (negR y) b.nx (call ``I.neg_le #[b.x,y,h]))

/-- Along y = x. -/
def via (y h : Expr) (b : Box) : Box :=
  ⟨y, b.upper y (eqLe y b.x h), b.lower y (eqLe b.x y (eqSymm y b.x h))⟩

def better (a b : Box) : StageM Box := do
  return ⟨a.x, ← Cert.better a.x a.up b.up, ← Cert.better a.nx a.dn b.dn⟩

def neg (a : Box) : Box :=
  ⟨a.nx, a.dn, a.upper (negR a.nx) (call ``I.negneg #[a.x])⟩

def add (a b : Box) : StageM Box := do
  let x := addR a.x b.x
  let up ← Cert.add a.x b.x a.up b.up
  let dn ← Cert.add a.nx b.nx a.dn b.dn
  let p := call ``I.negAdd #[a.x,b.x]
  return ⟨x, up, dn.map (Cert.via (negR x) (addR a.nx b.nx) p)⟩

def sub (a b : Box) : StageM Box := do
  return via (subR a.x b.x) (call ``I.sub #[a.x,b.x]) (← a.add b.neg)


def max (a b : Box) : StageM Box := do
  let x := maxR a.x b.x
  let dn ← Cert.better (negR x)
    (a.dn.map (Cert.via (negR x) a.nx (call ``I.negMaxL #[a.x,b.x])))
    (b.dn.map (Cert.via (negR x) b.nx (call ``I.negMaxR #[a.x,b.x])))
  if let (some c,some d) := (a.up,b.up) then
    return ⟨x,some (← Cert.maximum a.x b.x c d),dn⟩
  return ⟨x,none,dn⟩

def min (a b : Box) : StageM Box := do
  return via (minR a.x b.x) (call ``I.minimum #[a.x,b.x]) (← a.neg.max b.neg).neg

def abs (a : Box) : StageM Box := do
  let y := absR a.x
  (via y (call ``I.absolute #[a.x]) (← a.max a.neg)).better
    (.nn y (call ``P.absNN #[a.x]))

private def clipped (x y : Expr) := mulR (maxR x zeroR) (maxR y zeroR)

private def clip? (x y : Expr) (a b : Option Cert) : Option Cert := do
  if let some h := a.bind (Cert.np? x) then return ⟨.zero,call ``I.clipL #[x,y,h]⟩
  if let some h := b.bind (Cert.np? y) then return ⟨.zero,call ``I.clipR #[x,y,h]⟩
  let (m,p) ← a.bind Cert.hi?
  let (n,q) ← b.bind Cert.hi?
  let (u,e) := m.mul n
  return ⟨.hi u, call ``I.clipMul #[x,y,m.v,n.v,u.v,p,q,m.pos,n.pos,e]⟩


private def mulAway? (a b : Box) : Option Cert := do
  let (m,p) ← a.up.bind Cert.lo?
  let (n,q) ← b.dn.bind Cert.lo?
  let (u,e) := m.mul n
  return ⟨.lo u, call ``I.mul_away #[a.x,b.x,m.v,n.v,u.v,p,q,m.pos,n.pos,e]⟩

private def mulUp (a b : Box) : StageM (Option Cert) := do
  let x := mulR a.x b.x
  if let some c := mulAway? a b then return some c
  if let some c := mulAway? b a then
    return some (Cert.via x (mulR b.x a.x) (call ``I.mul_swap #[a.x,b.x]) c)
  let some c := clip? a.x b.x a.up b.up | return none
  let some d := clip? a.nx b.nx a.dn b.dn | return none
  let u := clipped a.x b.x
  let v := clipped a.nx b.nx
  return some (Cert.via x (maxR u v) (call ``I.via_clip #[a.x,b.x])
    (← Cert.maximum u v c d))

def mul (a b : Box) : StageM Box := do
  let x := mulR a.x b.x
  let up ← mulUp a b
  let dn ← mulUp a.neg b
  let p := call ``I.negMul #[a.x,b.x]
  return ⟨x,up,dn.map (Cert.via (negR x) (mulR a.nx b.x) p)⟩

end Box
end

public section
namespace I

lemma inv_np (x : ℝ) (h : x ≤ 0) : x⁻¹ ≤ 0 := inv_nonpos.mpr h

lemma inv_hi (x m n : ℝ) (p : 0 < m) (h : -x ≤ -m) (e : m⁻¹ = n) : x⁻¹ ≤ n :=
  (inv_anti₀ p (neg_le_neg_iff.mp h)).trans_eq e

lemma inv_lo (x m n : ℝ) (p : x < 0) (h : -x ≤ m) (e : m⁻¹ = n) : x⁻¹ ≤ -n := by
  apply le_neg_of_le_neg
  rw [← inv_neg, ← e]
  exact inv_anti₀ (neg_pos.mpr p) h

lemma negInv (x : ℝ) : -x⁻¹ ≤ (-x)⁻¹ := inv_neg.ge

end I
end

public meta section
namespace Box

private def invUp (a : Box) : StageM (Option Cert) := do
  if let some h := a.np? then
    if let (some p,some (m,q)) := (a.neg?,a.dn.bind Cert.hi?) then
      let (n,e) ← m.inv
      return some ⟨.lo n, call ``I.inv_lo #[a.x,m.v,n.v,p,q,e]⟩
    return some ⟨.zero, call ``I.inv_np #[a.x,h]⟩
  let some (m,p) := a.dn.bind Cert.lo? | return none
  let (n,e) ← m.inv
  return some ⟨.hi n, call ``I.inv_hi #[a.x,m.v,n.v,m.pos,p,e]⟩


def inv (a : Box) : StageM Box := do
  let x := invR a.x
  let up ← invUp a
  let dn ← invUp a.neg
  return ⟨x,up,dn.map (Cert.via (negR x) (invR a.nx) (call ``I.negInv #[a.x]))⟩

end Box
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
