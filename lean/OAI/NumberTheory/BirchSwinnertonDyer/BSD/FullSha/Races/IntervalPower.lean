module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Interval

/-!
Powers and logarithms in the interval arithmetic for `races`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

public section
namespace I
open Real


lemma rpow_nn (x t : ℝ) (h : 0 ≤ x) : 0 ≤ x ^ t := rpow_nonneg h t

lemma rpow_exact (x t m n : ℝ) (p : x ≤ m) (q : -x ≤ -m) (e : m ^ t = n) :
    x ^ t = n := by rw [p.antisymm (neg_le_neg_iff.mp q), e]

lemma rpow_inc_up (x t m n : ℝ) (s : 0 ≤ t) (p : x ≤ m) (e : m ^ t = n) (h : 0 ≤ x) :
    x ^ t ≤ n :=
  (rpow_le_rpow h p s).trans_eq e

lemma rpow_inc_dn (x t m n : ℝ) (s : 0 ≤ t) (p : -x ≤ -m) (e : m ^ t = n) (h : 0 < m) :
    -(x ^ t) ≤ -n := by
  rw [← e]; exact neg_le_neg (rpow_le_rpow h.le (neg_le_neg_iff.mp p) s)

lemma rpow_dec_up (x t m n : ℝ) (s : t ≤ 0) (p : -x ≤ -m) (e : m ^ t = n) (h : 0 < m) :
    x ^ t ≤ n :=
  (rpow_le_rpow_of_nonpos h (neg_le_neg_iff.mp p) s).trans_eq e

lemma rpow_dec_dn (x t m n : ℝ) (s : t ≤ 0) (p : x ≤ m) (e : m ^ t = n) (h : 0 < x) :
    -(x ^ t) ≤ -n := by
  rw [← e]; exact neg_le_neg (rpow_le_rpow_of_nonpos h p s)


lemma rpow_any_up (x t a b c d : ℝ) (p : x ≤ a) (q : -x ≤ -b)
    (e : a ^ t = c) (f : b ^ t = d) (h : 0 < b) (z : ℝ) (g : max c d = z) :
    x ^ t ≤ z := by
  subst z
  rcases le_total 0 t with s | s
  · exact (rpow_inc_up _ _ _ _ s p e (h.le.trans (neg_le_neg_iff.mp q))).trans
      (le_max_left ..)
  · exact (rpow_dec_up _ _ _ _ s q f h).trans (le_max_right ..)

lemma rpow_any_dn (x t a b c d : ℝ) (p : x ≤ a) (q : -x ≤ -b)
    (e : a ^ t = c) (f : b ^ t = d) (h : 0 < b) (z : ℝ) (g : min c d = z) :
    -(x ^ t) ≤ -z := by
  subst z
  rcases le_total 0 t with s | s
  · exact (rpow_inc_dn _ _ _ _ s q f h).trans (neg_le_neg (min_le_right ..))
  · exact (rpow_dec_dn _ _ _ _ s p e (h.trans_le (neg_le_neg_iff.mp q))).trans
      (neg_le_neg (min_le_left ..))

lemma rpow_zero_base (x t : ℝ) (h : x = 0) : x ^ t ≤ 1 := by
  by_cases ht : t = 0
  · rw [ht,rpow_zero]
  · rw [h,zero_rpow ht]; exact zero_le_one

lemma rpow_zero_pos (x t : ℝ) (h : x = 0) (s : 0 < t) : x ^ t = 0 := by
  rw [h,zero_rpow s.ne']

lemma rpow_zero_neg (x t : ℝ) (h : x = 0) (s : t < 0) : x ^ t = 0 := by
  rw [h,zero_rpow s.ne]


lemma rpow_abs_nn (x t : ℝ) (h : 0 ≤ x) : x ^ t = |x| ^ t := by rw [abs_of_nonneg h]

lemma rpow_abs_up (x t : ℝ) : x ^ t ≤ |x| ^ t :=
  (le_abs_self _).trans (abs_rpow_le_abs_rpow ..)
lemma rpow_abs_dn (x t : ℝ) : -(x ^ t) ≤ |x| ^ t :=
  (neg_le_abs _).trans (abs_rpow_le_abs_rpow ..)

lemma rpow_even (x t : ℝ) (n : ℕ) (e : t = ((n+n : ℕ):ℝ)) :
    x ^ t = |x| ^ t := by
  have h : Even (n+n) := ⟨n,rfl⟩
  rw [e, rpow_natCast, rpow_natCast, h.pow_abs]

lemma rpow_odd (x t : ℝ) (n : ℕ) (e : t = ((2*n+1 : ℕ):ℝ)) (p : x ≤ 0) :
    x ^ t = -(|x| ^ t) := by
  have h : Odd (2*n+1) := ⟨n,rfl⟩
  rw [e, rpow_natCast, rpow_natCast, abs_of_nonpos p, h.neg_pow, neg_neg]

lemma rpow_zero_exp (x t : ℝ) (h : 0 = t) : x ^ t = 1 := by rw [← h, rpow_zero]

lemma log_zero_base (x : ℝ) (h : x = 0) : log x = 0 := by rw [h, log_zero]
lemma log_eq (x : ℝ) : log x = log |x| := (log_abs x).symm
end I
end


open Lean Meta Qq

public meta section

def powR (x t : Q(ℝ)) : Expr := q($x ^ $t)
def logR (x : Q(ℝ)) : Expr := q(Real.log $x)

namespace Box

private inductive ExpSign
  | zero (pf : Expr)
  | plus (pf : Expr) (strict : Option Expr)
  | minus (pf : Expr) (strict : Option Expr)
  | unknown

private def expSign (t : Expr) : ScalarM ExpSign := do
  let pos := (← get).db.get? t
  if let some s := pos then
    if s.strict then return .plus (s.weaken t) (some s.pf)
  if let some e ← Scalar.compare? zeroR t then
    if e.cmp == .eq then return .zero e.pf
    return .plus (e.le zeroR t) (if e.cmp == .lt then some e.pf else none)
  if let some s := pos then return .plus s.pf none
  if let some e ← Scalar.compare? t zeroR then
    return .minus (e.le t zeroR) (if e.cmp == .lt then some e.pf else none)
  return .unknown

private abbrev Rail := Option (M × Expr)

/-- Power one endpoint to get the new endpoint. -/
private def viaMono (thm : Name) (up : Bool) (x t s : Expr)
    (rail : Rail) (side : M → Expr) : StageM (Option Cert) := do
  let some (m,p) := rail | return none
  let (n,e) ← m.pow t
  return some ⟨if up then .hi n else .lo n,
    call thm #[x,t,m.v,n.v,s,p,e,side m]⟩


private def rpowNN (base : Box) (nn t : Expr) (sign : ExpSign) : StageM Box := do
  let x := base.x
  let y := powR x t
  let d0 := some (Cert.nn y (call ``I.rpow_nn #[x,t,nn]))
  if let some h := base.zero? then
    if let .plus _ (some e) := sign then
      return via y (call ``I.rpow_zero_pos #[x,t,h,e]) zero
    if let .minus _ (some e) := sign then
      return via y (call ``I.rpow_zero_neg #[x,t,h,e]) zero
    let up := (one (← get).pt).upper y (call ``I.rpow_zero_base #[x,t,h])
    return ⟨y,up,d0⟩

  let hi := base.up.bind Cert.hi?
  let lo := base.dn.bind Cert.lo?
  if let (some (m,p),some (m',q)) := (hi,lo) then
    if m.v == m'.v then
      let (n,e) ← m.pow t
      return exactMag y n (call ``I.rpow_exact #[x,t,m.v,n.v,p,q,e])

  if let .plus s _ := sign then
    let up ← viaMono ``I.rpow_inc_up true x t s hi (fun _ => nn)
    let dn ← viaMono ``I.rpow_inc_dn false x t s lo M.pos
    return ⟨y,up,dn.or d0⟩
  if let .minus s _ := sign then
    let up ← viaMono ``I.rpow_dec_up true x t s lo M.pos
    let some h := base.pos? | return ⟨y,up,d0⟩
    let dn ← viaMono ``I.rpow_dec_dn false x t s hi (fun _ => h)
    return ⟨y,up,dn.or d0⟩

  -- Unknown sign; if both rails, use both endpoints.
  let (some (a,p),some (b,q)) := (hi,lo) | return ⟨y,none,d0⟩
  let (c,e) ← a.pow t
  let (d,f) ← b.pow t
  let (u,g) ← M.join false c d
  let (v,h) ← M.join true c d
  let args := #[x,t,a.v,b.v,c.v,d.v,p,q,e,f,b.pos]
  return ⟨y,
    some ⟨.hi u,call ``I.rpow_any_up (args ++ #[u.v,g])⟩,
    some ⟨.lo v,call ``I.rpow_any_dn (args ++ #[v.v,h])⟩⟩

/-- Exponent must be independent of stage and newer variables.
Use bounds on absolute value, and exploit parity for literal exponents. -/
def rpow (a ab : Box) (t : Expr) : StageM Box := do
  let x := a.x
  let y := powR x t
  let sign ← expSign t
  if let .zero h := sign then
    return via y (call ``I.rpow_zero_exp #[x,t,h]) (one (← get).pt)
  let b ← rpowNN ab (call ``P.absNN #[x]) t sign
  if let some h := a.nn? then
    return via y (call ``I.rpow_abs_nn #[x,t,h]) b
  if let some (n,e) := litReal? t then
    if n % 2 == 0 then
      return via y (call ``I.rpow_even #[x,t,natE (n/2),e]) b
    if let some h := a.np? then
      return via y (call ``I.rpow_odd #[x,t,natE (n/2),e,h]) b.neg
  return ⟨y,b.upper y (call ``I.rpow_abs_up #[x,t]),
    b.upper (negR y) (call ``I.rpow_abs_dn #[x,t])⟩


private def logArgs (m : M) : StageM (Array Expr) := do
  let h ← askGate (call ``Mag.Gate.logs #[m.pt.k,m.g.e,m.a])
  return m.args.push h

private def soft (m : M) : Tip :=
  .hi ⟨m.pt,.leaf zeroR oneR,call ``Mag.soft #[m.g.e]⟩

private def sharp (m : M) : Tip :=
  .lo ⟨m.pt,.leaf zeroR oneR,call ``Mag.sharp #[m.g.e]⟩

private def logUp (a : Box) (nn : Expr) : StageM (Option Cert) := do
  let some (m,h) := a.up.bind Cert.hi? | return none
  let args ← logArgs m
  if let some p := a.pos? then
    if let some t ← G.cmp .fast m.g .zero then
      return some ⟨sharp m,call ``Mag.log_upper_sharp (args ++ #[t,a.x,p,h])⟩
  return some ⟨soft m,call ``Mag.log_upper (args ++ #[a.x,nn,h])⟩

private def logDn (a : Box) : StageM (Option Cert) := do
  let some (m,h) := a.dn.bind Cert.lo? | return none
  let args ← logArgs m
  if let some t ← G.cmp .fast .zero m.g then
    return some ⟨sharp m,call ``Mag.log_lower_sharp (args ++ #[t,a.x,h])⟩
  return some ⟨soft m,call ``Mag.log_lower (args ++ #[a.x,h])⟩


/-- Log of x, from bounds on |x|. -/
def log (x : Expr) (ab : Box) : StageM Box := do
  let move := via (logR x) (call ``I.log_eq #[x])
  let y := logR ab.x
  if let some h := ab.zero? then
    return move (via y (call ``I.log_zero_base #[ab.x,h]) zero)
  return move ⟨y, ← logUp ab (call ``P.absNN #[x]), ← logDn ab⟩

end Box
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
