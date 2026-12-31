module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Book
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The inner pair in the primary design

See ADS Lemma "Choice of the primary". This pair has a cubic equatorial
crossing, as well as the forward-accelerating crossing. We need only the
sign of the rate on the zero level.

We include a small interval tactic here to certify elementary strict
inequalities in the construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue

set_option autoImplicit false

noncomputable section
open scoped RealArith

/-! ## Interval certificates

Straight interval arithmetic for + − * / (positive denominators).
For log upper bounds we reduce to the tangent bound near 1 by taking
64th roots several times. This just needs integer grid upper endpoints
for those roots (the tactic finds these by iterated square roots).
The lower endpoint is obtained by inversion.

We work directly on proof terms using lemmas which discharge the
numerical comparisons by kernel integer arithmetic.
-/

namespace Enclose

-- Certificates on an integer grid

def grid : ℤ := 10^24
theorem gp : 0 < (grid : ℝ) := Int.cast_pos.mpr (by decide)

def Box (x : ℝ) (a b : ℤ) : Prop := (a : ℝ) ≤ x * grid ∧ x * grid ≤ b

theorem zero : Box 0 0 0 := by simp [Box]
theorem one : Box 1 grid grid := by simp [Box]
theorem num (n : ℕ) : Box n (n * grid) (n * grid) := by simp [Box]

theorem neg (x : ℝ) (a b : ℤ) (h : Box x a b) : Box (-x) (-b) (-a) := by
  simpa only [Box, Int.cast_neg, neg_mul, neg_le_neg_iff] using And.symm h

theorem add (x y : ℝ) (a b c d : ℤ) (h : Box x a b) (k : Box y c d) :
    Box (x+y) (a+c) (b+d) := by
  simp only [Box, add_mul, Int.cast_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem sub (x y : ℝ) (a b c d : ℤ) (h : Box x a b) (k : Box y c d) :
    Box (x-y) (a-d) (b-c) := by
  simpa only [sub_eq_add_neg] using add _ _ _ _ _ _ h (neg _ _ _ k)

theorem lin {a b x y l u : ℝ} (ab : a ≤ x ∧ x ≤ b)
    (p : l ≤ a*y ∧ a*y ≤ u) (q : l ≤ b*y ∧ b*y ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  rcases le_total 0 y with h | h
  · exact ⟨p.1.trans (mul_le_mul_of_nonneg_right ab.1 h),
      (mul_le_mul_of_nonneg_right ab.2 h).trans q.2⟩
  · exact ⟨q.1.trans (mul_le_mul_of_nonpos_right ab.2 h),
      (mul_le_mul_of_nonpos_right ab.1 h).trans p.2⟩

theorem mul (x y : ℝ) (a b c d : ℤ) (h : Box x a b) (k : Box y c d)
    (e f : ℤ)
    (yes : decide (
      ((e*grid ≤ c*a ∧ c*a ≤ f*grid) ∧ (e*grid ≤ d*a ∧ d*a ≤ f*grid)) ∧
      ((e*grid ≤ c*b ∧ c*b ≤ f*grid) ∧ (e*grid ≤ d*b ∧ d*b ≤ f*grid))) = true) :
    Box (x*y) e f := by
  have lift {u v : ℤ} (h : e*grid ≤ u*v ∧ u*v ≤ f*grid) :
      (e:ℝ)*grid ≤ (u:ℝ)*v ∧ (u:ℝ)*v ≤ (f:ℝ)*grid := by
    exact_mod_cast h
  have m := of_decide_eq_true yes
  have p := lin k (lift m.1.1) (lift m.1.2)
  have q := lin k (lift m.2.1) (lift m.2.2)
  rw [mul_comm (y * _)] at p q
  have r := lin h p q
  rw [show x * grid * (y * grid) = x*y*grid*grid by rarith] at r
  exact ⟨(mul_le_mul_iff_of_pos_right gp).mp r.1,
    (mul_le_mul_iff_of_pos_right gp).mp r.2⟩

theorem inv (x : ℝ) (a b : ℤ) (h : Box x a b) (e f : ℤ)
    (yes : decide (0 < a ∧ grid*grid ≤ f*a ∧ e*b ≤ grid*grid) = true) :
    Box x⁻¹ e f := by
  have m : (0:ℝ) < a ∧ (grid:ℝ)*grid ≤ (f:ℝ)*a ∧ (e:ℝ)*b ≤ (grid:ℝ)*grid := by
    exact_mod_cast of_decide_eq_true yes
  have p := m.1.trans_le h.1
  rw [Box, show x⁻¹ * grid = ((grid:ℝ)*grid)/(x*grid) by
    rw [mul_div_mul_right _ _ gp.ne', inv_mul_eq_div]]
  have qp := mul_nonneg gp.le gp.le
  exact ⟨((le_div_iff₀ (p.trans_le h.2)).mpr m.2.2).trans (div_le_div_of_nonneg_left qp p h.2),
    (div_le_div_of_nonneg_left qp m.1 h.1).trans ((div_le_iff₀ m.1).mpr m.2.1)⟩

theorem div (x y : ℝ) (e f : ℤ) (h : Box (x*y⁻¹) e f) :
    Box (x/y) e f := (div_eq_mul_inv x y).symm ▸ h

theorem sq (x : ℝ) (e f : ℤ) (h : Box (x*x) e f) :
    Box (x^2) e f := (pow_two x).symm ▸ h

-- Upper log endpoint certificate

def Upper (a b : ℤ) :=
  ∀ x : ℝ, 0 < x → x * grid ≤ a → Real.log x * grid ≤ b

theorem bottom (a : ℤ) : Upper a (a-grid) := by
  intro x p h
  rw [Int.cast_sub]
  refine (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos p) gp.le).trans ?_
  rw [sub_mul, one_mul]; exact sub_le_sub h le_rfl

theorem step (a b c : ℤ) (h : Upper b c)
    (yes : decide (0 < b ∧ a*grid^63 ≤ b^64) = true) : Upper a (64*c) := by
  intro x p hx
  have m : (0:ℝ) < b ∧ (a:ℝ)*(grid:ℝ)^63 ≤ (b:ℝ)^64 := by
    exact_mod_cast of_decide_eq_true yes
  have z : x ≤ ((b:ℝ)/grid)^64 := by
    rw [div_pow, le_div_iff₀ (pow_pos gp _), pow_succ' _ 63, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hx (pow_pos gp _).le).trans m.2
  refine (mul_le_mul_of_nonneg_right (Real.log_le_log p z) gp.le).trans ?_
  rw [Real.log_pow, mul_assoc, Int.cast_mul]
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat]
  exact mul_le_mul_of_nonneg_left
    (h _ (div_pos m.1 gp) (div_mul_cancel₀ _ gp.ne').le) (by norm_num)

theorem log (x : ℝ) (a b : ℤ) (h : Box x a b)
    (i j : ℤ) (hi : Box x⁻¹ i j)
    (l u : ℤ) (hl : Upper j l) (hu : Upper b u)
    (p : decide (0 < a) = true) : Box (Real.log x) (-l) u := by
  have xp : 0 < x := pos_of_mul_pos_left
    ((Int.cast_pos.mpr (of_decide_eq_true p)).trans_le h.1) gp.le
  refine ⟨?_, hu _ xp h.2⟩
  rw [Int.cast_neg, neg_le, ← neg_mul, ← Real.log_inv]
  exact hl _ (inv_pos.mpr xp) hi.2

theorem lt (x y : ℝ) (a b c d : ℤ) (h : Box x a b) (k : Box y c d)
    (p : decide (b < c) = true) : x < y :=
  (mul_lt_mul_iff_of_pos_right gp).mp
    (h.2.trans_lt ((Int.cast_lt.mpr (of_decide_eq_true p)).trans_le k.1))

theorem given (x y z : ℝ) (a b c d : ℤ) (h : Box x a b) (k : Box y c d)
    (h' : x < z ∧ z < y) : Box z a d :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right h'.1.le gp.le),
    (mul_le_mul_of_nonneg_right h'.2.le gp.le).trans k.2⟩

def invR (x : ℝ) := x⁻¹

meta section
open Lean Meta Elab

structure Cert where
  x : Expr
  a : Int
  b : Int
  pf : Expr

def lit : Int → Expr
  | .ofNat n => .app (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => .app (mkConst ``Int.negSucc) (mkRawNatLit n)

def base : Int := 10^24

def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def both (s t : Cert) := #[s.x, t.x, lit s.a, lit s.b, lit t.a, lit t.b, s.pf, t.pf]

def product (s t : Cert) : Int × Int × Expr :=
  let corners := #[s.a*t.a, s.a*t.b, s.b*t.a, s.b*t.b]
  let a := corners.foldl min (s.a*t.a) / base
  let b := -(-corners.foldl max (s.a*t.a) / base)
  (a, b, mkAppN (mkConst ``mul) (both s t ++ #[lit a, lit b, yes]))

def recip (s : Cert) : MetaM Cert := do
  unless 0 < s.a do throwError "expected positive denominator/log argument: {s.x}"
  let a := base*base/s.b
  let b := -(-(base*base)/s.a)
  return ⟨mkApp (mkConst ``invR) s.x, a, b, mkAppN (mkConst ``inv)
    #[s.x, lit s.a, lit s.b, s.pf, lit a, lit b, yes]⟩

def upperCert (a : Int) : Nat → Int × Expr
  | 0 => (a-base, .app (mkConst ``bottom) (lit a))
  | n+1 =>
    let b := (Nat.sqrt^[6] (a*base^63).toNat : Int) + 1
    let (c, p) := upperCert b n
    (64*c, mkAppN (mkConst ``step) #[lit a, lit b, lit c, p, yes])

abbrev M := StateRefT (Std.HashMap Expr Cert) MetaM

partial def cert (x : Expr) : M Cert := withIncRecDepth do
  let x := x.headBeta.consumeMData
  if let some p := (← get)[x]? then return p
  let p ← go x
  modify (·.insert x p)
  return p
where
  go (x : Expr) : M Cert := do
    if x.isAppOf ``OfNat.ofNat then
      let n := x.getArg! 1
      if let some k := n.rawNatLit? then
        let pf := match k with
          | 0 => mkConst ``zero
          | 1 => mkConst ``one
          | _ => mkApp (mkConst ``num) n
        return ⟨x, k*base, k*base, pf⟩
    if x.isAppOf ``Neg.neg then
      let s ← cert x.appArg!
      return ⟨x, -s.b, -s.a, mkAppN (mkConst ``neg) #[s.x, lit s.a, lit s.b, s.pf]⟩
    if x.isAppOf ``Real.log then
      let s ← cert x.appArg!
      let t ← recip s
      let (l, hl) := upperCert t.b 5
      let (u, hu) := upperCert s.b 5
      return ⟨x, -l, u, mkAppN (mkConst ``log)
        #[s.x, lit s.a, lit s.b, s.pf, lit t.a, lit t.b, t.pf, lit l, lit u, hl, hu, yes]⟩
    if x.isAppOf ``HPow.hPow && x.appArg!.nat? == some 2 then
      let s ← cert x.appFn!.appArg!
      let (a, b, p) := product s s
      return ⟨x, a, b, mkAppN (mkConst ``sq) #[s.x, lit a, lit b, p]⟩
    let op := x.getAppFn.constName?
    if #[``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].any (op == some ·) then
      let s ← cert x.appFn!.appArg!
      let t ← cert x.appArg!
      match op with
      | some ``HAdd.hAdd =>
        return ⟨x, s.a+t.a, s.b+t.b, mkAppN (mkConst ``add) (both s t)⟩
      | some ``HSub.hSub =>
        return ⟨x, s.a-t.b, s.b-t.a, mkAppN (mkConst ``sub) (both s t)⟩
      | some ``HMul.hMul =>
        let (a, b, p) := product s t
        return ⟨x, a, b, p⟩
      | _ =>
        let (a, b, p) := product s (← recip t)
        return ⟨x, a, b, mkAppN (mkConst ``div) #[s.x, t.x, lit a, lit b, p]⟩
    if let some u ← unfoldDefinition? x then return ← cert u
    throwError "no certificate at {x}"

def solve (target : Expr) (facts : Array Expr) : M Expr := do
  for p in facts do
    let_expr And l u := (← inferType p) | throwError "expected paired LT"
    let_expr LT.lt _ _ x z := l | throwError "expected LT"
    let_expr LT.lt _ _ _ y := u | throwError "expected LT"
    let s ← cert x
    let t ← cert y
    modify (·.insert z ⟨z, s.a, t.b, mkAppN (mkConst ``given)
      #[x, y, z, lit s.a, lit s.b, lit t.a, lit t.b, s.pf, t.pf, p]⟩)
  let_expr LT.lt _ _ x y := target | throwError "expected LT"
  let s ← cert x
  let t ← cert y
  unless s.b < t.a do throwError "intervals overlap: {s.b} vs {t.a}"
  return mkAppN (mkConst ``lt) (both s t ++ #[yes])

end
end Enclose

-- Close real strict inequalities given paired strict bounds.
-- Local, for the syntactic forms and constants here.

open Lean Meta Elab in
local elab "bounds!" "[" facts:term,* "]" : tactic =>
  Tactic.withMainContext do
    let tgt ← Tactic.getMainTarget
    let ps ← facts.getElems.mapM fun t => Tactic.elabTerm t none
    let p ← (Enclose.solve tgt ps).run' {}
    (← Tactic.getMainGoal).assign p
    Tactic.replaceMainGoal []

/-! ## Inner configuration -/

@[expose] public section
open Set

-- Shared differential properties, also for passing to stack limits

theorem F_cont {t u : ℝ} (hu : 0 < u) :
    ContinuousAt (Function.uncurry Pair.F) (t, u) := by
  unfold Function.uncurry Pair.F
  fun_prop (disch := dsimp; positivity)

theorem F_deriv (t : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x => Pair.F x u) (-Pair.f t u) t := by
  have p : t ^ 2 + u ^ 2 ≠ 0 := by positivity
  have n := (hasDerivAt_id' t).pow 2
  have d := n.add_const (u ^ 2)
  unfold Pair.f
  refine (((d.log p).neg.div_const 2).add (n.div d p)).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  rarith

-- The time offset b from which the two events are scheduled
-- is 1−a; their times are −a and 3−a.

def pairLevel (m x : ℝ) := Pair.F x 1 + m * Pair.F (x-3) 2

def pairRate (m x : ℝ) := Pair.f x 1 + m * Pair.f (x-3) 2

def impulse (t r u v : ℝ) :=
  Pair.F (-u) v - Pair.F (t-u) (r+v) + r * Pair.dR (t-u) (r+v)

def smallLock (m a : ℝ) :=
  impulse (-a) 1 (-a) 1 + m * impulse (-a) 1 (3-a) 2
def bigLock (m a : ℝ) :=
  impulse (3-a) 2 (-a) 1 + m * impulse (3-a) 2 (3-a) 2

structure Inner where
  m : ℝ
  a : ℝ
  mass : 235/100 < m ∧ m < 236/100
  phase : 1 < a ∧ a < 2
  accel : 516/1000 < pairRate m a
  small : 0 < smallLock m a ∧ smallLock m a < 22/100
  big : 0 < bigLock m a ∧ bigLock m a < 41/100 * m
  level (x : ℝ) : pairLevel m x = pairLevel m a → 0 ≤ pairRate m x

end

namespace PairChoice
open Set

/- We choose m to make the scalar delay have a horizontal stationary
inflection at x = -s. In fact, at x = -t ≤ 0 the sign of the delay
derivative is that of the polynomial P below. For a given s, fixing
the zero fixes m. We adjust s to give a double root. All coefficients
of P from quadratic up are positive, so this settles the sign across
the entire negative half-line. -/

def A (t : ℝ) := t*(1-t)*((3+t)^2+4)^2
def B (t : ℝ) := (3+t)*(5+t)*(t^2+1)^2
def mass (t : ℝ) := A t / B t
def P (m t : ℝ) := m * B t - A t

-- Synthetic division at s (quotient)

def Q (m s t : ℝ) :=
  let c6 := m+1
  let c5 := c6*s+8*m+11
  let c4 := c5*s+17*m+50
  let c3 := c4*s+16*m+94
  let c2 := c3*s+31*m+13
  let c1 := c2*s+8*m-169
  ((((c6*t+c5)*t+c4)*t+c3)*t+c2)*t+c1

theorem P_sub (m s t : ℝ) : P m t - P m s = (t-s)*Q m s t := by
  unfold P A B
  dsimp only [Q]
  rarith

theorem Q_strict {m s : ℝ} (hm : 0 < m) (hs : 0 < s) :
    StrictMonoOn (Q m s) (Ici 0) := by
  intro x hx y _ h
  have hx' : 0 ≤ x := hx
  dsimp only [Q]
  gcongr

abbrev lo : ℝ := 38709077/100000000
abbrev hi : ℝ := 38709078/100000000

theorem root : ∃ s, (lo < s ∧ s < hi) ∧ Q (mass s) s s = 0 := by
  let f t := Q (mass t) t t
  have cf : ContinuousOn f (Icc lo hi) := by
    have cc : ContinuousOn mass (Icc lo hi) := by
      unfold mass
      refine ContinuousOn.div ?_ ?_ (fun t ht => ?_)
      · unfold A; fun_prop
      · unfold B; fun_prop
      · have : 0 < t := lt_of_lt_of_le (by bounds! []) ht.1
        unfold B; positivity
    dsimp only [f, Q]
    fun_prop
  exact intermediate_value_Ioo (by bounds! [] : lo < hi).le cf
    ⟨by dsimp only [f, Q]; bounds! [], by dsimp only [f, Q]; bounds! []⟩

theorem pair_deriv (m x : ℝ) :
    HasDerivAt (pairLevel m) (-pairRate m x) x := by
  have e := (F_deriv (x-3) (show (0:ℝ)<2 from zero_lt_two)).comp x
    ((hasDerivAt_id' x).sub_const 3)
  refine ((F_deriv x one_pos).add (e.const_mul m)).congr_deriv ?_
  unfold pairRate; rarith

theorem pair_cont (m : ℝ) : Continuous (pairLevel m) :=
  continuous_iff_continuousAt.mpr fun _ => (pair_deriv _ _).continuousAt

theorem rate_left (m t : ℝ) :
    pairRate m (-t) =
      -(t+1)*P m t / ((t^2+1)^2*((t+3)^2+4)^2) := by
  unfold pairRate Pair.f
  rw [show -t - 3 = -(t+3) by rarith]
  simp only [even_two.neg_pow, one_pow, show (2:ℝ)^2 = 4 by norm_num]
  field_simp
  unfold P B A
  rarith

-- By Rolle between two crossings we'd have another derivative zero.

theorem left {m s : ℝ} (hm : 0 < m) (hs : 0 < s)
    (ps : P m s = 0) (qs : Q m s s = 0)
    (x : ℝ) (hx : x < 1) (ex : pairLevel m x = pairLevel m (-s)) :
    pairRate m x = 0 := by
  have crit (y : ℝ) (hy : y < 1) (e : -pairRate m y = 0) : y = -s := by
    have z : pairRate m y = 0 := neg_eq_zero.mp e
    have y0 : y ≤ 0 := by
      by_contra! pos
      have p : pairRate m y < 0 := by
        unfold pairRate Pair.f
        apply add_neg
        · refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pos ?_) (by positivity)
          exact sub_neg.mpr (pow_lt_pow_left₀ hy pos.le (by decide))
        · refine mul_neg_of_pos_of_neg hm (div_neg_of_neg_of_pos
            (mul_neg_of_neg_of_pos (by rarith [hy]) ?_) (by positivity))
          rarith [hy, hy * hy]
      exact p.ne z
    rw [← neg_neg y, rate_left] at z
    have p : P m (-y) = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right (by positivity))).resolve_left
        (neg_ne_zero.mpr (by rarith [y0]))
    have a := P_sub m s (-y)
    rw [p, ps, sub_self] at a
    have : -y = s := (mul_eq_zero.mp a.symm).elim sub_eq_zero.mp fun q =>
      (Q_strict hm hs).injOn (mem_Ici.mpr (neg_nonneg.mpr y0)) (mem_Ici.mpr hs.le)
        (q.trans qs.symm)
    exact neg_eq_iff_eq_neg.mp this
  rcases lt_trichotomy x (-s) with h | h | h
  · obtain ⟨y, ⟨_, hy⟩, e⟩ := exists_hasDerivAt_eq_zero h
      (pair_cont m).continuousOn ex (fun y _ => pair_deriv m y)
    exact (hy.ne (crit y (hy.trans (by rarith [hs])) e)).elim
  · rw [h, rate_left, ps, mul_zero, zero_div]
  · obtain ⟨y, ⟨hy, h'⟩, e⟩ := exists_hasDerivAt_eq_zero h
      (pair_cont m).continuousOn ex.symm (fun y _ => pair_deriv m y)
    exact (hy.ne' (crit y (h'.trans hx) e)).elim

theorem f_pos {u x : ℝ} (pu : 0 ≤ u) (hx : u ≤ x) : 0 ≤ Pair.f x u :=
  div_nonneg (mul_nonneg (pu.trans hx)
    (sub_nonneg.mpr (pow_le_pow_left₀ pu hx _))) (sq_nonneg _)

theorem middle {m : ℝ} (hm : 0 < m) (x : ℝ) (hx : 1 ≤ x) (h : x ≤ 3) :
    0 ≤ pairRate m x := by
  refine add_nonneg (f_pos zero_le_one hx)
    (mul_nonneg hm.le (div_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr h) ?_) (sq_nonneg _)))
  rarith [hx, hx * h]

theorem fall {u : ℝ} (hu : 0 < u) :
    AntitoneOn (fun x => Pair.F x u) (Ici u) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici u)
    (fun x _ => (F_deriv x hu).continuousAt.continuousWithinAt)
    (fun x _ => (F_deriv x hu).hasDerivWithinAt)
    (fun _ hx => neg_nonpos.mpr (f_pos hu.le (interior_subset hx)))

theorem rise {u : ℝ} (hu : 0 < u) :
    MonotoneOn (fun x => Pair.F x u) (Icc 0 u) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
    (fun x _ => (F_deriv x hu).continuousAt.continuousWithinAt)
    (fun x _ => (F_deriv x hu).hasDerivWithinAt)
    (fun _ hx =>
      let ⟨a, b⟩ := interior_subset hx
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos a (sub_nonpos.mpr (pow_le_pow_left₀ a b _)))
        (sq_nonneg _)))

-- Each summand is bounded separately.

theorem right {m : ℝ} (hm : 0 < m) (x : ℝ) (h : 3 ≤ x) :
    pairLevel m x ≤ Pair.F 3 1 + m * Pair.F 2 2 := by
  have k : (1:ℝ) ≤ 3 := by norm_num
  refine add_le_add (fall one_pos k (k.trans h) h)
    (mul_le_mul_of_nonneg_left ?_ hm.le)
  rcases le_total 2 (x-3) with a|a
  · exact fall zero_lt_two self_mem_Ici a a
  · exact rise zero_lt_two ⟨sub_nonneg.mpr h, a⟩ ⟨zero_le_two, le_rfl⟩ a

-- Numerical verification of the margins.

abbrev near : ℝ := 198022/100000
abbrev far : ℝ := 198027/100000

theorem translate {s : ℝ} (hs : lo < s ∧ s < hi) :
    ∃ a, (near < a ∧ a < far) ∧ pairLevel (mass s) a = pairLevel (mass s) (-s) :=
  intermediate_value_Ioo' (by bounds! [] : near < far).le (pair_cont _).continuousOn
    ⟨by bounds! [hs], by bounds! [hs]⟩

theorem trailing {s : ℝ} (hs : lo < s ∧ s < hi) :
    Pair.F 3 1 + mass s * Pair.F 2 2 < pairLevel (mass s) (-s) := by bounds! [hs]

theorem small_lock {s a : ℝ} (hs : lo < s ∧ s < hi) (ha : near < a ∧ a < far) :
    0 < smallLock (mass s) a ∧ smallLock (mass s) a < 22/100 :=
  ⟨by bounds! [hs, ha], by bounds! [hs, ha]⟩

theorem big_lock {s a : ℝ} (hs : lo < s ∧ s < hi) (ha : near < a ∧ a < far) :
    0 < bigLock (mass s) a ∧ bigLock (mass s) a < 41/100 * mass s :=
  ⟨by bounds! [hs, ha], by bounds! [hs, ha]⟩

end PairChoice

open PairChoice in
public theorem inner_exists : Nonempty Inner := by
  obtain ⟨s, hs, qs⟩ := root
  obtain ⟨a, ha, ea⟩ := translate hs
  have pos : 0 < s := by bounds! [hs]
  have hm : 0 < mass s := by bounds! [hs]
  refine ⟨⟨mass s, a, ⟨by bounds! [hs], by bounds! [hs]⟩,
    ⟨by bounds! [ha], by bounds! [ha]⟩, by bounds! [hs, ha],
    small_lock hs ha, big_lock hs ha, ?_⟩⟩
  have ps : P (mass s) s = 0 := by
    rw [P, mass, div_mul_cancel₀, sub_self]
    unfold B; positivity
  intro x e
  have ex := e.trans ea
  rcases lt_or_ge x 1 with l | l
  · exact (left hm pos ps qs x l ex).ge
  rcases le_total x 3 with r | r
  · exact middle hm x l r
  exact (((right hm x r).trans_lt (trailing hs)).ne ex).elim

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Catalogue
