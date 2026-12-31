module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsLap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Arithmetic at the annular shore

`kshore` is a small-scale LP-based tactic for arithmetic in `K`,
including inequalities up to infinitesimal laps. Works even with
several scales, without having to choose one, take standard parts,
check finiteness of ratios, etc.

See tactic documentation at the bottom for the language.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc

@[expose] public section
noncomputable section
open scoped KArith

variable [Zoom]

/-! ## Proof constructors

Constraints will be of two kinds, weak and strict, each with a scale.
The scale may be 0 for exact inequalities.
-/

def W (a x : K) := Lap a 0 x
def S (a x : K) := ¬ Lap a x 0

/-- Fixed field environment of the polynomial normalizer. -/
abbrev fieldK : KArith.Ground := .mk K

open KArith (Code)
abbrev val (q : Code) : K := @Code.val fieldK q
abbrev Z := val ⟨0, 0, 0⟩
abbrev O := val ⟨1, 0, 0⟩

theorem valZ : Z = 0 := (@KArith.zero fieldK).symm

theorem valO : O = 1 := (@KArith.one fieldK).symm

theorem WZ (x : K) : W Z x ↔ 0 ≤ x := by rw [W, valZ, Lap.zero_iff]

theorem SZ (x : K) : S Z x ↔ 0 < x := by rw [S, valZ, Lap.zero_iff, not_le]

theorem positive {a x : K} (h : S a x) : 0 < x := Lap.of_not h

private theorem repr {a x : K} (h : S a x) :
    ∃ r : ℝ, 0 < r ∧ |a| < x * K.real r := by
  simp only [S, Lap, zero_add, not_forall, not_le] at h
  obtain ⟨r, hr, g⟩ := h
  refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
  have hp := K.real_strictMono hr
  rw [map_zero] at hp
  rwa [map_inv₀, ← div_eq_mul_inv, lt_div_iff₀' hp]

private theorem of_repr {a x : K} {r : ℝ} (hr : 0 < r) (h : |a| < x * K.real r) :
    S a x := by
  have hp := K.real_strictMono hr
  rw [map_zero] at hp
  intro f
  have g := f _ (inv_pos.mpr hr)
  rw [map_inv₀, zero_add, ← div_eq_inv_mul, le_div_iff₀ hp] at g
  exact h.not_ge g

/-! ### LP combinations at common scale -/

theorem weaken (a c x : K) (h : W a x) (g : |a| ≤ |c|) : W c x :=
  Lap.mono h g

theorem weakenZ (c x : K) (h : W Z x) : W c x := Lap.of_le ((WZ x).mp h)

theorem dropS (a c x : K) (h : S a x) : W c x := Lap.of_le (positive h).le

theorem emptyW (c : K) : W c Z := by rw [valZ]; exact Lap.rfl

theorem addW (c x y z : K) (h : W c x) (g : W c y) (e : x+y = z) : W c z := by
  subst z
  simpa only [W, zero_add] using Lap.add h g

theorem scaleW (c x z : K) (q : Code) (h : W c x) (hq : Nat.ble (q.n+1) q.p = true)
    (e : x * val q = z) : W c z := by
  let r := (q.p - q.n : ℝ) / q.b
  have hr : 0 < r :=
    div_pos (sub_pos.mpr (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true hq)))
      (Nat.cast_pos.mpr (Nat.succ_pos _))
  have g : K.real r = val q := by simp only [r, map_div₀, map_sub, map_natCast]; rfl
  have p := Lap.mul_real h hr
  rwa [zero_mul, g, e] at p

/-- A strict constraint tight at scale c renders its own scale infinitesimal there. -/
theorem trigger (a c x y : K) (h : S a x) (g : W c y) (e : -x = y) :
    LapEq c a 0 := by
  subst y
  have g' := Lap.neg g
  rw [neg_zero, neg_neg] at g'
  obtain ⟨r, hr, h⟩ := repr h
  intro t ht
  have p := g'.mul_real hr t ht
  rw [zero_mul, zero_add] at p
  rw [sub_zero]
  exact h.le.trans p

theorem absurdS (a x y : K) (h : S a x) (g : W a y) (e : -x = y) : False := by
  subst y
  apply h
  simpa only [neg_zero, neg_neg] using Lap.neg g

theorem absurdZ (a c x y : K) (h : S a x) (g : W c y) (e : -x = y) (z : c = 0) :
    False :=
  absurdS a x y h (weaken c a y g (by rw [z, abs_zero]; exact abs_nonneg _)) e

theorem nullElim (c a : K) (h : LapEq c a 0) : W c a := h.symm.le

theorem nullNeg (c a b : K) (h : LapEq c a 0) (e : -a = b) : W c b :=
  by simpa only [W, neg_zero, e] using h.le.neg

theorem nullIntro (c a b : K) (h : W c a) (g : W c b) (e : -a = b) : LapEq c a 0 := by
  subst b
  exact LapEq.pair.mpr ⟨by simpa only [neg_neg, neg_zero] using Lap.neg g, h⟩

/-- Combine scales. -/
def top (a b : K) := if |a| ≤ |b| then b else a

theorem domRefl (a : K) : |a| ≤ |a| := le_rfl

theorem domLeft (a b c : K) (h : |top a b| ≤ |c|) : |a| ≤ |c| := by
  unfold top at h
  split at h
  · exact le_trans ‹_› h
  · exact h

theorem domRight (a b c : K) (h : |top a b| ≤ |c|) : |b| ≤ |c| := by
  unfold top at h
  split at h
  · exact h
  · exact le_trans (le_of_not_ge ‹_›) h

theorem nullTop (c a b : K) (h : LapEq c a 0) (g : LapEq c b 0) :
    LapEq c (top a b) 0 := by unfold top; split <;> assumption

theorem collapse (c : K) (h : LapEq c c 0) : c = 0 := by
  have p := h (1/2) (half_pos one_pos)
  rw [sub_zero, map_div₀, map_one, map_ofNat] at p
  exact abs_nonpos_iff.mp (by karith [p])

/-! ### Product hints -/

theorem nnW (x : K) (h : W Z x) : 0 ≤ x := (WZ x).mp h

theorem posS (a x : K) (h : S a x) : 0 < x := positive h

theorem nnS (a x : K) (h : S a x) : 0 ≤ x := (positive h).le

theorem mulW (a x y b z : K) (h : W a x) (hy : 0 ≤ y) (e : a*y = b) (f : x*y = z) :
    W b z :=
  by simpa only [W, zero_mul, e, f] using Lap.mul h hy

theorem mulS (a x y b z : K) (h : S a x) (hy : 0 < y) (e : a*y = b) (f : x*y = z) :
    S b z := by
  obtain ⟨r, hr, ha⟩ := repr h
  apply of_repr hr
  rw [← e, abs_mul, abs_of_pos hy, ← f, mul_right_comm x]
  exact mul_lt_mul_of_pos_right ha hy

theorem prodS (a x b y c z : K) (h : S a x) (g : S b y) (e : a*b = c) (f : x*y = z) :
    S c z := by
  obtain ⟨r, hr, ha⟩ := repr h
  obtain ⟨s, hs, hb⟩ := repr g
  apply of_repr (mul_pos hr hs)
  rw [← e, abs_mul, ← f, map_mul, mul_mul_mul_comm x]
  exact mul_lt_mul'' ha hb (abs_nonneg _) (abs_nonneg _)

theorem prodW (a x b y c d z : K) (h : W a x) (g : W b y)
    (e : a*y = c) (e' : b*x = d) (f : x*y = z) :
    W c z ∨ W d z := by
  rcases le_total 0 y with hy|hy
  · exact Or.inl (mulW _ _ _ _ _ h hy e f)
  rcases le_total 0 x with hx|hx
  · exact Or.inr (mulW _ _ _ _ _ g hx e' ((mul_comm y x).trans f))
  · exact Or.inl (Lap.of_le (f ▸ mul_nonneg_of_nonpos_of_nonpos hx hy))

/-! ### Optional unit axes -/

theorem same (p : K) : p = p := rfl

theorem chained (p q r : K) (h : p = q) (g : q = r) : p = r := h.trans g

theorem axisInvPos (x y : K) (h : 0 < x) (g : x⁻¹ = y) : 0 < y :=
  g ▸ inv_pos.mpr h

theorem axisMul (x y : K) (h : 0 < x) (g : x⁻¹ = y) : x*y = O :=
  by rw [← g, valO, mul_inv_cancel₀ h.ne']

theorem posOne : 0 < O := valO.symm ▸ zero_lt_one

theorem posProd (x y p : K) (h : 0 < x) (g : 0 < y) (e : x*y = p) : 0 < p :=
  e ▸ mul_pos h g

/-- Given `v = x*y = 1`, replace p by p−(v−1)q. -/
theorem cancel (x y v d p q r t : K) (a : x*y = O) (e : x*y = v)
    (f : O-v = d) (g : d*q = r) (j : p+r = t) : p = t :=
  by rw [← j, ← g, ← f, ← e, a, sub_self, zero_mul, add_zero]

theorem congW (a x b y : K) (h : W a x) (e : a = b) (f : x = y) : W b y :=
  by rw [← e, ← f]; exact h

theorem congS (a x b y : K) (h : S a x) (e : a = b) (f : x = y) : S b y :=
  by rw [← e, ← f]; exact h

theorem upW (a x y b z : K) (h : W a x) (hy : 0 < y) (e : a*y = b) (f : x*y = z) :
    W b z := mulW a x y b z h hy.le e f

/-! ### Inputs -/

theorem mkLap (d x y a z : K) (h : Lap d x y) (e : d = a) (f : y-x = z) :
    W a z := by
  rw [← e, ← f, W, Lap.le_sub_iff, zero_add]
  exact h

theorem notLap (d x y a z : K) (h : ¬Lap d x y) (e : d = a) (f : x-y = z) :
    S a z := by
  rwa [← e, ← f, S, Lap.sub_le_iff, zero_add]

theorem mkLe (x y z : K) (h : x ≤ y) (f : y-x = z) : W Z z :=
  (WZ z).mpr (f ▸ sub_nonneg.mpr h)

theorem mkLt (x y z : K) (h : x < y) (f : y-x = z) : S Z z :=
  (SZ z).mpr (f ▸ sub_pos.mpr h)

theorem realLe (x y : ℝ) (z : K) (h : x ≤ y) (f : K.real y - K.real x = z) :
    W Z z :=
  mkLe _ _ _ (K.real_strictMono.monotone h) f

theorem realLt (x y : ℝ) (z : K) (h : x < y) (f : K.real y - K.real x = z) :
    S O z :=
  notLap _ _ _ _ _ (fun g => h.not_ge (Lap.real_iff.mp g)) valO.symm f

theorem unitS : S O O := realLt 0 1 O zero_lt_one
  (by rw [map_zero, map_one, sub_zero, valO])

theorem sqW (x y : K) (e : x^2 = y) : W Z y :=
  (WZ _).mpr (e ▸ sq_nonneg _)

theorem joinLeft (x y w z : K) (e : max x y = w) (f : w-x = z) :
    W Z z :=
  mkLe _ _ _ ((le_max_left ..).trans e.le) f

theorem joinRight (x y w z : K) (e : max x y = w) (f : w-y = z) :
    W Z z :=
  mkLe _ _ _ ((le_max_right ..).trans e.le) f

theorem joinCases (x y w a b : K) (e : max x y = w) (f : x-w = a) (g : y-w = b) :
    W Z a ∨ W Z b := by
  subst w
  rcases le_total y x with h|h
  · exact Or.inl (mkLe _ _ _ (max_le le_rfl h) f)
  · exact Or.inr (mkLe _ _ _ (max_le h le_rfl) g)

/-! ### Logical normalization -/

omit [Zoom]

-- Here the Bool chooses polarity, true for negative.

def Sign : Bool → Prop → Prop
  | false => id
  | true => Not

theorem equivSign (b : Bool) (p q : Prop) (e : p ↔ q) : Sign b p → Sign b q :=
  by rw [e]; exact id

theorem doubleNot (p : Prop) : ¬ ¬ p → p := Classical.byContradiction

theorem noAnd (p q : Prop) : ¬ (p ∧ q) → ¬ p ∨ ¬ q := not_and_or.mp

theorem noOr (p q : Prop) : ¬ (p ∨ q) → ¬ p ∧ ¬ q := not_or.mp

theorem splitOr (p q : Prop) : p ∨ q → ¬p → ¬q → False :=
  fun h a b => h.elim a b

abbrev ordK : @KArith.Ordered fieldK := KArith.mkOrdered K
abbrev fieldR : KArith.Ground := .mk ℝ
abbrev ordR : @KArith.Ordered fieldR := KArith.mkOrdered ℝ

end
noncomputable section
open KArith (Ground Ordered)
variable [Ground] [Ordered]
attribute [local instance] Ground.field Ground.char Ordered.order Ordered.compatible

abbrev MaxOp : KArith.K → KArith.K → KArith.K := max
abbrev MinOp : KArith.K → KArith.K → KArith.K := min
abbrev AbsOp : KArith.K → KArith.K := abs

theorem testEq (x y : KArith.K) : x = y ↔ x ≤ y ∧ y ≤ x := le_antisymm_iff

end
noncomputable section
variable [Zoom]

/-! ### Polynomial recombination -/

abbrev incl : ℝ → K := K.real

theorem subNF (x y u z : K) (e : -y = u) (f : x+u = z) : x-y = z :=
  by rw [sub_eq_add_neg, e, f]

theorem subOp (a b x y z : K) (h : a = x) (g : b = y) (f : x-y = z) : a-b = z :=
  by rw [h, g, f]

theorem join (a b x y z : K) (ha : a = x) (hb : b = y)
    (e : max x y = z) : max a b = z :=
  by rw [ha, hb, e]

theorem absVal (a x n z : K) (ha : a = x) (hn : -x = n)
    (e : max x n = z) : |a| = z :=
  by subst n; subst a; exact e

theorem meet (a b x y u v w z : K) (ha : a = x) (hb : b = y)
    (hx : -x = u) (hy : -y = v) (e : max u v = w) (f : -w = z) :
    min a b = z :=
  by
    have g : Antitone (Neg.neg : K → K) := fun _ _ => neg_le_neg
    rw [ha, hb, ← neg_neg (min x y), g.map_min, hx, hy, e, f]

namespace Cast

lemma zero (z : K) (h : 0 = z) : K.real 0 = z := by rwa [map_zero]

lemma one (z : K) (h : 1 = z) : K.real 1 = z := by rwa [map_one]

lemma natural (n : Nat) (z : K) (h : (n : K) = z) : K.real n = z := by rwa [map_natCast]

lemma sci (m : Nat) (b : Bool) (d : Nat) (z : K)
    (h : OfScientific.ofScientific m b d = z) :
    K.real (OfScientific.ofScientific m b d) = z := by
  rw [← h, NNRatCast.ofScientific_eq_ite, map_nnratCast]
  exact (NNRatCast.ofScientific_eq_ite ..).symm

lemma neg (x : ℝ) (z : K) (h : -K.real x = z) : K.real (-x) = z := by rwa [map_neg]

lemma inv (x : ℝ) (z : K) (h : (K.real x)⁻¹ = z) : K.real x⁻¹ = z := by rwa [map_inv₀]

lemma add (x y : ℝ) (z : K) (h : K.real x + K.real y = z) : K.real (x+y) = z :=
  by rwa [map_add]

lemma sub (x y : ℝ) (z : K) (h : K.real x - K.real y = z) : K.real (x-y) = z :=
  by rwa [map_sub]

lemma mul (x y : ℝ) (z : K) (h : K.real x * K.real y = z) : K.real (x*y) = z :=
  by rwa [map_mul]

lemma div (x y : ℝ) (z : K) (h : K.real x / K.real y = z) : K.real (x/y) = z :=
  by rwa [map_div₀]

lemma pow (x : ℝ) (n : Nat) (z : K) (h : (K.real x)^n = z) : K.real (x^n) = z :=
  by rwa [map_pow]

lemma join (x y : ℝ) (z : K) (h : max (K.real x) (K.real y) = z) :
    K.real (max x y) = z := K.real_strictMono.monotone.map_max.trans h

lemma meet (x y : ℝ) (z : K) (h : min (K.real x) (K.real y) = z) :
    K.real (min x y) = z := K.real_strictMono.monotone.map_min.trans h

lemma absVal (x : ℝ) (z : K) (h : |K.real x| = z) : K.real |x| = z :=
  join x (-x) z (by rw [map_neg]; exact h)

end Cast

end
end

meta section

open Lean Meta

/-! ## Polynomial certificates

Uses KArith's polynomial proof constructors. The Horner-form
normalizer here (through `powP`) and some of the expression parsing
are adapted from its private tactic code.
This way we can reuse its proof certificates without changes to the
KArith module or dependencies on its metaprogramming internals; we
also set a higher coefficient limit here for annular geometric
constants.
-/

class Ctx where
  zoom : Expr

variable [Ctx]

def raw (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args

def zc (n : Name) := mkApp (mkConst n) Ctx.zoom
def z (n : Name) (args : Array Expr) := mkAppN (zc n) args

def kconst (n : Name) := mkApp (mkConst n) (zc ``fieldK)
def ka (n : Name) (args : Array Expr) := mkAppN (kconst n) args

def truth : Expr := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

structure Coeff where
  q : Rat
  exp : Expr
  deriving Inhabited

inductive Poly where
  | c (k : Coeff)
  | h (i : Nat) (x : Expr) (p q : Poly) (exp : Expr)
  deriving Inhabited

structure Result where
  nf : Poly
  pf : Expr
  deriving Inhabited

def makeCoeff (q : Rat) : Coeff :=
  let code := mkApp3 (mkConst ``KArith.Code.mk) (mkRawNatLit q.num.toNat)
    (mkRawNatLit (-q.num).toNat) (mkRawNatLit (q.den - 1))
  ⟨q, mkApp (kconst ``KArith.Code.val) code⟩

def mkCoeff (q : Rat) : CoreM Coeff := do
  if q.num.natAbs.log2 > 65536 || q.den.log2 > 65536 then
    throwError "coefficient too large"
  return makeCoeff q

def Coeff.code (k : Coeff) := k.exp.appArg!

def zeroP := Poly.c (makeCoeff 0)
def oneP := Poly.c (makeCoeff 1)

def Poly.e : Poly → Expr
  | .c k => k.exp
  | .h _ _ _ _ v => v

def mkH (i : Nat) (x : Expr) (p q : Poly) :=
  Poly.h i x p q (mkApp3 (kconst ``KArith.H) x p.e q.e)

def Poly.isZero : Poly → Bool
  | .c k => k.q == 0
  | _ => false
def Poly.isOne : Poly → Bool
  | .c k => k.q == 1
  | _ => false

partial def negP (a : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "kshore"
  match a with
  | .c k =>
    if k.q == 0 then return ⟨zeroP, kconst ``KArith.neg_z⟩
    return ⟨.c (makeCoeff (-k.q)), ka ``KArith.Code.neg k.code.getAppArgs⟩
  | .h i x p q _ =>
    let ⟨u, e⟩ ← negP p
    let ⟨v, f⟩ ← negP q
    return ⟨mkH i x u v, ka ``KArith.neg_h #[x, p.e, q.e, u.e, v.e, e, f]⟩

partial def addP (a b : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "kshore"
  if a.isZero then return ⟨b, ka ``KArith.add_lz #[b.e]⟩
  if b.isZero then return ⟨a, ka ``KArith.add_rz #[a.e]⟩
  match a, b with
  | .c k, .c l =>
    let m ← mkCoeff (k.q + l.q)
    return ⟨.c m, ka ``KArith.Code.add #[k.code, l.code, m.code, truth]⟩
  | .h i x p q _, .c _ => left i x p q
  | .c _, .h j y r s _ => right j y r s
  | .h i x p q _, .h j y r s _ =>
    match compare i j with
    | .lt => left i x p q
    | .gt => right j y r s
    | .eq =>
      let ⟨u, e⟩ ← addP p r
      let ⟨v, f⟩ ← addP q s
      if u.isZero then
        return ⟨v, ka ``KArith.add_equal_cancel #[x, p.e, q.e, r.e, s.e, v.e, e, f]⟩
      return ⟨mkH i x u v, ka ``KArith.add_equal #[x, p.e, q.e, r.e, s.e, u.e, v.e, e, f]⟩
where
  left (i : Nat) (x : Expr) (p q : Poly) : CoreM Result := do
    let ⟨v, e⟩ ← addP q b
    return ⟨mkH i x p v, ka ``KArith.add_left #[x, p.e, q.e, b.e, v.e, e]⟩
  right (j : Nat) (y : Expr) (r s : Poly) : CoreM Result := do
    let ⟨v, e⟩ ← addP a s
    return ⟨mkH j y r v, ka ``KArith.add_right #[a.e, y, r.e, s.e, v.e, e]⟩

partial def mulP (a b : Poly) : CoreM Result := withIncRecDepth do
  checkSystem "kshore"
  if a.isZero then return ⟨zeroP, ka ``KArith.mul_lz #[b.e]⟩
  if b.isZero then return ⟨zeroP, ka ``KArith.mul_rz #[a.e]⟩
  if a.isOne then return ⟨b, ka ``KArith.mul_lo #[b.e]⟩
  if b.isOne then return ⟨a, ka ``KArith.mul_ro #[a.e]⟩
  match a, b with
  | .c k, .c l =>
    let m ← mkCoeff (k.q * l.q)
    return ⟨.c m, ka ``KArith.Code.mul #[k.code, l.code, m.code, truth]⟩
  | .h i x p q _, .c _ => left i x p q
  | .c _, .h j y r s _ => right j y r s
  | .h i x p q _, .h j y r s _ =>
    match compare i j with
    | .lt => left i x p q
    | .gt => right j y r s
    | .eq =>
      -- For same-head monomials avoid the general case.
      if q.isZero then return ← left i x p q
      if s.isZero then return ← right j y r s
      let ⟨pb, e⟩ ← mulP p b
      let ⟨qr, f⟩ ← mulP q r
      let ⟨u, g⟩ ← addP pb qr
      let ⟨v, h⟩ ← mulP q s
      -- u is nonzero (compare degrees in x).
      return ⟨mkH i x u v, ka ``KArith.mul_equal
        #[x, p.e, q.e, r.e, s.e, pb.e, qr.e, u.e, v.e, e, f, g, h]⟩
where
  left (i : Nat) (x : Expr) (p q : Poly) : CoreM Result := do
    let ⟨u, e⟩ ← mulP p b
    let ⟨v, f⟩ ← mulP q b
    return ⟨mkH i x u v, ka ``KArith.mul_left #[x, p.e, q.e, b.e, u.e, v.e, e, f]⟩
  right (j : Nat) (y : Expr) (r s : Poly) : CoreM Result := do
    let ⟨u, e⟩ ← mulP a r
    let ⟨v, f⟩ ← mulP a s
    return ⟨mkH j y u v, ka ``KArith.mul_right #[a.e, y, r.e, s.e, u.e, v.e, e, f]⟩

partial def powP (a : Poly) (n : Nat) : CoreM Result := do
  if n == 0 then return ⟨oneP, ka ``KArith.pow_zero' #[a.e]⟩
  if n == 1 then return ⟨a, ka ``KArith.pow_one' #[a.e]⟩
  if n == 2 then
    let ⟨q, f⟩ ← mulP a a
    return ⟨q, ka ``KArith.pow_sq #[a.e, q.e, f]⟩
  let even := n % 2 == 0
  let m := if even then n / 2 else n - 1
  let ⟨p, e⟩ ← powP a m
  let ⟨q, f⟩ ← mulP p (if even then p else a)
  return ⟨q, ka (if even then ``KArith.pow_twice else ``KArith.pow_succ')
    #[a.e, mkRawNatLit m, p.e, q.e, e, f]⟩

def subP (a b : Poly) : CoreM Result := do
  let ⟨u, e⟩ ← negP b
  let ⟨v, f⟩ ← addP a u
  return ⟨v, z ``subNF #[a.e, b.e, u.e, v.e, e, f]⟩

def diff (a b : Expr) (x y : Result) : CoreM Result := do
  let ⟨v, f⟩ ← subP x.nf y.nf
  return ⟨v, z ``subOp #[a, b, x.nf.e, y.nf.e, v.e, x.pf, y.pf, f]⟩

/-! ## Optional Laurent reduction

Some atoms may be chosen as unit axes (positive field elements)
and paired with inverse atoms. Given this basis, we can simplify
polynomials to take account of the unit relations. Do this occasionally,
keeping ordinary polynomial proofs and algorithms in between.
-/

structure Letter where
  i : Nat
  x : Expr
  deriving Inhabited

instance : BEq Letter := ⟨fun a b => a.i == b.i⟩

def Letter.poly (x : Letter) := mkH x.i x.x oneP zeroP

structure Axis where
  x : Letter
  y : Letter
  pos : Expr  -- positive x.poly
  posInv : Expr
  unit : Expr -- x.poly * y.poly = O
  deriving Inhabited

abbrev Basis := Array Axis

def Basis.mate? (b : Basis) (i : Nat) : Option Letter := b.findSome? fun a =>
  if i == a.x.i then some a.y else if i == a.y.i then some a.x else none

structure Monomial where
  vars : List Letter
  coeff : Coeff
  deriving Inhabited

def Monomial.poly (m : Monomial) : Poly :=
  m.vars.foldr (fun x p => mkH x.i x.x p zeroP) (.c m.coeff)

partial def Poly.terms (p : Poly) (vars := ([] : List Letter)) (ms : Array Monomial := #[]) :
    CoreM (Array Monomial) := withIncRecDepth do
  checkSystem "kshore"
  match p with
  | .c k => return if k.q == 0 then ms else ms.push ⟨vars.reverse, k⟩
  | .h i x r s _ =>
    s.terms vars (← r.terms (⟨i,x⟩::vars) ms)

def sameP (p : Poly) : Result := ⟨p, z ``same #[p.e]⟩

def chain (x : Expr) (p q : Result) : Result :=
  ⟨q.nf, z ``chained #[x, p.nf.e, q.nf.e, p.pf, q.pf]⟩

def quotient (a : Axis) (p : Poly) : CoreM Poly := do
  let mut q := zeroP
  for m in ← p.terms do
    let mut vars := m.vars
    for _ in [:(min (m.vars.count a.x) (m.vars.count a.y))] do
      vars := (vars.erase a.x).erase a.y
      q := (← addP q { m with vars }.poly).nf
  return q

/-- Reduce p to Laurent normal form: cancel the two letters
in each unit pair against each other. -/
def laurent (b : Basis) (p : Poly) : CoreM Result := do
  let mut out := sameP p
  for a in b do
    let u := out.nf
    let q ← quotient a u
    unless q.isZero do
      let x := a.x.poly
      let y := a.y.poly
      let ⟨v, e⟩ ← mulP x y
      let ⟨d, f⟩ ← subP oneP v
      let ⟨r, g⟩ ← mulP d q
      let ⟨t, j⟩ ← addP u r
      let pf := z ``cancel #[x.e, y.e, v.e, d.e, u.e, q.e, r.e, t.e, a.unit, e, f, g, j]
      out := chain p.e out ⟨t, pf⟩
  return out

/-- Try the inverse of a unit monomial. -/
def unitInv? (b : Basis) (p : Poly) : CoreM (Option Result) := do
  if b.isEmpty then return none
  let #[m] ← p.terms | return none
  let some xs := m.vars.mapM (fun x => b.mate? x.i) | return none
  let n : Monomial :=
    ⟨xs.mergeSort (fun x y => x.i <= y.i), makeCoeff m.coeff.q⁻¹⟩
  let q := n.poly

  let w ← mulP p q
  let r ← laurent b w.nf
  unless r.nf.isOne do throwError "internal: Laurent reduction"
  let t := chain (ka ``KArith.Op.mul #[p.e, q.e]) w r
  return some ⟨q, ka ``KArith.inv_mul #[p.e, q.e, t.pf]⟩

/-! ## Parsing

We collect guarded constraints and splits. Guard 0 means always.
Each split has two fresh guards to activate its left/right branch,
and placeholders (fresh fvars) for the branch assumptions in the
generated proofs. These only occur in proofs, never in expressions
we need to elaborate or run defeq tests on.
-/

/-- A certified `W a x` or, for `strict`, `S a x`. -/
structure Fact where
  a : Poly
  x : Poly
  strict : Bool
  pf : Expr
  deriving Inhabited

structure Branch where
  guard : Nat
  prop : Expr
  fvar : Expr
  deriving Inhabited

structure Split where
  hard : Bool
  order : Nat
  lhs : Branch
  rhs : Branch
  pf : Expr
  deriving Inhabited

structure State where
  axes : Basis := #[]
  subst : Array (Expr × Result) := #[]
  atoms : Array (Expr × Bool) := #[]
  cache : Std.HashMap Expr Result := ∅
  joins : Std.HashMap Expr Result := ∅
  clock : Nat := 0
  splits : Array (Nat × Split) := #[]
  facts : Array (Nat × Fact) := #[]

abbrev M := StateRefT State MetaM

def tick : M Nat := modifyGet fun s => (s.clock, { s with clock := s.clock + 1 })

def emit (g : Nat) (f : Fact) : M Unit :=
  modify fun s => { s with facts := s.facts.push (g, f) }

def choice (g : Nat) (hard : Bool) (time : Nat) (p q pf : Expr) :
    M (Branch × Branch) := do
  let i := 2 * (← get).splits.size + 1
  let l : Branch := ⟨i, p, .fvar (← mkFreshFVarId)⟩
  let r : Branch := ⟨i+1, q, .fvar (← mkFreshFVarId)⟩
  modify fun s => { s with splits := s.splits.push (g, ⟨hard, time, l, r, pf⟩) }
  return (l, r)

def choiceW (time : Nat) (a x b y : Poly) (pf : Expr) : M Unit := do
  let (l, r) ← choice 0 false time (z ``W #[a.e, x.e]) (z ``W #[b.e, y.e]) pf
  emit l.guard ⟨a, x, false, l.fvar⟩
  emit r.guard ⟨b, y, false, r.fvar⟩

/-! ### Expressions in the field and under the real embedding -/

-- Derived atoms for inverses/max are matched on the nose (their
-- arguments already in polynomial normal form). For other atoms
-- we compare by defeq, within reducible-and-instances transparency.

def atomP (x : Expr) (derived := false) : M Result := do
  unless derived do
    for (v, r) in (← get).subst do
      if ← isDefEq x v then return r
  let atoms := (← get).atoms
  for i in [:atoms.size] do
    let (y, b) := atoms[i]!
    if derived == b && (x == y || (!b && (← isDefEq x y))) then return mk i y
  modify fun s => { s with atoms := s.atoms.push (x, derived) }
  return mk atoms.size x
where mk i y := (⟨mkH i y oneP zeroP, ka ``KArith.atom #[y]⟩ : Result)

inductive Side
  | k
  | r
deriving BEq, Inhabited

def Side.embed (s : Side) (x : Expr) :=
  if s == .k then x else z ``incl #[x]

def Side.op (s : Side) (n : Name) :=
  if s == .k then kconst n else mkApp (mkConst n) (mkConst ``fieldR)
def Side.ord (s : Side) (n : Name) :=
  mkApp (s.op n) (if s == .k then zc ``ordK else mkConst ``ordR)

-- `pf` is the computation certificate in K. When parsing a real
-- operation we also wrap with the corresponding embedding lemma.

def castResult (s : Side) (n : Name) (args : Array Expr) (p : Poly) (pf : Expr) : Result :=
  ⟨p, if s == .k then pf else z n (args ++ #[p.e, pf])⟩

def invP (a : Poly) : M Result := do
  match a with
  | .c k =>
    if k.q == 0 then return ⟨zeroP, kconst ``KArith.inv_z⟩
    let b := Poly.c (makeCoeff k.q⁻¹)
    let e ← mulP a b
    return ⟨b, ka ``KArith.inv_mul #[a.e, b.e, e.pf]⟩
  | _ =>
    if let some v ← unitInv? (← get).axes a then return v
    atomP (ka ``KArith.Op.inv #[a.e]) true

def joinP (time : Nat) (x y : Poly) : M Result := do
  let t := mkApp2 (Side.k.ord ``MaxOp) x.e y.e
  if let some r := (← get).joins[t]? then return r
  let ⟨w, e⟩ ← atomP t true
  modify fun s => { s with joins := s.joins.insert t ⟨w, e⟩ }
  for (v, n) in [(x, ``joinLeft), (y, ``joinRight)] do
    let ⟨u, f⟩ ← subP w v
    emit 0 ⟨zeroP, u, false, z n #[x.e, y.e, w.e, u.e, e, f]⟩
  let ⟨a, f⟩ ← subP x w
  let ⟨b, g⟩ ← subP y w
  choiceW time zeroP a zeroP b (z ``joinCases #[x.e, y.e, w.e, a.e, b.e, e, f, g])
  return ⟨w, e⟩

def nat? (x : Expr) : M (Option Nat) := do
  if let some n := x.rawNatLit? then return some n
  let some n := x.nat? | return none
  if ← isDefEq x (mkRawNatLit n) then return some n
  return none

def numeral? (s : Side) (x : Expr) (n : Nat) : M (Option Result) := do
  if n == 0 && (← isDefEq x (s.op ``KArith.Op.zero)) then
    return some (castResult s ``Cast.zero #[] zeroP (kconst ``KArith.zero))
  if n == 1 && (← isDefEq x (s.op ``KArith.Op.one)) then
    return some (castResult s ``Cast.one #[] oneP (kconst ``KArith.one))
  let b := mkRawNatLit n
  if ← isDefEq x (mkApp (s.op ``KArith.Op.cast) b) then
    return some (castResult s ``Cast.natural #[b] (.c (← mkCoeff n)) (ka ``KArith.Code.ofNat #[b]))
  return none

def scientific? (s : Side) (m b e : Expr) : M (Option Result) := do
  let some n ← nat? m | return none
  let some k ← nat? e | return none
  unless k ≤ 512 && n.log2 ≤ 65536 do return none
  if b.isConstOf ``Bool.true then
    let c ← mkCoeff ((n : Rat) / 10^k)
    let p := mkRawNatLit c.q.num.toNat
    let d := mkRawNatLit (c.q.den - 1)
    return some (castResult s ``Cast.sci #[m, b, e] (.c c)
      (ka ``KArith.Code.sciTrue #[m, e, p, d, truth]))
  else if b.isConstOf ``Bool.false then
    let c ← mkCoeff ((n : Rat) * 10^k)
    return some (castResult s ``Cast.sci #[m, b, e] (.c c)
      (ka ``KArith.Code.sciFalse #[m, e]))
  return none

def headName (e : Expr) := e.getAppFn.constName?.getD .anonymous

private def Poly.constant : Poly → Bool
  | .c _ => true
  | _ => false

/-- Certificate `embed s x = nf`. Check operation heads against the
field API to guard against nonstandard instances etc. -/
partial def parse (s : Side) (x : Expr) : M Result := withIncRecDepth do
  checkSystem "kshore"
  let x := x.headBeta.consumeMData
  let key := s.embed x
  if let some r := (← get).cache[key]? then return r
  let r ← go x key
  modify fun st => { st with cache := st.cache.insert key r }
  return r
where
  go (x key : Expr) : M Result := do
    let .app f b := x | return ← atomP key
    let n := headName f
    if s == .k then
      let possible := n == ``incl ||
        (n == ``DFunLike.coe && f.isApp && headName f.appArg! == ``K.real)
      if possible && (← isDefEq f (zc ``incl)) then return ← parse .r b
    if n == ``Nat.cast then
      if let some k ← nat? b then
        if let some r ← numeral? s x k then return r
    let b' := s.embed b
    if n == ``Neg.neg && (← isDefEq f (s.op ``KArith.Op.neg)) then
      let ⟨p, h⟩ ← parse s b
      let ⟨q, e⟩ ← negP p
      return castResult s ``Cast.neg #[b] q (ka ``KArith.neg #[b', p.e, q.e, h, e])
    if n == ``Inv.inv && (← isDefEq f (s.op ``KArith.Op.inv)) then
      let ⟨p, h⟩ ← parse s b
      let ⟨q, e⟩ ← invP p
      return castResult s ``Cast.inv #[b] q (ka ``KArith.inv #[b', p.e, q.e, h, e])
    if n == ``abs && (← isDefEq f (s.ord ``AbsOp)) then
      let t ← tick
      let ⟨p, h⟩ ← parse s b
      let ⟨q, e⟩ ← negP p
      let ⟨w, g⟩ ← joinP t p q
      return castResult s ``Cast.absVal #[b] w (z ``absVal #[b', p.e, q.e, w.e, h, e, g])
    let .app g a := f | return ← atomP key
    if n == ``OfScientific.ofScientific then
      if let .app op m := g then
        if ← isDefEq op (s.op ``KArith.Op.sci) then
          if let some r ← scientific? s m a b then return r
    if n == ``OfNat.ofNat then
      if let some k := a.rawNatLit? then
        if let some r ← numeral? s x k then return r
    let a' := s.embed a
    if (n == ``HPow.hPow || n == ``Pow.pow) && (← isDefEq g (s.op ``KArith.Op.pow)) then
      if let some k ← nat? b then
        let ⟨p, h⟩ ← parse s a
        if k ≤ 32 || (k ≤ 65536 && p.constant) then
          let ⟨q, e⟩ ← powP p k
          if k == 2 then emit 0 ⟨zeroP, q, false, z ``sqW #[p.e, q.e, e]⟩
          return castResult s ``Cast.pow #[a, b] q (ka ``KArith.pow #[a', b, p.e, q.e, h, e])
    if (n == ``HAdd.hAdd || n == ``Add.add) && (← isDefEq g (s.op ``KArith.Op.add)) then
      let ⟨p, h⟩ ← parse s a
      let ⟨q, k⟩ ← parse s b
      let ⟨r, e⟩ ← addP p q
      return castResult s ``Cast.add #[a, b] r (ka ``KArith.add #[a', b', p.e, q.e, r.e, h, k, e])
    if (n == ``HSub.hSub || n == ``Sub.sub) && (← isDefEq g (s.op ``KArith.Op.sub)) then
      let d ← diff a' b' (← parse s a) (← parse s b)
      return castResult s ``Cast.sub #[a, b] d.nf d.pf
    if (n == ``HMul.hMul || n == ``Mul.mul || n == ``KArith.Op.mul) &&
        (← isDefEq g (s.op ``KArith.Op.mul)) then
      let ⟨p, h⟩ ← parse s a
      let ⟨q, k⟩ ← parse s b
      let ⟨r, e⟩ ← mulP p q
      return castResult s ``Cast.mul #[a, b] r (ka ``KArith.mul #[a', b', p.e, q.e, r.e, h, k, e])
    if (n == ``HDiv.hDiv || n == ``Div.div) && (← isDefEq g (s.op ``KArith.Op.div)) then
      let ⟨p, h⟩ ← parse s a
      let ⟨q, k⟩ ← parse s b
      let ⟨i, hi⟩ ← invP q
      let ⟨r, e⟩ ← mulP p i
      return castResult s ``Cast.div #[a, b] r
        (ka ``KArith.div #[a', b', p.e, q.e, i.e, r.e, h, k, hi, e])
    if n == ``Max.max && (← isDefEq g (s.ord ``MaxOp)) then
      let t ← tick
      let ⟨p, h⟩ ← parse s a
      let ⟨q, k⟩ ← parse s b
      let ⟨r, e⟩ ← joinP t p q
      return castResult s ``Cast.join #[a, b] r (z ``join #[a', b', p.e, q.e, r.e, h, k, e])
    if n == ``Min.min && (← isDefEq g (s.ord ``MinOp)) then
      let t ← tick
      let ⟨p, h⟩ ← parse s a
      let ⟨q, k⟩ ← parse s b
      let ⟨u, f⟩ ← negP p
      let ⟨v, g⟩ ← negP q
      let ⟨w, e⟩ ← joinP t u v
      let ⟨r, i⟩ ← negP w
      return castResult s ``Cast.meet #[a, b] r
        (z ``meet #[a', b', p.e, q.e, u.e, v.e, w.e, r.e, h, k, f, g, e, i])
    atomP key

/-! ### Propositions and products -/

def Side.type (s : Side) := if s == .k then zc ``K else mkConst ``Real

def side (ty : Expr) : M Side := do
  if ← isDefEq ty Side.k.type then return .k
  if ← isDefEq ty Side.r.type then return .r
  throwError "expected K or ℝ, got {ty}"

def checkZoom (inst : Expr) : M Unit := do
  unless ← isDefEq inst Ctx.zoom do throwError "unexpected Zoom"

def compareFact (p : Expr) (neg : Bool) (h : Expr) : M Fact := do
  let (strict, ty, x, y) ← args
  let s ← side ty
  let args := #[toExpr strict, x, y]
  let ok ← withTransparency .default <|
    isDefEq p (mkAppN (s.ord ``KArith.Less) args)
  unless ok do throwError "unexpected inequality: {p}"
  let a ← parse s x
  let b ← parse s y
  if neg then
    let h := mkAppN (s.ord ``KArith.Less.of_not) (args.push h)
    build s (!strict) y x b a h
  else build s strict x y a b h
where
  args : M (Bool × Expr × Expr × Expr) := do
    if let some t := p.lt? then return (true, t)
    if let some t := p.le? then return (false, t)
    if let some (ty, _, y, x) := p.app4? ``GT.gt then return (true, ty, x, y)
    if let some (ty, _, y, x) := p.app4? ``GE.ge then return (false, ty, x, y)
    throwError "expected comparison: {p}"
  build (s : Side) (strict : Bool) (x y : Expr) (a b : Result) (h : Expr) : M Fact := do
    let ⟨v, e⟩ ← diff (s.embed y) (s.embed x) b a
    let n := if s == .k then (if strict then ``mkLt else ``mkLe)
      else if strict then ``realLt else ``realLe
    let unit := if strict && s == .r then oneP else zeroP
    return ⟨unit, v, strict, z n #[x, y, v.e, h, e]⟩

def sign (b : Bool) (p : Expr) := if b then mkApp (mkConst ``Not) p else p

/-- Assert `p` (or `¬p` if neg), with proof h. Also return the packet
of constraints, if there was no logical split (so all with guard g). -/
partial def feed (hard : Bool) (g : Nat) (p : Expr) (neg : Bool) (h : Expr) :
    M (Option (Array Fact)) := withIncRecDepth do
  checkSystem "kshore"
  let p := p.headBeta.consumeMData
  if let some q := p.not? then
    return ← feed hard g q (!neg) (if neg then raw ``doubleNot #[q, h] else h)
  if let some (x, y) := p.and? then
    if neg then return ← splitCase x y (raw ``noAnd #[x, y, h])
    else return ← both x y h
  if let some (x, y) := p.app2? ``Or then
    if neg then return ← both x y (raw ``noOr #[x, y, h])
    else return ← splitCase x y h
  if let some (_, x, y) := p.ne? then
    let q ← mkEq x y
    return ← feed hard g (sign true q) neg h
  if let some (ty, x, y) := p.eq? then
    return ← via (mkApp2 ((← side ty).ord ``testEq) x y)
  if let some (i, d, x, y) := p.app4? ``LapEq then
    checkZoom i
    return ← via (z ``LapEq.pair #[d, x, y])
  if let some (i, x, t) := p.app3? ``AtLeast then
    checkZoom i
    return ← via (z ``AtLeast.lap_iff #[x, t])
  if p.isAppOf ``Membership.mem then
    -- Interval notation
    let q ← withTransparency .default <| whnf p
    if q.and?.isSome then return ← feed hard g q neg h
  if let some (i, d, x, y) := p.app4? ``Lap then
    checkZoom i
    let a ← parse .k x
    let b ← parse .k y
    let ⟨r, e⟩ ← parse .k d
    let ⟨v, f⟩ ← if neg then diff x y a b else diff y x b a
    send ⟨r, v, neg, z (if neg then ``notLap else ``mkLap) #[d, x, y, r.e, v.e, h, e, f]⟩
  else send (← compareFact p neg h)
where
  via (e : Expr) : M (Option (Array Fact)) := do
    let some (l, r) := (← inferType e).iff? | throwError "internal: expected iff"
    feed hard g r neg (raw ``equivSign #[toExpr neg, l, r, e, h])
  send (f : Fact) : M (Option (Array Fact)) := do emit g f; return some #[f]
  both (x y k : Expr) : M (Option (Array Fact)) := do
    let a ← feed hard g x neg (.proj ``And 0 k)
    let b ← feed hard g y neg (.proj ``And 1 k)
    if let (some l, some r) := (a, b) then return some (l ++ r)
    return none
  splitCase (x y k : Expr) : M (Option (Array Fact)) := do
    let (l, r) ← choice g hard (← tick) (sign neg x) (sign neg y) k
    discard <| feed hard l.guard x neg l.fvar
    discard <| feed hard r.guard y neg r.fvar
    return none

def typeOf (x : Expr) : M Expr := do
  let p ← instantiateMVars (← inferType x)
  return p.headBeta.consumeMData

def product (f g : Fact) : M (Option Fact) := do
  if f.strict && g.strict then
    if g.a.isZero then return ← multiply f g
    if f.a.isZero then return ← multiply g f
    let ⟨c, e⟩ ← mulP f.a g.a
    let ⟨v, h⟩ ← mulP f.x g.x
    let pf := z ``prodS #[f.a.e, f.x.e, g.a.e, g.x.e, c.e, v.e, f.pf, g.pf, e, h]
    return ← send ⟨c, v, true, pf⟩
  if g.strict then return ← multiply f g
  if f.strict then return ← multiply g f
  if g.a.isZero then return ← multiply f g
  if f.a.isZero then return ← multiply g f
  let ⟨c, e⟩ ← mulP f.a g.x
  let ⟨d, i⟩ ← mulP g.a f.x
  let ⟨v, h⟩ ← mulP f.x g.x
  choiceW (← tick) c v d v
    (z ``prodW #[f.a.e, f.x.e, g.a.e, g.x.e, c.e, d.e, v.e, f.pf, g.pf, e, i, h])
  return none
where
  send (u : Fact) : M (Option Fact) := do emit 0 u; return some u
  multiply (u t : Fact) : M (Option Fact) := do
    let ⟨b, e⟩ ← mulP u.a t.x
    let ⟨v, h⟩ ← mulP u.x t.x
    let hy :=
      if t.strict then z (if u.strict then ``posS else ``nnS) #[t.a.e, t.x.e, t.pf]
      else z ``nnW #[t.x.e, t.pf]
    send ⟨b, v, u.strict, z (if u.strict then ``mulS else ``mulW)
      #[u.a.e, u.x.e, t.x.e, b.e, v.e, u.pf, hy, e, h]⟩

/-- Multiply two packets of facts (regardless of whether some facts
are duplicates). -/
def products (xs ys : Array Fact) : M (Option (Array Fact)) := do
  let n := xs.size * ys.size
  if n > 32 then throwError "too many product terms"
  let mut out := #[]
  for x in xs do
    for y in ys do
      checkSystem "kshore"
      let some r ← product x y
        | if n == 1 then return none
          else throwError "packet product would need splitting"
      out := out.push r
  return some out

def hint (hs : List Expr) : M Unit := do
  let h :: rest := hs | throwError "empty hint"
  let mut f ← readFact h
  if let [y] := rest then
    let p ← typeOf h
    if let some (ty, x₁, x₂) := p.eq? then
      check y ty
      let op := (← side ty).op ``KArith.eq_mul_right
      discard <| readFact (mkApp4 op x₁ x₂ y h)
      return
    if let some (_, d, x₁, x₂) := p.app4? ``LapEq then
      check y Side.k.type
      discard <| readFact (z ``LapEq.mul #[d, x₁, x₂, h, y])
      return
  for t in rest do
    let some a := f | throwError "expected inequalities without splitting"
    let some b ← readFact t | throwError "expected inequalities without splitting"
    f ← products a b
where
  check (y ty : Expr) : M Unit := do
    unless ← isDefEq (← typeOf y) ty do throwError "expected a scalar multiplier"
  readFact (h : Expr) : M (Option (Array Fact)) := do
    feed false 0 (← typeOf h) false h

/-! ### Unit hints -/

def single (p : Poly) : M Letter := do
  if let .h i x a b _ := p then
    if a.isOne && b.isZero then return ⟨i, x⟩
  throwError "expected positivity of a single unit atom"

def axis (f : Fact) : M Unit := do
  unless f.strict do throwError "expected strict unit positivity"
  let b := (← get).axes
  let x ← single f.x
  let u := f.x.e
  let yInv ← atomP (ka ``KArith.Op.inv #[u]) true
  let y ← single yInv.nf
  if x == y || (b.mate? x.i).isSome || (b.mate? y.i).isSome then
    throwError "repeated unit"
  let v := yInv.nf.e
  let p := z ``posS #[f.a.e, u, f.pf]
  let a : Axis :=
    ⟨x, y, p,
     z ``axisInvPos #[u, v, p, yInv.pf],
     z ``axisMul #[u, v, p, yInv.pf]⟩
  modify fun s => { s with axes := b.push a }

/-- Equality hints (in K) here are used as replacements for
atoms. Only applied from then on, so the order matters. -/
def unitHint (h : Expr) : M Unit := do
  let p ← typeOf h
  if let some (ty, x, y) := p.eq? then
    unless ← isDefEq ty Side.k.type do throwError "expected equation in K"
    let v ← parse .k y
    let r : Result := ⟨v.nf, z ``chained #[x, y, v.nf.e, h, v.pf]⟩
    modify fun s => { s with subst := s.subst.push (x, r) }
  else
    let some #[f] ← feed false 0 p false h | throwError "expected one unit"
    axis f

/-! ### Alignment heuristic

Given the (guarded) facts in ordinary polynomial form,
first reduce to Laurent. For each fact we seek some shifts,
i.e. factors that are products of integer powers of the units.
We'll multiply the whole fact (including the lap unit)
by that factor, which preserves its meaning.

Connect facts by monomials equal up to unit shifts. In each
component we align monomials by BFS. Each monomial shape
(after removing unit letters) gets a target shift; we include
each fact with shifts to land each of its monomials at its target.
In the dimensionally consistent case that's just one shift per
fact (we're just normalizing the whole system to common units).
-/

def reduce (b : Basis) (f : Fact) : CoreM Fact := do
  let ⟨a, e⟩ ← laurent b f.a
  let ⟨x, g⟩ ← laurent b f.x
  if a.e == f.a.e && x.e == f.x.e then return f
  return ⟨a, x, f.strict, z (if f.strict then ``congS else ``congW)
    #[f.a.e, f.x.e, a.e, x.e, f.pf, e, g]⟩

abbrev Shift := Array Int
abbrev Shape := List Nat
structure Spot where
  key : Shape
  exp : Shift
  deriving Inhabited

def destruct (b : Basis) (m : Monomial) : Spot where
  key := (m.vars.filter (fun x => (b.mate? x.i).isNone)).map Letter.i
  exp := b.map fun a => (m.vars.count a.x : Int) - (m.vars.count a.y : Int)

def factor (b : Basis) (s : Shift) : CoreM (Poly × Expr) := do
  let mut p := oneP
  let mut pos := zc ``posOne
  for a in b, i in s do
    if i.natAbs > 32 then throwError "unit shift too large"

    let (x, h) := if i ≥ 0 then (a.x.poly, a.pos) else (a.y.poly, a.posInv)
    for _ in [:i.natAbs] do
      if p.isOne then
        p := x
        pos := h
      else
        let ⟨q, e⟩ ← mulP p x
        pos := z ``posProd #[p.e, x.e, q.e, pos, h, e]
        p := q
  return (p, pos)

def shifted (b : Basis) (f : Fact) (s : Shift) : CoreM Fact := do
  if s.all (· == 0) then return f
  let (y, pos) ← factor b s
  let ⟨a, e⟩ ← mulP f.a y
  let ⟨x, g⟩ ← mulP f.x y
  reduce b ⟨a, x, f.strict, z (if f.strict then ``mulS else ``upW)
    #[f.a.e, f.x.e, y.e, a.e, x.e, f.pf, pos, e, g]⟩

def align (b : Basis) (facts : Array (Nat × Fact)) : CoreM (Array (Nat × Fact)) := do
  if b.isEmpty then return facts
  let fs ← facts.mapM fun (guard,f) => do return (guard, ← reduce b f)
  let spots ← fs.mapM fun (_,f) => do
    return ((← f.x.terms) ++ (← f.a.terms)).map (destruct b)
  let mut link : Std.HashMap Shape (Array (Nat × Shift)) := ∅
  for h : i in [:spots.size] do
    for p in spots[i] do
      link := link.insert p.key ((link.getD p.key #[]).push (i, p.exp))
  let mut shifts : Array (Array Shift) := Array.replicate fs.size #[]
  let anchors := #[⟨[], Array.replicate b.size 0⟩] ++ spots.flatten

  for p in anchors do
    let mut wave := #[p]
    -- At most one expansion per key.
    for _ in [:link.size] do
      let now := wave
      if now.isEmpty then break
      wave := #[]
      for r in now do
        checkSystem "kshore"
        let some rows := link[r.key]? | continue
        link := link.erase r.key
        for (i, e) in rows do
          let s := Array.zipWith (· - ·) r.exp e
          if !shifts[i]!.contains s then
            shifts := shifts.modify i (·.push s)
            for t in spots[i]! do
              wave := wave.push ⟨t.key, Array.zipWith (· + ·) t.exp s⟩
  let mut out := #[]
  for (guard,f) in fs, ss in shifts do
    if ss.isEmpty then out := out.push (guard,f)
    for s in ss do out := out.push (guard, ← shifted b f s)
  return out

/-! ## Linear programming

A tiny homogeneous tableau, since we'll ask a series of related
questions (and want low cost per question). `basic` variables
expressed as linear combinations of `free` (nonbasic) ones.
A variable is a polynomial to test, or a monomial; we allow
assignments to monomials in looking for feasibility.

Query feasibility imposing on variables lower bounds of 0, or
of 1 (for strict positivity), or leaving them unbounded. Dual
simplex from nonbasic variables at their bounds (or zero), using
Bland's rule (if possible we can always just enter with an unbounded
variable -- it then never leaves). If infeasible we read off a
certificate from a violated tableau row; we don't need the model
in the feasible case.

This part and the LP orchestration only search. Successful
steps are accredited separately, through polynomial certificates.
-/

namespace LP

structure Table where
  basic : Array Nat
  free : Array Nat
  mat : Array (Array Rat)
  deriving Inhabited

structure Entries where
  vars : Std.HashMap (List Nat) Nat := ∅
  data : Array (Nat × Nat × Rat) := #[]

partial def collect (i : Nat) (p : Poly) (vars : List Nat) (e : Entries) :
    CoreM Entries := withIncRecDepth do
  checkSystem "kshore"
  match p with
  | .c k =>
    if k.q == 0 then return e
    let j := e.vars.getD vars e.vars.size
    return ⟨e.vars.insert vars j, e.data.push (i, j, k.q)⟩
  | .h n _ a b _ =>
    collect i b vars (← collect i a (n :: vars) e)

def start (ps : Array Poly) : CoreM Table := do
  let mut e : Entries := {}
  for h : i in [:ps.size] do
    e ← collect i ps[i] [] e
  let mut mat := Array.replicate ps.size (Array.replicate e.vars.size (0:Rat))
  for (i, j, q) in e.data do
    mat := mat.modify i (·.set! j q)
  return ⟨.range ps.size, (.range e.vars.size : Array Nat).map (ps.size + ·), mat⟩

private def negScal (r : Array Rat) (j : Nat) : Array Rat :=
  let a := - r[j]!⁻¹
  let s := r.set! j (-1)
  if a == 1 then s
  else if a == -1 then s.map (- ·)
  else s.map fun q => if q == 0 then q else q*a

private def elim (v r : Array Rat) (j : Nat) : Array Rat := Id.run do
  let q := v[j]!
  if q == 0 then return v
  let mut u := v.set! j 0
  let one := q == 1
  let neg := q == -1
  for h : k in [:r.size] do
    let s := r[k]
    if s != 0 then
      let w := if one then s else if neg then -s else q*s
      u := u.modify k fun t => if t == 0 then w else t+w
  return u

private def pivot (t : Table) (i j : Nat) : Table := Id.run do
  let a := t.basic[i]!
  let b := t.free[j]!
  let r := negScal t.mat[i]! j
  let mut m := t.mat.set! i r
  for k in [:m.size] do
    if k != i then m := m.modify k (elim · r j)
  return ⟨t.basic.set! i b, t.free.set! j a, m⟩

inductive Bound
  | off
  | weak
  | strict
deriving BEq, Inhabited

open LP.Bound
abbrev Bounds := Array Bound

private def bd (b : Bounds) (i : Nat) := b[i]?.getD .off

private def violated (t : Table) (b : Bounds) : Option Nat := Id.run do
  let mut cols := #[]
  for h : j in [:t.free.size] do
    if bd b t.free[j] == strict then cols := cols.push j
  let mut best := b.size
  let mut choice := none
  for h : i in [:t.basic.size] do
    let k := t.basic[i]
    if k ≥ best then continue
    let d := b[k]!
    if d == off then continue
    let r := t.mat[i]!
    let mut s : Rat := if d == strict then -1 else 0
    for j in cols do
      let q := r[j]!
      if q != 0 then s := s + q
    if s < 0 then
      best := k
      choice := some i
  return choice

private def entering (t : Table) (b : Bounds) (i : Nat) : Option Nat := Id.run do
  let mut best := b.size
  let mut choice := none
  let r := t.mat[i]!
  for h : j in [:t.free.size] do
    let q := r[j]!
    if q != 0 then
      let k := t.free[j]
      if bd b k == off then return some j
      if k < best && q > 0 then
        best := k
        choice := some j
  return choice

abbrev Cert := Array (Nat × Rat)

private def readCert (t : Table) (i : Nat) : Cert := Id.run do
  let mut out := #[(t.basic[i]!, (1 : Rat))]
  let r := t.mat[i]!
  for h : j in [:t.free.size] do
    let q := r[j]!
    if q != 0 then out := out.push (t.free[j], -q)
  return out

abbrev Search := StateT Table CoreM

private partial def solve (b : Bounds) (t : Table) :
    CoreM (Option Cert × Table) := do
  checkSystem "kshore"
  let some i := violated t b | return (none, t)
  let some j := entering t b i | return (some (readCert t i), t)
  solve b (pivot t i j)

def query (b : Bounds) : Search (Option Cert) := solve b

end LP

/-! ## The infinitesimal algorithm

The basic problem:

* W facts `Lap a 0 x` say "x nonnegative up to an infinitesimal
  fraction of |a|". The scale `a` may be zero (exact constraint).
* S facts `¬Lap a x 0` are the strict constraints: x positive and
  dominating its scale up to a real factor.
* Here a, x are polynomials. As usual for an LP solver, we're only
  interested in what follows additively (monomials treated as free).

In `stage` below we run a saturation algorithm.

1. Keep an active set of formally nonzero scales of W, initially all.
   Drop W facts on any other nonzero scale. Let c be an active
   scale of largest absolute value (or 0 if none). Now the LP
   cone of all remaining facts, i.e. rational nonnegative
   combinations of their x's, gives W facts up to infinitesimals
   on scale c.
2. Saturate: if for an S fact we find -x in this cone (i.e. an
   LP certificate of zero with that fact contributing), then its
   scale a must itself be infinitesimal in comparison with c.
   Add a and -a to the cone.
3. Shrink the active set to those a with both ±a in the saturated
   cone. If this changed nothing, we can conclude c = 0; now just
   testing inconsistency in ordinary linear arithmetic, with W
   treated as exact and S strict, will do.
4. In fact we do this last test early each time through. If consistent,
   give up. Otherwise we keep its certificate, to finish the
   contradiction proof when we get c = 0 -- or sometimes to
   shortcut, e.g. if it already contains a strict constraint at
   scale c.

Why this can work well (not needed for correctness): If exact LP
succeeds in step 4, there's a real assignment satisfying all
remaining W and S (every positive real dominates every real
up to a factor). And an assignment after shrinking could be
lifted to one before shrinking, if we use ordered real vector
spaces. Indeed, tack on a leading term, a solution to the weak
LP at step 3 (constant treated homogeneously, just another monomial). By LP duality we can take the leading term such
that it vanishes on no dropped scale, and makes each strict
constraint positive unless forced zero (take a generic relative
interior point). For strict constraints forced zero, their scale is
forced zero too. This lifts easily -- even the W constraints on
dropped scales now hold since leading term suffices for them.
-/

namespace Arch

open LP

/-- A scale and its negative. -/
structure Scale where
  a : Poly
  neg : Result
deriving Inhabited

/-- LP variables first include all facts; then each nonzero scale and
its negative (for step 2 and the tests in step 3); then monomials.
Index 0 in `scales` for scale zero. -/
structure Problem where
  facts : Array (Nat × Fact)
  scales : Array Scale
  id : Array Nat
  polys : Array Poly

def problem (facts : Array (Nat × Fact)) : CoreM Problem := do
  let mut ss : Array Scale := #[⟨zeroP, ← negP zeroP⟩]
  let mut ids := #[]
  let mut ps := facts.map (·.2.x)
  for (_, f) in facts do
    let i := ss.findIdx fun s => s.a.e == f.a.e
    ids := ids.push i
    if i == ss.size then
      let r ← negP f.a
      ss := ss.push ⟨f.a, r⟩
      ps := (ps.push f.a).push r.nf
  return ⟨facts, ss, ids, ps⟩

variable (p : Problem)

def fact (i : Nat) : Fact := p.facts[i]!.2
def row (a : Nat) : Nat := p.facts.size + 2 * (a-1)

/-! ### Certificate reconstruction -/

inductive Step where
  | trigger (scale hit : Nat) (cert : Cert)
  | tight (scale : Nat) (plus minus : Cert)

structure Line where
  x : Poly
  proof : Expr
deriving Inhabited

private partial def sum (c : Expr) (xs : Array Line) (i j : Nat) :
    CoreM Line := do
  if i >= j then return ⟨zeroP, z ``emptyW #[c]⟩
  if i + 1 == j then return xs[i]!
  let k := (i+j)/2
  let ⟨a, ha⟩ ← sum c xs i k
  let ⟨b, hb⟩ ← sum c xs k j
  let ⟨t, e⟩ ← addP a b
  return ⟨t, z ``addW #[c, a.e, b.e, t.e, ha, hb, e]⟩

private def scaleBy (c : Expr) (q : Rat) (x : Poly) (h : Expr) :
    CoreM Line := do
  if q == 1 then return ⟨x, h⟩
  unless q > 0 do throwError "expected positive coefficient"
  let k ← mkCoeff q
  let ⟨t, e⟩ ← mulP x (.c k)
  return ⟨t, z ``scaleW #[c, x.e, t.e, k.code, h, truth, e]⟩

/-- c and lines W c x for LP variables currently in cone. -/
structure Lines where
  c : Expr
  proof : Array (Option Expr)
  tiny : Array (Option Expr)

private def getLine (ls : Lines) (i : Nat) : CoreM Expr := do
  let some h := ls.proof[i]! | throwError "missing LP line"
  return h

private def cut (ls : Lines) (cert : Cert) (hit : Nat) (target : Poly) :
    CoreM Expr := do
  let some (_, q) := cert.find? (·.1 == hit) | throwError "missing certificate term"
  let mut out := #[]
  for (i, r) in cert do
    if i != hit then
      out := out.push (← scaleBy ls.c (r/q) p.polys[i]! (← getLine ls i))
  let l ← sum ls.c out 0 out.size
  unless l.x.e == target.e do throwError "LP certificate did not check"
  return l.proof

-- Build c out of the active scales and certify it dominates them.

private def cover (active : Array Nat) : Expr × Array (Option Expr) := Id.run do
  let mut c := zeroP.e
  let mut prev := #[]
  for a in active do
    let v := p.scales[a]!.a.e
    let first := prev.isEmpty
    prev := prev.push c
    c := if first then v else z ``top #[c, v]
  let mut dom := Array.replicate p.scales.size none
  let mut h := z ``domRefl #[c]
  for i in (List.range active.size).reverse do
    let a := active[i]!
    if i == 0 then dom := dom.set! a (some h)
    else
      let args := #[prev[i]!, p.scales[a]!.a.e, c, h]
      dom := dom.set! a (some (z ``domRight args))
      h := z ``domLeft args
  return (c, dom)

private def initLines (active : Array Nat) : Lines := Id.run do
  let (c, dom) := cover p active
  let mut proofs := Array.replicate p.polys.size none
  -- It's OK to include facts on irrelevant branches here; only
  -- those on the current branch will occur in the certificates.
  for i in [:p.facts.size] do
    let f := fact p i
    let a := p.id[i]!
    let pf :=
      if f.strict then some (z ``dropS #[f.a.e, c, f.x.e, f.pf])
      else if f.a.e == c then some f.pf
      else if a == 0 then some (z ``weakenZ #[c, f.x.e, f.pf])
      else dom[a]!.map fun h => z ``weaken #[f.a.e, c, f.x.e, f.pf, h]
    proofs := proofs.set! i pf
  return ⟨c, proofs, Array.replicate p.scales.size none⟩

-- Arguments ready for trigger or absurdZ.

private def clash (ls : Lines) (hit : Nat) (cert : Cert) :
    CoreM (Array Expr) := do
  let f := fact p hit
  unless f.strict do throwError "expected strict"
  let r ← negP f.x
  let h ← cut p ls cert hit r.nf
  return #[f.a.e, ls.c, f.x.e, r.nf.e, f.pf, h, r.pf]

private def proveStep (ls : Lines) (step : Step) : CoreM Lines := do
  match step with
  | .trigger i hit cert =>
    let ⟨a, ⟨b, e⟩⟩ := p.scales[i]!
    let h := z ``trigger (← clash p ls hit cert)
    put i h (z ``nullElim #[ls.c, a.e, h]) (z ``nullNeg #[ls.c, a.e, b.e, h, e])
  | .tight i plus minus =>
    -- Certificates *testing* plus or minus, proving opposite.
    let ⟨a, ⟨b, e⟩⟩ := p.scales[i]!
    let ha ← cut p ls minus (row p i + 1) a
    let hb ← cut p ls plus (row p i) b
    let h := z ``nullIntro #[ls.c, a.e, b.e, ha, hb, e]
    put i h ha hb
where
  put (i : Nat) (h ha hb : Expr) : CoreM Lines := do
    let j := row p i
    return ⟨ls.c, (ls.proof.set! j (some ha)).set! (j+1) (some hb),
      ls.tiny.set! i (some h)⟩

private def proveZero (ls : Lines) (active : Array Nat) : CoreM Expr := do
  let mut acc : Option (Expr × Expr) := none
  for i in active do
    let a := p.scales[i]!.a.e
    let some h := ls.tiny[i]! | throwError "missing scale proof"
    if let some (u, g) := acc then
      acc := some (z ``top #[u, a], z ``nullTop #[ls.c, u, a, g, h])
    else acc := some (a, h)
  if let some (_, h) := acc then return z ``collapse #[ls.c, h]
  return zc ``valZ

private def finish (active : Array Nat) (steps : Array Step) (hit : Nat)
    (cert : Cert) : CoreM (Option Expr) := do
  let ls ← steps.foldlM (proveStep p) (initLines p active)
  let args ← clash p ls hit cert
  if (fact p hit).a.e == ls.c then
    return some (z ``absurdS (args.eraseIdx! 1))
  return some (z ``absurdZ (args.push (← proveZero p ls active)))

/-! ### Saturation and pruning -/

private def singleton (active : Array Nat) (i : Nat) : Bool :=
  active.size == 1 && active[0]! == i

-- Shortcut if the initial certificate uses only exact weak
-- constraints or involves just one active W scale with an S match.

private def shortcut (hit : Nat) (cert : Cert) : CoreM (Option Expr) := do
  let mut a := 0
  for (i, _) in cert do
    if !(fact p i).strict && p.id[i]! != 0 then
      if a != 0 && a != p.id[i]! then return none
      a := p.id[i]!
  if a == 0 then return ← finish p #[] #[] hit cert
  for (i, _) in cert do
    if (fact p i).strict && p.id[i]! == a then
      return ← finish p #[a] #[] i cert
  return none

private def seed (guards : Array Bool) : Array Nat := Id.run do
  let mut active := #[]
  for h : i in [:p.facts.size] do
    let (g, f) := p.facts[i]
    let a := p.id[i]!
    if !f.strict && a != 0 && guards[g]! && !active.contains a then active := active.push a
  return active

private def enter (guards : Array Bool) (active : Array Nat) : Bounds := Id.run do
  let mut b := Array.replicate p.polys.size Bound.off
  for h : i in [:p.facts.size] do
    let (g, f) := p.facts[i]
    if guards[g]! then
      if f.strict then b := b.set! i .strict
      else if p.id[i]! == 0 || active.contains p.id[i]! then b := b.set! i .weak
  return b

-- Turn off triggers at scale a.

private def cool (a : Nat) (b : Bounds) : Bounds := Id.run do
  let mut c := b
  for h : i in [:p.id.size] do
    if p.id[i] == a && b[i]! == .strict then c := c.set! i .weak
  return c

private def witness (cert : Cert) (b : Bounds) : CoreM Nat := do
  let some (i, _) := cert.find? fun (i, _) => b[i]! == .strict
    | throwError "missing strict witness"
  return i

private partial def stage (guards : Array Bool) (active : Array Nat) :
    Search (Option Expr) := do
  checkSystem "kshore"
  let entry := enter p guards active
  let some cert ← query entry | return none
  let hit ← witness cert entry
  if let some pf ← shortcut p hit cert then return some pf

  -- Saturate scales of tight strict constraints.
  let mut b := cool p 0 entry
  let mut steps := #[]
  let mut triggered := #[]
  while b.contains .strict do
    let some tight ← query b | break
    let i ← witness tight b
    let a := p.id[i]!
    if singleton active a then return ← finish p active steps i tight
    triggered := triggered.push a
    steps := steps.push (.trigger a i tight)
    let j := row p a
    b := cool p a ((b.set! j .weak).set! (j+1) .weak)

  -- Shrink.
  let relaxed := b.map fun k => if k == .strict then .weak else k
  let mut next := #[]
  for a in active do
    if !triggered.contains a then
      let j := row p a
      let some q ← query (relaxed.set! j .strict) | continue
      let some r ← query (relaxed.set! (j+1) .strict) | continue
      steps := steps.push (.tight a q r)
    next := next.push a
  if next.size == active.size then finish p active steps hit cert
  else stage guards next

def solve (guards : Array Bool) : Search (Option Expr) :=
  stage p guards (seed p guards)

end Arch

/-! ## Splitting and tactic frontend -/

private def bindBranch (pf : Expr) (b : Branch) : Option Expr :=
  let body := pf.abstract #[b.fvar]
  if body.hasLooseBVars then some (.lam `h b.prop body .default) else none

private def deeper {α : Type} (k : LP.Search α) : LP.Search α :=
  fun t => withIncRecDepth (k t)

/-- Try arithmetic, then branch. Hard splits (from splitting the
goal) first, even before running arithmetic. If a proof doesn't use
the branch assumption, return it right away. -/
private partial def split (p : Arch.Problem) (splits : Array (Nat × Split))
    (guards : Array Bool) : LP.Search Expr := deeper do
  checkSystem "kshore"
  let next := splits.find? fun (g, s) =>
    guards[g]! && !guards[s.lhs.guard]! && !guards[s.rhs.guard]!
  if !next.any (·.2.hard) then
    if let some pf ← Arch.solve p guards then return pf
  let some (_, s) := next | throwError "did not find contradiction"
  let l ← split p splits (guards.set! s.lhs.guard true)
  let some f := bindBranch l s.lhs | return l
  let r ← split p splits (guards.set! s.rhs.guard true)
  let some g := bindBranch r s.rhs | return r
  return raw ``splitOr #[s.lhs.prop, s.rhs.prop, s.pf, f, g]

private def dedup (xs : Array (Nat × Fact)) : Array (Nat × Fact) := Id.run do
  let mut seen : Std.HashSet (Nat × Bool × Expr × Expr) := ∅
  let mut out := #[]
  for (g, f) in xs do
    let k := (g, f.strict, f.a.e, f.x.e)
    if !seen.contains k then
      seen := seen.insert k
      out := out.push (g, f)
  return out

private def search (s : State) : CoreM Expr := do
  let init := dedup s.facts
  let final ← if s.axes.isEmpty then pure init else dedup <$> align s.axes init
  let p ← Arch.problem final
  let splits := s.splits.mergeSort fun (_, a) (_, b) =>
    if a.hard == b.hard then a.order <= b.order else a.hard
  let guards := (Array.replicate (1 + 2 * splits.size) false).set! 0 true
  (split p splits guards).run' (← LP.start p.polys)

private def prove (goal : Expr) (axes : Array Expr) (hs : Array (List Expr)) : M Expr := do
  unless ← isProp goal do throwError "expected a proposition"
  axes.forM unitHint
  let against := !(← whnf goal).consumeMData.isConstOf ``False
  let h := Expr.fvar (← mkFreshFVarId)
  if against then discard <| feed true 0 goal true h
  hs.forM hint
  emit 0 ⟨oneP, oneP, true, zc ``unitS⟩
  let pf ← search (← get)
  if !against then return pf
  let f := Expr.lam `h (sign true goal) (pf.abstract #[h]) .default
  return raw ``doubleNot #[goal, f]

end

meta section

open Lean Meta Elab Tactic

private def factors (x : Term) : List Term := Id.run do
  let mut t := x
  let mut out := []
  repeat
    let `($l * $r) := t | break
    t := l
    out := r :: out
  return t :: out

/-- K (and ℝ) ordered arithmetic with infinitesimal laps.

`kshore [h, g, ...]` takes **only** the given hints. No-argument
`kshore` to use none. Needs [Zoom]. Think `karith` plus handling
`Lap` even when several different scales are involved.

* Goals and hints can be inequalities or equalities (in K or ℝ),
  `Lap`, `LapEq`, `AtLeast`, or built from these with `∧`, `∨`,
  `¬`. Also a goal `False`. Also `≥`, `>`, `≠`, membership in
  a two-sided interval.
* Parses fields: literals (including decimals; scientific exponent
  limited), arithmetic, Nat powers (literal through 32; higher
  for constants). Also min/max/abs, and `K.real`.
  Other expressions are atoms, matched with instance transparency.
  May need to unfold. Uses nonnegativity of squares `_^2`. Treats
  inverses of nonconstants as atoms after polynomial normalization of
  their argument.
* Real inequalities transport into K; a **strict** real inequality
  means strictly positive difference even at scale 1. In general this
  doesn't do full ordered subfield reasoning (e.g., to exploit that a
  real is finite, may need to pass a bound).
* Uses linear programming on monomials like `karith`; no general
  nonlinear reasoning. Splits to handle disjunctions, signs for
  absolute values, etc.; best for small goals, few well-chosen hints,
  few splits. Can be expensive with large expressions, high powers or
  large coefficients. Limits on coefficient size.

Product hints with top-level `*` syntax:

* `h * e` for `h` an equality or `LapEq`: `e` a term from the field,
  use `h` and `h` multiplied by `e` (scales multiply too). Parenthesize
  `e` if it has a top-level `*`.
* `h * g * ...` otherwise: hints are inequalities (also laps or
  negated) or packets of inequalities (e.g. a conjunction or interval
  bound). Use these and all products, multiplying one inequality from
  each packet, left-to-right; includes prefixes. Product of inequalities
  means product of *differences*: positive orientation, e.g.
  `a ≤ b` times `c ≤ d` gives `0 ≤ (b-a)*(d-c)`. Strictness if both
  factors strict. For instance if `h` gives `x ∈ Set.Icc 1 2` and
  `g` gives `y ∈ Set.Icc (-3) 5`, the hint `h * g` might be good for
  bounding `x*y`. Limit: 32 product terms per multiplication.
* Scale conventions for products (differences `x,y` at scales `a,b`):
  * exact inequalities in K (strict or not) have scale 0;
  * `x` weak and `y` known nonnegative (strict, or scale 0):
    use scale `a*y`; similarly swapping roles;
  * both weak with nonzero scales: either `a*y` or `b*x`
    works, not knowing which; add a split (this case only supported
    at final multiplication, single product term);
  * both strict with nonzero scales: `a*b`. Both strict but second
    scale zero: `a*y`; similarly swapping.

Optional `kshore (units := [h, ...]) [g, ...]` for scale changes,
where the units list is processed **in order**, before the goal and
ordinary hints:

* `h` can prove `0 < d` for an atomic K term `d`, declaring a unit.
* Laurent monomials with negative powers of units are allowed;
  the inverse of a monomial in declared units is recognized.
* While parsing new expressions, an atom `u` can be replaced at
  first sight by a polynomial for `v` via an earlier unit list
  entry `h : u = v` (in K). Only works forward: watch order!
* The heuristic tries to scale constraints compatibly by unit
  monomials to make a linear contradiction visible. Best for
  **dimensionally consistent** problems, i.e., the same unit shift
  to align two occurrences of some quantity no matter by which path
  through the constraints. A constraint like `1 ≤ d` compares
  different dimensions if d itself is declared a unit.
  Keep the unit list short.

Examples in K (variables in `K`):

```lean
example (h : Lap a x y) (g : |a| ≤ b) : Lap b x y := by
  kshore [h, g]

example (h : Lap a x y) (g : Lap b y z) :
    Lap a x z ∨ Lap b x z := by
  kshore [h, g]

example (h : x ∈ Set.Icc 1 2) (g : y ∈ Set.Icc (-3) 5) :
    -6 ≤ x*y := by
  kshore [h * g]

example (h : 0 < d) (g : Lap d x y) : Lap 1 (x/d) (y/d) := by
  kshore (units := [h]) [g]

example (h : 0 < d) (g : |x/d-y/d| ≤ 1) : |x-y| ≤ d := by
  kshore (units := [h]) [g]

example (h : 0 < d) (g : e = d^2) : x^2 / e = (x/d)^2 := by
  kshore (units := [h,g])

example (h : 0 < d) (g : e = d^2) (p : Lap 1 (x/e - |z/d|) (y/e)) :
    Lap e (x-d*|z|) y := by
  kshore (units := [h,g]) [p]
```
-/
scoped syntax "kshore" (" (" &"units" " := " "[" term,* "]" ")")? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| kshore $[(units := [$axes,*])]? $[[$hs,*]]?) => do
  let g ← getMainGoal
  closeMainGoalUsing `kshore fun goal _ => do
    let units ← (axes.map (·.getElems) |>.getD #[]).mapM (fun t => elabTerm t none)
    let ts := (hs.map (·.getElems)).getD #[]
    let hints ← ts.mapM fun t => (factors t).mapM fun x => elabTerm x none
    let units ← units.mapM instantiateMVars
    let hints ← hints.mapM (·.mapM instantiateMVars)
    let goal ← instantiateMVars goal
    liftMetaM <| withNewMCtxDepth <| withImplicit do
      let _c : Ctx := ⟨← synthInstance (mkConst ``Zoom)⟩
      let pf ← try (prove goal units hints).run' {}
        catch e => throwTacticEx `kshore g e.toMessageData
      unless (← getPostponed).isEmpty do throwError "postponed constraint"
      instantiateMVars pf

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
