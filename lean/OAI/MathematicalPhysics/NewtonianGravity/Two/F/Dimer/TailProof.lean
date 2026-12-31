module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Goals

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Solver

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
open Ul Scene
open scoped Gauge Pair

namespace Tail
variable [World]

-- Context shared throughout the computation
class Data where
  S : Scene
  valid : S.Valid

open Data
variable [Data]

local notation "δ" => S.s
local notation "ε" => S.s 0.05
local notation "ρ" => S.t.ρ
local notation:50 x " ≼' " y:50 => Gauge.LE S.g x y
local notation:50 x " ≺' " y:50 => Gauge.LT S.g x y
local notation:50 x " ≍' " y:50 => Gauge.Eqv S.g x y
local notation:80 x:81 "²" => x ^ (2 : ℕ)

theorem tuned : S.t.Valid S.c.toCal S.H S.h := valid.tuned
theorem tiny : δ 1 ≺' 1 := valid.small.tiny

/-- Known leading terms of two scalar unknowns. -/
def Near (x : Ul Pair) (a b : Ul ℝ) : Prop :=
  x.fst - a ≼' ε * a ∧ x.snd - b ≼' ε * b

/-! ## Three links

D (playing the role of D-star in the text) has exponent dD ≈ -1.921.
We will apply this with D = `star z` = (ρ/2) × height.

* Start with bounded raw state, center plus conjugate-to-binding
  momentum = −ρD/2. Cross a strong edge; the coefficient 2/ρ makes
  −D appear in the binding.
* Across the weak edge, the next center is asymptotic to D and then
  the binding is asymptotic to D².
* Across one more strong edge we reach (−D²,D⁴) to leading order.
-/

abbrev dD : ℚ := Exp.χ - peak
def starUnit := ρ / (2 * δ peak)
def star (z : Ul State) := starUnit * S.topRatio z
def Large (D : Ul ℝ) := D ≍' δ dD

theorem unit_large : Large starUnit := by
  grade tiny [tuned.ρ] unfolding [starUnit]

theorem star_large {z} (hz : S.Summit z) : Large (star z) := by
  grade tiny [unit_large, hz.ratio] unfolding [star]

def First (D : Ul ℝ) (r : Ul Raw) :=
  r.fst.fst ≼' 1 ∧ r.fst.snd ≼' 1 ∧ r.snd.fst ≼' 1 ∧
  r.snd.snd = -(ρ * D / 2) - r.fst.fst

def Second (D : Ul ℝ) (r : Ul Raw) :=
  r.fst.fst ≼' 1 ∧ r.fst.snd - -D ≼' ε * D ∧ r.snd.fst ≼' D ∧ r.snd.snd ≼' 1

def Third (D : Ul ℝ) (r : Ul Raw) :=
  Near r.fst D (D²) ∧ r.snd.fst ≼' D² ∧ r.snd.snd - -D² ≼' ε * D²

theorem initial {z} (hz : S.Summit z) :
    First (star z) (S.enc true z) := by
  have hm : z.snd.fst = S.topRatio z / (-8 * δ peak) := by
    grade tiny [] unfolding [topRatio]
  pgrade tiny [hz.Z, hz.P, hz.Q, hm, hz.ratio, tuned.ρ, S.sign_size true]
    unfolding [First, enc, star, starUnit]

variable {D : Ul ℝ}

/-- Solver in large-box regime. -/
theorem large_solver (a : Ul ℝ) {q : Bool} {r : Ul Raw}
    (h : 1 ≼' a ∧ a ≼' δ (-3.9) ∧
      r.fst.fst ≼' a ∧ r.fst.snd ≼' a² ∧
      predY q r ≼' a ∧ S.predF q r (predY q r) ≼' a²) :
    ∃ w, S.Follow a (a²) q r w := by
  obtain ⟨h1, h2, x, f, y, e⟩ := h
  have : ρ ≼' 1 := by grade tiny [tuned.ρ]
  exact valid.solver ⟨this.trans h1, h2, .inr ⟨h1, rfl⟩⟩ ⟨x, f, y, e⟩

theorem strong_coeff :
    Tuned.wall true = 0 ∧ S.t.D S.H S.h true = 2 / ρ ∧ S.t.S S.h true = 2 / ρ :=
  ⟨rfl, rfl, rfl⟩

theorem weak_coeff :
    Tuned.wall false = 1 ∧ S.t.D S.H S.h false ≼' 1 ∧ S.t.S S.h false ≼' 1 := by
  simp only [Tuned.wall, Tuned.D, Tuned.S, Bool.cond_false, true_and]
  grade tiny [tuned.ρ] unfolding [Scene.H, Scene.h]

-- First large solve: center-width exponent dD/2 (square root
-- of the target binding size). The y' error in Follow can thereby
-- tolerate the later factor 2/ρ.
theorem strong1 (hd : Large D) {r} (hr : First D r) :
    ∃ w, S.Bond true r w ∧ Second D w := by
  obtain ⟨w, hw⟩ := large_solver (q := true) (r := r) (δ (dD/2)) (by
    grade tiny [strong_coeff, tuned.ρ, hd, hr] unfolding [predY, predF])
  refine ⟨w, hw.bond, ?_⟩
  grade tiny [strong_coeff, tuned.ρ, hd, hr, hw.y', hw.f, hw.u, hw.v']
    unfolding [predY, predF, predU, predV]

theorem weak (hd : Large D) {r} (hr : Second D r) :
    ∃ w, S.Bond false r w ∧ Third D w := by
  obtain ⟨w, hw⟩ := large_solver (q := false) (r := r) D (by
    grade tiny [weak_coeff, hd, hr] unfolding [predY, predF])
  refine ⟨w, hw.bond, ?_⟩
  grade tiny [weak_coeff, hd, hr, hw.y, hw.f, hw.u, hw.v]
    unfolding [predY, predF, predU, predV]

theorem strong2 (hd : Large D) {r} (hr : Third D r) :
    ∃ w, S.Bond true r w ∧ Near w.fst (-D²) ((D²)²) := by
  obtain ⟨w, hw⟩ := large_solver (q := true) (r := r) (D²) (by
    grade tiny [strong_coeff, tuned.ρ, hd, hr] unfolding [predY, predF])
  refine ⟨w, hw.bond, ?_⟩
  grade tiny [strong_coeff, tuned.ρ, hd, hr, hw.y, hw.f] unfolding [predY, predF]

/-! ## Taylor estimates on dimensionless patches

First order is sufficient on the tightest patches. On wider patches keep
also center-center quadratics.
-/

open Patch

section

def Centered (f : Ul Patch → Ul ℝ) := Good S.g ⊤ f 0 1 ∧ f 0 = 0

theorem basis :
    un es ≼' 1 ∧ un el ≼' 1 ∧ un eu ≼' 1 ∧ un Patch.em ≼' 1 := by
  pgrade [] unfolding [es, el, eu, Patch.em]

variable {f : Ul Patch → Ul ℝ} {w : Ul ℝ}

def LinearData (f : Ul Patch → Ul ℝ) (w : Ul ℝ) (x : Ul Patch) : Prop :=
  ud f 0 es ≼' w ∧ ud f 0 el ≼' w ∧ ud f 0 eu ≼' w ∧ ud f 0 Patch.em ≼' w ∧
  ud f 0 x = x.fst.fst * ud f 0 es + x.fst.snd * ud f 0 el +
    x.snd.fst * ud f 0 eu + x.snd.snd * ud f 0 Patch.em

theorem linear_data (hf : Good S.g ⊤ f 0 w) (x) : LinearData f w x := by
  have b {v} (hv : un v ≼' 1) : ud f 0 v ≼' w :=
    (un_le.mp (hf.ud (m := ⊤) le_top v).val).trans (by tide [hv])
  refine ⟨b basis.1, b basis.2.1, b basis.2.2.1, b basis.2.2.2, ?_⟩
  have he : x = x.fst.fst • es + x.fst.snd • el + x.snd.fst • eu + x.snd.snd • Patch.em := by
    pgrade [] unfolding [es, el, eu, Patch.em]
  conv_lhs => rw [he]
  simp only [ud_add_input, ud_smul_input, smul_eq_mul]

-- As in the text, call the center exponents of the two final short sites d and Θ.
-- Here: d ≈ 10.282, Θ ≈ 6.439.
abbrev d : ℚ := Exp.n/2 + Exp.p + 2*dD
abbrev θ : ℚ := d + 2*dD

def Tight (x : Ul Patch) := un x ≼' δ d
def Wide (x : Ul Patch) :=
  x.fst.fst ≼' δ 5 ∧ x.fst.snd ≼' δ 10 ∧
  x.snd.fst ≼' δ 5 ∧ x.snd.snd ≼' δ 10

theorem Tight.tiny {x} (hx : Tight x) : un x ≺' 1 := by grade Tail.tiny [hx]

theorem Wide.small {x} (hx : Wide x) : un x ≼' δ 5 := by pgrade tiny [hx]

theorem Wide.tiny {x} (hx : Wide x) : un x ≺' 1 := by grade Tail.tiny [hx.small]

theorem lin (hf : Centered f) {x} (hx : Tight x) :
    LinearData f 1 x ∧ f x - ud f 0 x ≼' δ (2*d) := by
  have h := hf.1.taylor_one le_top hx.tiny
  rw [zero_add, hf.2, zero_add, un_le] at h
  exact ⟨linear_data hf.1 _, h.trans (by grade tiny [hx])⟩

theorem dir (hf : Centered f) {x : Ul Patch} (hx : un x ≼' w) :
    Good S.g ⊤ (fun y => ud f y x) 0 w :=
  (hf.1.ud le_top x).mono (by tide [hx])

/-- Center-center Taylor. Expand each bilinear slot using `linear_data`
(applied to a directional derivative). All terms with a binding slot
pay at least [10+5], like the Taylor remainder [3×5]. -/
theorem quad (hf : Centered f) {x} (hx : Wide x) :
    LinearData f 1 x ∧
    ud2 f 0 es es ≼' 1 ∧ ud2 f 0 es eu ≼' 1 ∧ ud2 f 0 eu eu ≼' 1 ∧
    f x - (ud f 0 x +
      (x.fst.fst² / 2) * ud2 f 0 es es +
      x.fst.fst * x.snd.fst * ud2 f 0 es eu +
      (x.snd.fst² / 2) * ud2 f 0 eu eu) ≼' δ 15 := by
  refine ⟨linear_data hf.1 _, ?_⟩
  have hc : UCont 2 f 0 := hf.1.ucont.of_le le_top
  have he := utaylor_two hc 1 x
  rw [one_smul, one_smul, hf.2, smul_eq_mul] at he
  have h := hf.1.taylor 2 le_top hx.tiny
  rw [zero_add, un_le, he, show 2 + 1 = 3 from rfl] at h
  have hsym (a b : Ul Patch) :
      ud (fun y => ud f y a) 0 b = ud (fun y => ud f y b) 0 a :=
    ud2_symm hc a b
  grade tiny [h, hx, hx.small,
    linear_data (dir hf hx.small) x,
    linear_data (dir hf basis.1) x,
    linear_data (dir hf basis.2.2.1) x,
    hsym x es, hsym x eu, hsym eu es] unfolding [ud2]

end

/-! ## Wind slope in dimensionless units -/

local notation "J" => S.t.J
local notation "act" => S.t.act
local notation "cal" => S.c.toCal
local notation "wind" => S.t.wind cal

def slope (b : Ul ℝ) :=
  J / act * ud (S.c.profile (J*b)) 0 1 / b

def SlopeOK (a : Bias) (r : ℚ) : Prop :=
  slope a.b ≍' δ r ∧
  ∀ {z}, z ≺' a.b → wind a z - slope a.b * z ≼' slope a.b * z² / a.b

theorem wind_est {a : Bias} (ha : 0 < a.b) (ht : J*a.b ≺' 1) :
    slope a.b ≍' J / act * (sqrt (J*a.b) ^ 3)⁻¹ / a.b ∧
    ∀ {z}, z ≺' a.b → wind a z - slope a.b * z ≼' slope a.b * z² / a.b := by
  have hp := valid.focus.toValid.profile (mul_pos tuned.J_pos ha) ht
  constructor
  · unfold slope
    tide [hp.d]
  intro z hz
  have h := hp.good.taylor_one le_top (v := z/a.b) (by tide [hz])
  let f := S.c.profile (J*a.b)
  have he : ud f 0 (z/a.b) = z/a.b * ud f 0 1 := by
    simpa only [smul_eq_mul, mul_one] using ud_smul_input f 0 1 (z/a.b)
  rw [zero_add, he, sub_add_eq_sub_sub, un_le, Cal.profile, Cal.profile, add_zero, mul_one,
    mul_assoc, mul_add, mul_one, mul_div_cancel₀ _ ha.ne'] at h
  unfold Half.wind slope
  have hs : J / act * ud f 0 1 / a.b * z = J / act * (z/a.b * ud f 0 1) := by ring
  rw [hs, ← mul_sub]
  tide [h, hp.d] unfolding [f]

theorem slopeS : SlopeOK S.t.short (2 - Exp.p) := by
  have h := wind_est (a := S.t.short) tuned.short_pos valid.spool_short.tiny
  exact ⟨by tide [h.1, tuned.short_pos, tuned.J_pos, tuned.J, tuned.short, tuned.act], h.2⟩

theorem slopeL : SlopeOK S.t.long (-Exp.n) := by
  have h := wind_est (a := S.t.long) tuned.long_pos valid.spool_long.tiny
  refine ⟨?_, h.2⟩
  tide [h.1, tuned.long_pos, tuned.J_pos, tuned.J, tuned.long, tuned.act]
    unfolding [Exp.n, Exp.p]

/-! ## The table for restoring the half-links

For each sign, short coordinates (s,l), long (u,m), give their
leading values as functions of D, their exponents and their boxes.

We keep two orders of mixed derivatives apart (k,k' etc); the Hessian
symmetry which identifies them in the text isn't needed here.
A, B are analogous to 1/T and 1/t.
-/

local notation "Gs" => S.t.Gs cal
local notation "Gl" => S.t.Gl cal
local notation "Gu" => S.t.Gu cal
local notation "Gm" => S.t.Gm cal
local notation "g₀" => ud Gs 0 eu
local notation "k" => ud Gs 0 Patch.em
local notation "k'" => ud Gm 0 es
local notation "v" => ud Gl 0 eu
local notation "v'" => ud Gu 0 el
local notation "i" => ud2 Gs 0 es eu
local notation "i'" => ud2 Gu 0 es es
local notation "A" => slope S.t.short.b
local notation "B" => slope S.t.long.b

theorem coeffs :
    g₀ ≍' δ (Exp.n/2) ∧ k ≍' 1 ∧ k' ≍' 1 ∧
    v ≍' δ 1 ∧ v' ≍' δ 1 ∧ i ≍' 1 ∧ i' ≍' 1 ∧
    A ≍' δ (2 - Exp.p) ∧ B ≍' δ (-Exp.n) :=
  ⟨tuned.su, tuned.sm, tuned.ms, tuned.lu, tuned.ul,
    tuned.ssu, tuned.uss, slopeS.1, slopeL.1⟩

section
variable (D : Ul ℝ)

def sMinus := -S.t.X * D²
def lMinus := S.t.Y * (D²)²
def uMinus := -A * lMinus D / v
def mMinus := -g₀ * uMinus D / k
def sPlus := B * mMinus D / k'
def lPlus := -i' * (sPlus D)² / (2 * v')
def uPlus := -A * lPlus D / v
def mPlus := -i * sPlus D * uPlus D / k

end

abbrev dU := Exp.n/2 + θ
abbrev dM := Exp.n + θ
abbrev dU' := 2*θ - Exp.p
abbrev dM' := 3*θ - Exp.p

theorem row1 (hd : Large D) :
    sMinus D ≍' δ d ∧ lMinus D ≍' δ (2*d-1) := by
  grade tiny [tuned.X, tuned.Y, hd] unfolding [sMinus, lMinus]

theorem row2 (hd : Large D) :
    uMinus D ≍' δ dU ∧ mMinus D ≍' δ dM := by
  grade tiny [row1 hd, coeffs] unfolding [uMinus, mMinus]

theorem row3 (hd : Large D) :
    sPlus D ≍' δ θ ∧ lPlus D ≍' δ (2*θ-1) := by
  grade tiny [row2 hd, coeffs] unfolding [sPlus, lPlus]

theorem row4 (hd : Large D) :
    uPlus D ≍' δ dU' ∧ mPlus D ≍' δ dM' := by
  grade tiny [row3 hd, coeffs] unfolding [uPlus, mPlus]

def Short (e : ℚ) (x : Ul Bed) :=
  x.fst ≼' δ e ∧ x.snd ≼' δ (2*e-1)
def LongMinus (y : Ul Bed) :=
  y.fst ≼' δ dU ∧ y.snd ≼' δ dM
def LongPlus (y : Ul Bed) :=
  y.fst ≼' δ dU' ∧ y.snd ≼' δ dM'
def Previous (p : Ul Bed) :=
  p.fst ≼' δ (Exp.n/2 + d) ∧ p.snd ≼' δ (Exp.n + d)

-- The reversed patch, long to short.
def reverse (x y : Ul Bed) : Ul Patch := pair (flect x) (flect y)

variable {p x y : Ul Bed}

-- Four patch sizes, in order of traversal.
theorem tight1 (hx : Short d x) (hp : Previous p) : Tight (reverse x p) := by
  pgrade tiny [hx, hp] unfolding [Tight, reverse, flect]

theorem tight2 (hx : Short d x) (hy : LongMinus y) : Tight (pair x y) := by
  pgrade tiny [hx, hy] unfolding [Tight]

theorem wide1 (hx : Short θ x) (hy : LongMinus y) : Wide (reverse x y) := by
  pgrade tiny [hx, hy] unfolding [Wide, reverse, flect]

theorem wide2 (hx : Short θ x) (hy : LongPlus y) : Wide (pair x y) := by
  pgrade tiny [hx, hy] unfolding [Wide]

/-! ## First row -/

theorem decoded (hd : Large D) {r w : Ul Raw} (hr : Third D r)
    (hw : Near w.fst (-D²) ((D²)²)) :
    let e := S.ends true r w
    Short d e.fst ∧ Near e.snd (sMinus D) (lMinus D) := by
  intro e
  pgrade tiny [hd, hr, hw, tuned.X, tuned.Y, tuned.A, tuned.f,
    S.sign_size true, S.sign_size (!true)]
    unfolding [Short, Near, e, ends, Tuned.ends, Tuned.decode, sMinus, lMinus]

/-- Bounds on the long site just before row 1, from long elimination.
In particular, the center's linear responses to both short centers
cost [n/2]. -/
theorem previous {e : Ul Patch}
    (h1 : Short d e.fst) (h2 : Short d e.snd) :
    Previous (S.t.elim e) := by
  have he : Tight e := by pgrade tiny [h1, h2] unfolding [Tight]
  have h0 := tuned.elim_zero
  rw [Tuned.elim, upair_eq, fst_pair, snd_pair, ufst_zero, usnd_zero] at h0
  have hv := lin (f := S.t.v) ⟨tuned.v, h0.1⟩ he
  have hm := tuned.m.lip le_top (y := e) (by rw [sub_zero]; exact he.tiny)
  rw [h0.2, sub_zero, sub_zero, un_le] at hm
  rw [Previous, Tuned.elim, fst_pair, snd_pair]
  grade tiny [h1, h2, he, hv, hm, tuned.vs, tuned.vu]

def three := S.join (S.join S.link S.short S.link) S.short S.link

theorem run_three {z} (hz : S.Summit z) :
    ∃ x p, Near x (sMinus (star z)) (lMinus (star z)) ∧ Previous p ∧
      three.Runs ((S.launch true).f (pair z 0)) (uback (S.sTip (reverse x p))) := by
  have hd := star_large hz
  obtain ⟨_, b1, h2⟩ := strong1 hd (initial hz)
  obtain ⟨r, b2, h3⟩ := weak hd h2
  obtain ⟨w, b3, h4⟩ := strong2 hd h3
  obtain ⟨h1, hx⟩ := decoded hd h3 h4
  refine ⟨_, _, hx, previous h1 (by grade tiny [hx, row1 hd]), ?_⟩
  rw [S.launch_eq]
  have h := (b1.link valid).toRuns.join (b2.small.gust valid false) (b2.link valid).toRuns
  have h' := h.join (b3.small.gust valid true) (b3.link valid).toRuns
  rw [b3.pre_eq valid] at h'
  exact h'

/-! ## Equations and balances

Short equations: given a long site p and the following short site x,
determine the next long site. Long equations similarly at a long site.
Order: binding equation (sum with wind), then center equation (difference).
See the four equations in “The last winding”.

We estimate each pair of equations on its box, keeping the two leading
terms; relative to the scales of those terms the errors cost ε. These
estimates do not assume any lower bounds on the coords of the sites.
-/

def shortEq (p x y : Ul Bed) :=
  pair (Gl (reverse x p) + Gl (pair x y) + wind S.t.short x.snd)
    (Gs (pair x y) - Gs (reverse x p))

def longEq (x y x' : Ul Bed) :=
  pair (Gm (pair x y) + Gm (reverse x' y) + wind S.t.long y.snd)
    (Gu (reverse x' y) - Gu (pair x y))

theorem center_s : Centered Gs := ⟨tuned.Gs, by simp [Half.Gs]⟩
theorem center_l : Centered Gl := ⟨tuned.Gl, by simp [Half.Gl]⟩
theorem center_u : Centered Gu := ⟨tuned.Gu, by simp [Half.Gu]⟩
theorem center_m : Centered Gm := ⟨tuned.Gm, by simp [Half.Gm]⟩

-- First short site. Pure short center linear term is small (ss bound);
-- the short center squared is smaller than even the center equation scale.
theorem minus_balance (hp : Previous p) (hx : Short d x) (hy : LongMinus y) :
    (shortEq p x y).fst - (A * x.snd + v * y.fst) ≼' ε * δ (1+dU) ∧
    (shortEq p x y).snd - (g₀ * y.fst + k * y.snd) ≼' ε * δ dM := by
  have h1 := tight1 hx hp
  have h2 := tight2 hx hy
  have hw := slopeS.2 (z := x.snd) (by grade tiny [hx, tuned.short])
  pgrade tiny [hp, hx, hy, hw, tuned.short,
    lin center_l h1, lin center_l h2, lin center_s h1, lin center_s h2,
    coeffs, tuned.ss]
    unfolding [shortEq, LinearData, reverse, flect]

variable {x' : Ul Bed}

-- Long site. n/2 > θ so the quadratic jet becomes visible, above the
-- contribution from the linear coefficient us.
theorem long_balance (hx : Short d x) (hy : LongMinus y) (hx' : Short θ x') :
    (longEq x y x').fst - (B * y.snd - k' * x'.fst) ≼' ε * δ θ ∧
    (longEq x y x').snd - (v' * x'.snd + i' * x'.fst² / 2) ≼' ε * δ (2*θ) := by
  have h1 := tight2 hx hy
  have h2 := wide1 hx' hy
  have hw := slopeL.2 (z := y.snd) (by grade tiny [hy, tuned.long])
  pgrade tiny [hx, hy, hx', hw, tuned.long,
    lin center_m h1, lin center_u h1, quad center_m h2, quad center_u h2,
    coeffs, tuned.us]
    unfolding [longEq, LinearData, reverse, flect]

-- Last short site. Here the suu bound [1] is important to discard the
-- square of the new long center (its margin 1+θ−p is still positive).
theorem plus_balance (hp : LongMinus p) (hx : Short θ x) (hy : LongPlus y) :
    (shortEq p x y).fst - (A * x.snd + v * y.fst) ≼' ε * δ (1+dU') ∧
    (shortEq p x y).snd - (i * x.fst * y.fst + k * y.snd) ≼' ε * δ dM' := by
  have h1 := wide1 hx hp
  have h2 := wide2 hx hy
  have hw := slopeS.2 (z := x.snd) (by grade tiny [hx, tuned.short])
  pgrade tiny [hp, hx, hy, hw, tuned.short,
    quad center_l h1, quad center_l h2, quad center_s h1, quad center_s h2,
    coeffs, tuned.ss, tuned.suu]
    unfolding [shortEq, LinearData, reverse, flect, ud2]

theorem short_cont (h : un (pair x y) ≺' 1) : UCont 1 (shortEq p x) y := by
  unfold shortEq
  ujet [tuned.Gl, tuned.Gs]
  all_goals rwa [sub_zero]

theorem long_cont (h : un (reverse x' y) ≺' 1) : UCont 1 (longEq x y) x' := by
  have h' : UCont 1 (fun z => reverse z y) x' := by
    unfold reverse flect
    ujet
  unfold longEq
  ujet [h', tuned.Gm, tuned.Gu]
  all_goals rwa [sub_zero]

/-! ## Solves

The table directly diagonalizes each system: given desired center X
and binding Y, try center X(1+u) and binding Y((1+u)^n + w). The
leading terms become multiples of u, w.
-/

def trial (X Y : Ul ℝ) (n : ℕ) (z : Ul Pair) :=
  pair (X * (1 + z.fst)) (Y * ((1 + z.fst)^n + z.snd))

theorem solve {X Y : Ul ℝ} {f : Ul Bed → Ul Pair}
    (n : ℕ) (hn : n = 1 ∨ n = 2) (a b : Ul ℝ) (hne : a ≠ 0 ∧ b ≠ 0)
    (hf : ∀ z, un z ≼' 1 →
      let t := trial X Y n z
      UCont 1 f t ∧
      (f t).fst - a * z.fst ≼' ε * a ∧
      (f t).snd - b * z.snd ≼' ε * b) :
    ∃ t, Near t X Y ∧ f t = 0 := by
  have he : ε ≺' 1 := by grade tiny []
  obtain ⟨z, hz, h0⟩ :=
    Miranda.find (g := S.g) (a := a) (b := b) (f := fun z => f (trial X Y n z)) (by
      intro z hz
      obtain ⟨hc, h1, h2⟩ := hf z hz
      have ht : UCont 1 (trial X Y n) z := by unfold trial; ujet
      exact ⟨ht.post hc,
        h1.trans_lt (by tide [he, hne.1]), h2.trans_lt (by tide [he, hne.2])⟩)
  obtain ⟨_, h1, h2⟩ := hf z hz
  rw [h0, ufst_zero] at h1
  rw [h0, usnd_zero] at h2
  have h : z.fst ≼' ε ∧ z.snd ≼' ε := by tide [hne.1, hne.2, h1, h2]
  have h' : (1 + z.fst)^n + z.snd - 1 ≼' ε := by
    rcases hn with rfl | rfl <;> grade tiny [h]
  refine ⟨_, ?_, h0⟩
  rw [Near, trial, fst_pair, snd_pair, mul_add X, mul_one, add_sub_cancel_left,
    ← mul_sub_one Y]
  tide [h.1, h']

theorem solve_minus (hd : Large D) (hp : Previous p) (hx : Near x (sMinus D) (lMinus D)) :
    ∃ y, Near y (uMinus D) (mMinus D) ∧ shortEq p x y = 0 := by
  have hx' : Short d x := by grade tiny [hx, row1 hd]
  refine solve 1 (.inl rfl) (v * uMinus D) (k * mMinus D)
    (by grade tiny [row2 hd, coeffs]) ?_
  intro z hz y
  have hy : LongMinus y := by pgrade tiny [row2 hd, hz] unfolding [LongMinus, y, trial]
  refine ⟨short_cont (tight2 hx' hy).tiny, ?_⟩
  pgrade tiny [minus_balance hp hx' hy, hx, row1 hd, coeffs, hz]
    unfolding [y, trial, uMinus, mMinus]

theorem solve_long (hd : Large D) (hx : Short d x) (hy : Near y (uMinus D) (mMinus D)) :
    ∃ x', Near x' (sPlus D) (lPlus D) ∧ longEq x y x' = 0 := by
  have hy' : LongMinus y := by grade tiny [hy, row2 hd]
  refine solve 2 (.inr rfl) (-k' * sPlus D) (v' * lPlus D)
    (by grade tiny [row3 hd, coeffs]) ?_
  intro z hz t
  have ht : Short θ t := by pgrade tiny [row3 hd, hz] unfolding [Short, t, trial]
  refine ⟨long_cont (wide1 ht hy').tiny, ?_⟩
  pgrade tiny [long_balance hx hy' ht, hy, row2 hd, coeffs, hz]
    unfolding [t, trial, sPlus, lPlus]

theorem solve_plus (hd : Large D) (hp : LongMinus p) (hx : Near x (sPlus D) (lPlus D)) :
    ∃ y, Near y (uPlus D) (mPlus D) ∧ shortEq p x y = 0 := by
  have hx' : Short θ x := by grade tiny [hx, row3 hd]
  refine solve 1 (.inl rfl) (v * uPlus D) (k * mPlus D)
    (by grade tiny [row4 hd, coeffs]) ?_
  intro z hz y
  have hy : LongPlus y := by pgrade tiny [row4 hd, hz] unfolding [LongPlus, y, trial]
  refine ⟨short_cont (wide2 hx' hy).tiny, ?_⟩
  pgrade tiny [plus_balance hp hx' hy, hx, row3 hd, coeffs, hz]
    unfolding [y, trial, uPlus, mPlus]

/-! ## Phase law -/

/-- At the last long wind, the physical phase (after subtracting full
turns) to leading order. -/
def phase (D : Ul ℝ) := act / J * B * mPlus D

theorem phase_size (hd : Large D) : phase D ≍' δ peakPhase := by
  grade tiny [slopeL.1, row4 hd, tuned.act, tuned.J] unfolding [phase]

theorem phase_degree (a b) :
    phase (a*b) = phase a * b ^ (12 : ℕ) := by
  grade tiny [coeffs, tuned.J]
    unfolding [phase, mPlus, uPlus, lPlus, sPlus, mMinus, uMinus, lMinus]

-- The tip is near the calibration output whose center is
-- infinitesimal for the natural gauge.
theorem tip_small {e : Ul Patch} (he : un e ≺' 1) :
    un (S.lTip e).fst ≺⟦⊥⟧ 1 ∧ (S.lTip e).snd.snd ≼' 1 := by
  have h : un (S.lTip e - S.c.dst S.c.point) ≺' 1 := by
    rw [valid.lTip_eq he]
    exact valid.focus.dst.close le_top one_ne_zero
      (Valid.point_plane ((valid.windows he).2.trans valid.r_tiny))
  have h₀ : un (S.c.dst S.c.point).fst ≺⟦⊥⟧ 1 := by
    rw [Focus.point, (valid.focus.planar (by pgrade [])).2]
    pgrade [valid.focus.center] unfolding [dock, Cal.outGrad, Cal.base]
  constructor
  · pgrade [h.mono bot_le, h₀]
  · pgrade [h, valid.focus.dst.val]

theorem lookout {z} (hz : S.Summit z) (h : un (pair x y) ≺' 1)
    (hy : Near y (uPlus (star z)) (mPlus (star z))) :
    S.Lookout (phase starUnit) z (S.lTip (pair x y)) := by
  have hd := star_large hz
  have hm : y.snd ≺' S.t.long.b := by grade tiny [hy, row4 hd, tuned.long]
  have hb : (S.lTip (pair x y)).snd.fst = J * (S.t.long.b + y.snd) := by
    simp only [lTip, dock, Half.base, snd_pair, fst_pair]
  refine ⟨?_, (tip_small h).1, hb.symm ▸ valid.fits_long hm, ?_⟩
  · simp only [lTip, dock, fst_pair, snd_pair]
  rw [← phase_degree, ← star]
  simp only [gust, snd_pair, hb, valid.turn_long]
  grade tiny [(tip_small h).2, valid.spool_long.turn, slopeL.2 hm, slopeL.1,
    tuned.act, tuned.J, tuned.long, hy, row4 hd, phase_size unit_large]
    unfolding [halfTurn, phase]

/-! ## Assembly and passage -/

theorem join_short (he : shortEq p x y = 0) (hx : x.snd ≺' 1) :
    (S.gust S.short).Runs (uback (S.sTip (reverse x p))) (S.sTip (pair x y)) := by
  rw [shortEq, upair_eq, fst_pair, snd_pair, ufst_zero, usnd_zero] at he
  apply valid.join_short
  · rw [reverse, fst_pair, fst_pair, flect_flect]
  · rw [reverse, fst_pair, flect, snd_pair]
    exact hx
  · exact (sub_eq_zero.mp he.2).symm
  · have hb : (reverse x p).fst.snd = x.snd := by rw [reverse, fst_pair, flect, snd_pair]
    rw [hb]
    exact he.1

theorem join_long (he : longEq x y x' = 0) (hy : LongMinus y) :
    (S.gust S.long).Runs (S.lTip (pair x y)) (uback (S.lTip (reverse x' y))) := by
  rw [longEq, upair_eq, fst_pair, snd_pair, ufst_zero, usnd_zero] at he
  apply valid.join_long
  · rw [reverse, snd_pair, snd_pair]
  · pgrade tiny [hy, tuned.long]
  · exact (sub_eq_zero.mp he.2).symm
  · rw [snd_pair]
    exact he.1

theorem result : S.TailResult := by
  have ck := valid.checked_link
  have ch := valid.checked_half
  have cs := valid.spool_short
  have c3 : S.Checked three _ := (ck.join cs ck valid).join cs ck valid
  refine ⟨phase starUnit, _, _, phase_size unit_large,
    ((c3.join cs ch valid).join valid.spool_long ch valid).join cs ch valid, ?_⟩
  intro z hz
  have hd := star_large hz
  obtain ⟨x, p, hx0, hp, run⟩ := run_three hz
  have hx : Short d x := by grade tiny [hx0, row1 hd]
  obtain ⟨y, hy0, he⟩ := solve_minus hd hp hx0
  have hy : LongMinus y := by grade tiny [hy0, row2 hd]
  obtain ⟨x', hx'0, he'⟩ := solve_long hd hx hy0
  have hx' : Short θ x' := by grade tiny [hx'0, row3 hd]
  obtain ⟨y', hy'0, he''⟩ := solve_plus hd hy hx'0
  have hy' : LongPlus y' := by grade tiny [hy'0, row4 hd]
  have run1 := run.join (join_short he (by grade tiny [hx]))
    (valid.outbound (tight2 hx hy).tiny).toRuns
  have run2 := run1.join (join_long he' hy)
    (valid.inbound (wide1 hx' hy).tiny).toRuns
  have ht := (wide2 hx' hy').tiny
  exact ⟨_, run2.join (join_short he'' (by grade tiny [hx'])) (valid.outbound ht).toRuns,
    lookout hz ht hy'0⟩

end Tail

/-- Final escape tail: from the last dimer scale to a large phase variation.
See `Goals` for the precise statement. -/
public theorem tailSpec : TailSpec := by
  intro _ S hr
  let : Tail.Data := ⟨S, hr⟩
  exact Tail.result

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
