module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Rules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.TimeRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan.Compose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Exact
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Ric.TransportRicSeed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportWeightShift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.WaveTransportStrongAPI

/-!
# Riccati order improvement

Here error bookkeeping is done abstractly in the strong symbol calculus,
from suitable seed symbols (`Sound`), in particular a massive gap
and an inverse modulo order −1. Already smooth symbols in phase here.

`initial` gives residual of order 0; `improve` makes it lower order.
`param` is the analogous improvement for inverting the graph separation.
`intertwine` gives error control for using even the first approximate inverse
to extract displacement.

The same covers qualitative finite-depth construction and all-orders
semiclassical construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open scoped Accelerate FastAdditive FastMat

@[expose] public section
noncomputable section

open PDO HF
open scoped Matrix.Norms.Elementwise
open scoped WeylNotation

namespace Ric

def wcirc {ι : Type} [Fintype ι] (x y : TM ι) : TM ι :=
  fun t => x t ⋆ₛ y t

end Ric

namespace WeylNotation

/-- Time-dependent Weyl composition. -/
scoped infixl:70 " ⋆ₜ " => Ric.wcirc

end WeylNotation

namespace Ric
open scoped WeylNotation

/-! ## Budgeted symbol rules -/

/-- Calculus parameters. D = time.scale is also the cost for strong phase derivatives
(i.e., through the indicated depth). `trade`: can afford even 256 powers of D at
cost of half an order. In the qualitative regime D=1.
The only depth regimes here: finite or all. -/
structure Budget where
  plan : Plan 3
  time : Clock
  cost : time.cost = 0
  one : Ev (1 ≤ time.scale)
  trade : Ev (time.scale ^ 256 ≤ plan.R ^ (1/2 : ℝ))
  allDepth : Bool

namespace Budget

variable (G : Budget)

abbrev D [Cur] : ℝ := G.time.scale

def depth (k : ℕ) : ℕ∞ := if G.allDepth then ⊤ else k

lemma depth_mono : Monotone G.depth := by
  unfold depth; intro i j h; split
  · exact le_rfl
  · exact (show (i:ℕ∞) ≤ j by exact_mod_cast h)

lemma depth_drop {l k : ℕ} (h : l ≤ k) : G.depth (k-l) + l ≤ G.depth k := by
  unfold depth; split
  · exact le_top
  · exact_mod_cast Nat.sub_add_cancel h |>.le

/-- Grade: depth k in time and strong phase derivatives;
order m **in half units**; amplitude D^e. -/
def Ok {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (m : ℤ) (e : ℕ) (a : ℋ (TSy E)) : Prop :=
  G.plan.TStrong G.time G.D (G.depth k) (G.depth k) (m/2) (G.D ^ e) a

namespace Ok

variable {G} {k l : ℕ} {m n : ℤ} {e f : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℋ (TSy E)}

lemma st (h : G.Ok k m e x) :
    G.plan.TStrong G.time G.D (G.depth k) (G.depth k) (m/2) (G.D ^ e) x := h

lemma mono (h : G.Ok k m e x) (hk : l ≤ k) (hm : m ≤ n) (he : e ≤ f) :
    G.Ok l n f x := by
  refine ((h.st.lower (G.depth_mono hk)).lower_time (G.depth_mono hk)).mono ?_ ?_
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hm) (by norm_num)
  · exact .of_le (G.one.mono fun h => by
      rw [Real.norm_eq_abs, abs_pow, abs_pow]
      exact pow_le_pow_right₀ (h.trans (le_abs_self _)) he)

lemma relax (h : G.Ok k m e x)
    (hb : l ≤ k ∧ m ≤ n ∧ e ≤ f := by first | decide | omega) :
    G.Ok l n f x :=
  h.mono hb.1 hb.2.1 hb.2.2

lemma save (h : G.Ok k m e x)
    (hb : l ≤ k ∧ m+1 ≤ n ∧ e ≤ 256 := by first | decide | omega) :
    G.Ok l n f x := by
  suffices han : G.Ok l (m+1) 0 x from han.mono le_rfl hb.2.1 (Nat.zero_le _)
  have hs := (h.mono hb.1 le_rfl hb.2.2).st.shift (n := ((m+1 : ℤ):ℝ)/2) (by push_cast; linarith only)
  refine hs.amp (.of_le ?_)
  evt [G.one, G.trade, G.plan.one_le_R] with hd ht hr
  have hR := zero_lt_one.trans_le hr
  rw [show (m:ℝ)/2 - ((m+1 : ℤ):ℝ)/2 = -(1/2) by push_cast; ring,
      pow_zero, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg hR.le,
      ← div_eq_mul_inv, abs_one]
  exact (div_le_one (by positivity)).mpr ht

variable {y : ℋ (TSy E)}

lemma cong (h : G.Ok k m e x) (he : ∀ [Cur], x = y)
    (hb : l ≤ k ∧ m ≤ n ∧ e ≤ f := by first | decide | omega) : G.Ok l n f y :=
  (funext @he : @x = @y) ▸ h.relax hb

lemma const (x : E) : G.Ok k 0 0 (fun _ _ => x) := by
  simp only [Ok, Int.cast_zero, zero_div, pow_zero]
  exact .const x

lemma refl : G.Ok k m e (x - x) := by
  simp only [sub_self]
  exact Plan.TStrong.zero

lemma neg (hx : G.Ok k m e x) : G.Ok k m e (-x) := hx.st.neg

lemma add (hx : G.Ok k m e x) (hy : G.Ok l n f y) :
    G.Ok (min k l) (max m n) (max e f) (x+y) :=
  (hx.mono (min_le_left ..) (le_max_left ..) (le_max_left ..)).st.add
    (hy.mono (min_le_right ..) (le_max_right ..) (le_max_right ..)).st

lemma sub (hx : G.Ok k m e x) (hy : G.Ok l n f y) :
    G.Ok (min k l) (max m n) (max e f) (x-y) := by
  simp only [sub_eq_add_neg]
  exact hx.add hy.neg

lemma times (hx : G.Ok k m e x) (c : ℝ) : G.Ok k m e (c • x) := hx.st.const_smul c

lemma left (hx : G.Ok k m e x) (l : ℕ) : G.Ok (min k l) m e x :=
  hx.mono (min_le_left ..) le_rfl le_rfl

lemma right (hx : G.Ok k m e x) (l : ℕ) : G.Ok (min l k) m e x :=
  hx.mono (min_le_right ..) le_rfl le_rfl

lemma smul {a : ℋ (TSy ℝ)} (ha : G.Ok k m e a) (hy : G.Ok l n f y) :
    G.Ok (min k l) (m+n) (e+f) (fun t z => a t z • y t z) := by
  simp only [Ok, Int.cast_add, add_div, pow_add]
  exact (ha.left l).st.smul (hy.right k).st

lemma dt (hx : G.Ok k m e x) (hk : 1 ≤ k := by decide) :
    G.Ok (k-1) m (e+1) (dt x) := by
  simpa only [Ok, G.cost, add_zero, pow_succ] using
    (hx.st.dt (G.depth_drop hk)).lower (G.depth_mono (Nat.sub_le k 1))

lemma dx (hx : G.Ok k m e x) (i) (hk : 1 ≤ k := by decide) :
    G.Ok (k-1) m (e+1) (fun t => dx i (x t)) := by
  simp only [Ok, pow_succ]
  exact (hx.st.dx i (G.depth_drop hk)).lower_time (G.depth_mono (Nat.sub_le k 1))

lemma dv (hx : G.Ok k m e x) (i) (hk : 1 ≤ k := by decide) :
    G.Ok (k-1) (m-2) (e+1) (fun t => dv i (x t)) := by
  simp only [Ok, pow_succ, Int.cast_sub, sub_div, Int.cast_ofNat,
    div_self (by norm_num : (2:ℝ) ≠ 0)]
  exact (hx.st.dv i (G.depth_drop hk)).lower_time (G.depth_mono (Nat.sub_le k 1))

lemma sum {a : ℋ (Fin 3 → TSy E)} (h : ∀ i, G.Ok k m e (a i)) :
    G.Ok k m e (fun t z => ∑ i, a i t z) := by
  have hs := Plan.TStrong.sum (a := a) (u := Finset.univ) fun i _ => (h i).st
  exact hs.congr (Ev.all fun _ => by ext; simp)

variable {ι : Type} [Fintype ι] {a b : ℋ (TM ι)}

lemma ctimes (ha : G.Ok k m e a) (c : ℂ) : G.Ok k m e (c • a) := ha.st.const_smul c

lemma mm (ha : G.Ok k m e a) (hb : G.Ok l n f b) :
    G.Ok (min k l) (m+n) (e+f) (a*b) := by
  simp only [Ok, Int.cast_add, add_div, pow_add]
  exact (ha.left l).st.mat_mul (hb.right k).st

lemma circ (ha : G.Ok k m e a) (hb : G.Ok l n f b) :
    G.Ok (min k l) (m+n) (e+f) (a ⋆ₜ b) := by
  simp only [Ok, Int.cast_add, add_div, pow_add]
  exact (ha.left l).st.compM (hb.right k).st _

lemma subN (ha : G.Ok k m e a) (hb : G.Ok l n f b) (N : ℕ) (hk : N ≤ min k l) :
    G.Ok (min k l-N) (m+n-2*N) (e+f+2*N) (fun t => compRemM (1/2) N (a t) (b t)) :=
  (((ha.left l).st.compRemM (hb.right k).st (1/2) N (G.depth_drop hk)).lower_time
    (G.depth_mono (Nat.sub_le ..))).relabel (by push_cast; ring) (by intro; simp only [pow_add])

lemma sub1 (ha : G.Ok k m e a) (hb : G.Ok l n f b)
    (hk : 1 ≤ min k l := by decide) :
    G.Ok (min k l-1) (m+n-2) (e+f+2) (a ⋆ₜ b - a*b) := by
  simpa only [compRemM, Finset.sum_range_one] using! ha.subN hb 1 hk

lemma sub2 (ha : G.Ok k m e a) (hb : G.Ok l n f b)
    (hk : 2 ≤ min k l := by decide) :
    G.Ok (min k l-2) (m+n-4) (e+f+4)
      (fun t => (a ⋆ₜ b) t - (a t * b t + compTerm (1/2) 1 (a t) (b t))) := by
  simpa only [compRemM, Finset.sum_range_succ _ 1, Finset.sum_range_one] using!
    ha.subN hb 2 hk

lemma w (ha : G.Ok k m e a) : G.Ok k m e (toWeyl a) := ha.st.rebaseM _

lemma wN (ha : G.Ok k m e a) (N : ℕ) (hk : 2*N ≤ k) :
    G.Ok (k-2*N) (m-2*N) (e+2*N) (fun t => rebaseRemM (-(1/2)) N (a t)) :=
  ((ha.st.rebaseRemM (-(1/2)) N (G.depth_drop hk)).lower_time
    (G.depth_mono (Nat.sub_le ..))).relabel (by push_cast; ring) (by intro; simp only [pow_add])

lemma w1 (ha : G.Ok k m e a) (hk : 2 ≤ k := by decide) :
    G.Ok (k-2) (m-2) (e+2) (toWeyl a - a) := by
  simpa only [rebaseRemM, Finset.sum_range_one] using! ha.wN 1 hk

lemma w2 (ha : G.Ok k m e a) (hk : 4 ≤ k := by decide) :
    G.Ok (k-4) (m-4) (e+4) (toWeyl a - (a + J a)) := by
  simpa only [rebaseRemM, Finset.sum_range_succ _ 1, Finset.sum_range_one] using!
    ha.wN 2 hk

lemma j (ha : G.Ok k m e a) (hk : 2 ≤ k := by decide) :
    G.Ok (k-2) (m-2) (e+2) (J a) := by
  have ht := Ok.sum fun i => (ha.dx i (by omega)).dv i (by omega)
  refine (ht.ctimes (-Complex.I * -(1/2))).cong ?_
  intro _; funext t
  funext z; simp [J, rebaseTerm]

lemma change (h : G.Ok k m e x)
    (he : ∀ t : ℋ ℝ, Ev (t ∈ G.time.dom) → Ev (x t = y t))
    (hb : l ≤ k ∧ m ≤ n ∧ e ≤ f := by first | decide | omega) : G.Ok l n f y := by
  refine (h.relax hb).st.congr ?_
  unfold Set.EqOn
  exact Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr (he t)

lemma val (h : G.Ok k m e x) {t : ℋ ℝ} (ht : Ev (t ∈ G.time.dom)) :
    G.plan.S (m/2) (G.D ^ e) (x t) := (h.st.eval _ ht).sy

lemma dAt (h : G.Ok k m e x) {t : ℋ ℝ} (ht : Ev (t ∈ G.time.dom))
    (hk : 1 ≤ k := by decide) :
    Ev (∀ z, HasDerivAt (x · z) (PDO.dt x t z) t) := by
  have ha : 1 ≤ G.depth k :=
    (show 1 ≤ G.depth 1 by unfold depth; split <;> simp).trans (G.depth_mono hk)
  evt [h.st.ts.hasDeriv ha, ht] with f ht; exact f _ ht

lemma allDepth (h : G.Ok k m e x) (hk : G.allDepth) : G.Ok l m e x := by
  simpa only [Ok, depth, ite_eq_left hk] using h

end Ok
end Budget

/-! ## Engineering a regularized symbol pair -/

variable {ι : Type}

open Budget

/-- Estimates on the seed symbols. -/
structure Sound [Fintype ι] (G : Budget) (s : ℋ (Seed ι)) : Prop where
  gap : G.Ok 20 2 1 s.g
  inv : G.Ok 20 (-2) 1 s.inv
  err : G.Ok 12 (-2) 1 s.invErr
  h : G.Ok 20 2 1 s.h
  μ : G.Ok 20 2 1 s.μ
  ν : G.Ok 20 0 1 s.ν
  low : G.Ok 20 0 1 s.low

namespace Sound
variable [Fintype ι] {G : Budget} {s : ℋ (Seed ι)} (H : Sound G s) (e : Bool)
include H

theorem root : G.Ok 20 2 1 (s.root e) :=
  ((H.gap.times (sign e)).sub H.h)

theorem speed : G.Ok 20 2 1 s.speed := H.h.times (-2)

variable [DecidableEq ι]

theorem M : G.Ok 20 4 2 s.M :=
  ((H.h.smul H.h).sub (H.gap.smul H.gap)).smul (Ok.const (k := 20) 1)

theorem N : G.Ok 20 2 1 s.N :=
  H.speed.st.skew_sym

theorem C : G.Ok 20 2 1 (s.C e) :=
  (H.root e).st.skew_sym

theorem Linv : G.Ok 20 (-2) 1 (s.Linv e) := (H.inv.times (-sign e / 2)).st.skew_sym

theorem rhs : G.Ok 19 2 4 (s.rhs e) := by
  have r := H.root e
  exact (H.μ.sub (r.smul H.ν)).add
    ((r.dt.sub (Ok.sum fun i =>
      ((H.h.dv i).smul (r.dx i)).sub ((H.h.dx i).smul (r.dv i)))).smul
      (Ok.const (k := 20) 1))

theorem B : G.Ok 19 0 5 (s.B e) :=
  (H.inv.times (-sign e / 2)).smul (H.rhs e)

theorem lowM : G.Ok 18 2 4 s.lowM :=
  ((H.μ.ctimes Complex.I).sub H.M.j).add H.low

theorem lowN : G.Ok 18 0 3 s.lowN := H.ν.sub H.N.j

theorem ml : G.Ok 18 4 4 s.ml := H.M.add H.lowM
theorem nl : G.Ok 18 2 3 s.nl := H.N.add H.lowN
theorem m : G.Ok 18 4 4 s.m := H.ml.w
theorem n : G.Ok 18 2 3 s.n := H.nl.w

theorem mError : G.Ok 16 0 6 (s.m - s.M - Complex.I • s.μ) := by
  refine ((H.M.w2.add H.lowM.w1).add H.low).change fun t ht => ?_
  evt [(H.M.val ht).rebaseM_add (H.lowM.val ht) (-(1/2))] with he
  simp only [Seed.m, Seed.ml, toWeyl, Pi.add_apply, Pi.sub_apply]
  rw [he]
  simp only [Seed.lowM, Pi.add_apply, Pi.sub_apply]
  abel

theorem nError : G.Ok 16 (-2) 5 (s.n - s.N - s.ν) := by
  refine (H.N.w2.add H.lowN.w1).change fun t ht => ?_
  evt [(H.N.val ht).rebaseM_add (H.lowN.val ht) (-(1/2))] with he
  simp only [Seed.n, Seed.nl, toWeyl, Pi.add_apply, Pi.sub_apply]
  rw [he]
  simp only [Seed.lowN, Pi.sub_apply]
  abel

theorem nSub : G.Ok 16 0 5 (s.n - s.N) := by
  simpa using H.nError.add H.ν

end Sound

/-! ## The principal and subprincipal equations -/

namespace Seed
variable [Fintype ι] [DecidableEq ι] (s : Seed ι) (e : Bool)

private theorem skew_mul (p q : Symb 3 ℝ) (z) :
    skew p z * skew q z = (-(p z * q z)) • (1 : EndMat ι) := by
  rw [skew, skew, smul_mul_assoc, one_mul, smul_smul, mul_mul_mul_comm,
    neg_mul_neg, Complex.I_mul_I, neg_one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    Complex.coe_smul]

private theorem quad : s.C e * s.C e - s.N * s.C e = s.M := by
  funext t z
  simp only [Pi.sub_apply, Pi.mul_apply, C, N, M, skew_mul, ← sub_smul,
    root, speed, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem subprincipal (t : ℝ)
    (hd : ∀ z, HasDerivAt (s.root e · z) (dt (s.root e) t z) t)
    (hp : Differentiable ℝ (s.root e t)) (hh : Differentiable ℝ (s.h t)) :
    dt (s.C e) t +
      compTerm (1/2) 1 (s.C e t) (s.C e t) - compTerm (1/2) 1 (s.N t) (s.C e t) -
      (Complex.I • s.μ) t - (s.ν * s.C e) t = -(Complex.I • s.rhs e) t := by
  funext z
  have hv : DifferentiableAt ℝ (s.speed t) z := (hh z).const_smul (-2:ℝ)
  have he (i : Letter 3) : pd i (s.speed t) z = -2 * pd i (s.h t) z := by
    unfold pd
    change fderiv ℝ ((-2:ℝ) • s.h t) z _ = _
    rw [fderiv_const_smul (hh z)]; rfl
  have hb : pois (s.root e t) (s.root e t) z = 0 := by simp [pois, mul_comm]
  have hf : pois (s.speed t) (s.root e t) z = -2 * pois (s.h t) (s.root e t) z := by
    simp only [pois, dx, dv, he, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have ht : dt (s.C e) t z = (-Complex.I * dt (s.root e) t z) • (1 : EndMat ι) :=
    ((skewL (ι := ι)).hasFDerivAt.comp_hasDerivAt t (hd z)).deriv
  have ham (a) : hamD a (skew (s.root e t)) z =
      (-Complex.I * pois a (s.root e t) z) • (1 : EndMat ι) := by
    rw [← fderiv_hamil]
    have f := ((skewL (ι := ι)).hasFDerivAt.comp z (hp z).hasFDerivAt).fderiv
    refine Eq.trans (DFunLike.congr_fun f _) ?_
    erw [ContinuousLinearMap.comp_apply, fderiv_hamil]; rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply]
  rw [ht, C, N, (term_skew _ (hp z)).2, (term_skew _ hv).2, ham, ham, hb, hf,
    skew, mul_smul_comm, mul_one, rhs]
  simp only [← Complex.coe_smul]
  push_cast
  module

private theorem sign_not (e : Bool) : sign (!e) = -sign e := by
  cases e <;> simp [sign]

omit [Fintype ι] in
theorem sum : s.N = s.C e + s.C (!e) := by
  funext t z
  simp only [N, C, speed, root, skew, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, ← add_smul]
  congr 1
  rw [sign_not]; push_cast; ring

omit [Fintype ι] in
theorem lin_sub : s.C e - s.C (!e) = s.L e := by
  funext t z
  simp only [C, L, root, skew, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_smul]
  congr 1
  rw [sign_not]; push_cast; ring

theorem cComm (b : TM ι) : s.C e * b = b * s.C e := by
  funext t z; simp [C, skew]

-- Thus our subprincipal B is −Linv times the order-one residual.

private theorem B_eq : s.B e = s.Linv e * (Complex.I • s.rhs e) := by
  funext t z
  simp only [B, Linv, skew, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, smul_mul_assoc,
    one_mul, smul_smul, ← Complex.coe_smul]
  rw [mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

def errEye : TM ι := fun t z => s.invErr t z • (1 : EndMat ι)

theorem linv : s.L e * s.Linv e = 1 - s.errEye := by
  funext t z
  simp only [errEye, invErr, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, sub_smul,
    one_smul, sub_sub_cancel, L, Linv, skew_mul, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;> ring

end Seed

namespace Sound

variable [Fintype ι] [DecidableEq ι] {G : Budget} {s : ℋ (Seed ι)} (H : Sound G s)
include H

-- Insert the principal (`quad`) and order-one (`subprincipal`) calculations
-- into the full residual.

private theorem skew_base (e : Bool) :
    G.Ok 12 0 10 (s.R (s.C e) + Complex.I • s.rhs e) := by
  have c := H.C e
  have rems := ((c.sub2 c).sub (H.N.sub2 c)).sub (H.nSub.sub1 c)
  refine ((rems.sub (H.nError.mm c)).sub H.mError).change fun t ht => ?_
  evt [(H.root e).dAt ht, ((H.root e).val ht).diff le_top, (H.h.val ht).diff le_top,
    (H.nSub.val ht).add_compM (H.N.val ht) (c.val ht) (1/2)]
    with hd hp hh hx
  simp only [Pi.sub_apply, sub_add_cancel] at hx
  have hq := congrFun (s.quad e) t
  have hr := s.subprincipal e t hd hp hh
  simp only [Pi.sub_apply, Pi.mul_apply] at hq hr
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, wcirc, Seed.R, res]
  rw [hx, ← hq, ← neg_neg ((Complex.I • s.rhs e) t), ← hr]
  simp only [sub_mul]
  abel

end Sound

/-! ## Linearization -/

/-- Connection measuring intertwining from evolution with generator b
to evolution with generator a. -/
def inter [Fintype ι] (a b x : TM ι) : TM ι :=
  dt x + x ⋆ₜ b - a ⋆ₜ x

namespace Sound
variable [Fintype ι] [DecidableEq ι] {G : Budget} {s : ℋ (Seed ι)} (H : Sound G s)
include H

section
variable {k p : ℕ} {a b x : ℋ (TM ι)} {e f : Bool}

/-- Connection applied to a graph difference computes the residual difference exactly. -/
theorem difference (ha : G.Ok (k+1) 2 p a) (hb : G.Ok (k+1) 2 p b)
    {t : ℋ ℝ} (ht : Ev (t ∈ G.time.dom)) :
    Ev ((s.R a - s.R b) t = inter (s.n - b) a (a - b) t) := by
  have av := ha.val ht
  have bv := hb.val ht
  have n := H.n.val ht
  evt [ha.dAt ht (by omega), hb.dAt ht (by omega), av.sub_compM bv av (1/2),
    n.sub_compM bv ((ha.sub hb).val ht) (1/2),
    n.compM_sub av bv (1/2), bv.compM_sub av bv (1/2)] with da db left r u v
  have time : dt (a-b) t = dt a t - dt b t := funext fun z => ((da z).sub (db z)).deriv
  simp only [Seed.R, res, inter, wcirc, Pi.add_apply, Pi.sub_apply] at r ⊢
  rw [time, left, r, u, v]
  abel

-- A driver with principal symbol C. Its complementary driver
-- (subtract from n) has the opposite sign.

private theorem driver (ha : G.Ok k 0 p (a - s.C e)) (hk : k ≤ 20) (hp : 1 ≤ p) :
    G.Ok k 2 p a := by
  have h := ha.add (H.C e)
  simp only [sub_add_cancel] at h
  exact h.relax

theorem swap (ha : G.Ok k 0 p (a - s.C e))
    (hk : k ≤ 16 := by decide) (hp : 5 ≤ p := by decide) :
    G.Ok k 0 p (s.n - a - s.C (!e)) := by
  refine (H.nSub.sub ha).cong ?_
  intro
  rw [s.sum e]
  abel

/-- Principal operation of the connection: multiplication by the
difference of the roots (remainder order-preserving). -/
theorem principal {m : ℤ} (ha : G.Ok (k+1) 0 p (a - s.C e))
    (hb : G.Ok (k+1) 0 p (b - s.C f)) (hx : G.Ok (k+1) m p x)
    (hk : k+1 ≤ 20) (hp : 1 ≤ p) :
    G.Ok k m (2*p+2) (inter a b x - (s.C f - s.C e) * x) := by
  have r := (hx.sub1 (H.driver hb hk hp) (by omega)).add (hx.mm hb)
  have l := ((H.driver ha hk hp).sub1 hx (by omega)).add (ha.mm hx)
  refine (((hx.dt (by omega)).add r).sub l).cong ?_
  intro
  rw [mul_sub, sub_mul, sub_mul, ← s.cComm]
  unfold inter
  abel

end

/-! ## Improving the Riccati residual -/

theorem eyeErr : G.Ok 12 (-2) 1 s.errEye := H.err.smul (Ok.const (k := 12) _)

/-- With approximate residual u, the linearization
(`difference` and `principal`) shows correcting by −Linv·u
indeed improves by an order. -/
private theorem correct {k p : ℕ} {m : ℤ} {e : Bool} {a u : ℋ (TM ι)}
    (ha : G.Ok (k+1) 0 p (a - s.C e)) (hu : G.Ok (k+1) m (p-1) u)
    (he : G.Ok k (m-2) (2*p+2) (s.R a - u))
    (hb : k ≤ 12 ∧ m ≤ 2 ∧ 5 ≤ p) :
    G.Ok k (m-2) (2*p+2) (s.R (a - s.Linv e * u)) := by
  let b : ℋ (TM ι) := a - s.Linv e * u
  have hd : G.Ok (k+1) (m-2) p (s.Linv e * u) := ((H.Linv e).mm hu).relax
  have hc : G.Ok (k+1) 0 p (b - s.C e) :=
    (ha.sub hd).cong (sub_right_comm ..)
  have k' : k+1 ≤ 20 := by omega
  have p' : 1 ≤ p := by omega
  have h := H.principal (H.swap hc (by omega) hb.2.2) ha hd k' p'
  refine ((he.sub h).add (H.eyeErr.mm hu)).change fun t ht => ?_
  evt [H.difference (H.driver ha k' p') (H.driver hc k' p') ht] with hr
  rw [s.lin_sub, ← mul_assoc, Seed.linv, sub_mul, one_mul]
  simp only [b, Pi.sub_apply, Pi.add_apply, sub_sub_cancel] at hr ⊢
  rw [← hr]
  abel

/-- The explicit two-term graph solves through order one. -/
theorem initial (e : Bool) :
    G.Ok 12 0 14 (s.R (s.A0 e)) := by
  have c := H.correct (p := 6) (k := 12) (e := e) (m := 2) (a := s.C e)
    Ok.refl
    ((H.rhs e).ctimes Complex.I).neg.relax
    (by simp only [sub_neg_eq_add]; exact (H.skew_base e).relax) (by decide)
  simpa only [Seed.A0, Seed.B_eq, mul_neg, sub_neg_eq_add] using! c

theorem graph_lead {e : Bool} {A : ℋ (TM ι)}
    (ha : G.Ok 12 (-2) 16 (A - s.A0 e)) : G.Ok 12 0 16 (A - s.C e) := by
  simpa [Seed.A0, ← sub_sub] using ha.add (H.B e)

theorem graph {e : Bool} {A : ℋ (TM ι)}
    (ha : G.Ok 12 (-2) 16 (A - s.A0 e)) : G.Ok 12 2 16 A :=
  H.driver (H.graph_lead ha) (by decide) (by decide)

private theorem improve_core {e : Bool} {A : ℋ (TM ι)} {m : ℤ}
    (ha : G.Ok 12 (-2) 16 (A - s.A0 e))
    (hr : G.Ok 12 m 14 (s.R A)) (hm : m ≤ 0) :
    G.Ok 12 (-2) 16 (s.step e A - s.A0 e) ∧
    G.Ok 11 (m-2) 34 (s.R (s.step e A)) := by
  constructor
  · exact (ha.sub ((H.Linv e).mm hr)).cong (sub_right_comm ..)
  · exact H.correct (H.graph_lead ha) hr.relax
      Ok.refl (by omega)

/-- Single-step correction (for finite regularity). -/
theorem improve (e : Bool) :
    G.Ok 12 (-2) 16 (s.step e (s.A0 e) - s.A0 e) ∧
    G.Ok 11 (-2) 34 (s.R (s.step e (s.A0 e))) := by
  exact H.improve_core (m := 0) Ok.refl (H.initial e) le_rfl

/-- Iteration for all-depth symbols; save half an order for resetting amplitude. -/
theorem arbitrary (e : Bool) (hd : G.allDepth) (n : ℕ) :
    ∃ A : ℋ (TM ι), G.Ok 12 (-2) 16 (A - s.A0 e) ∧ G.Ok 12 (-n) 14 (s.R A) := by
  induction n with
  | zero => exact ⟨s.A0 e, Ok.refl, H.initial e⟩
  | succ n ih =>
    obtain ⟨A, ha, hr⟩ := ih
    obtain ⟨hb, hs⟩ := H.improve_core ha hr (by omega)
    exact ⟨_, hb, (hs.save (l := 11)).allDepth hd⟩

/-! ## Parametrix of a graph difference -/

theorem param_rough {A : ℋ (Bool → TM ι)}
    (ha : ∀ e, G.Ok 12 (-2) 16 (A e - s.A0 e)) (e : Bool) :
    G.Ok 11 (-2) 20 (1 - s.Linv e ⋆ₜ (A e - A (!e))) ∧
    G.Ok 11 (-2) 20 (1 - (A e - A (!e)) ⋆ₜ s.Linv e) := by
  have h := (H.graph (ha e)).sub (H.graph (ha (!e)))
  have hd : G.Ok 12 0 16 (A e - A (!e) - s.L e) := by
    refine ((H.graph_lead (ha e)).sub (H.graph_lead (ha (!e)))).cong ?_
    intro; rw [← Seed.lin_sub]; abel
  have i := H.Linv e
  constructor
  · refine ((H.eyeErr.sub (i.mm hd)).sub (i.sub1 h)).cong ?_
    intro
    have hc : s.Linv e * s.L e = s.L e * s.Linv e := by
      funext t z; simp [Seed.L, skew]
    rw [mul_sub, hc, Seed.linv]
    abel
  · refine ((H.eyeErr.sub (hd.mm i)).sub (h.sub1 i)).cong ?_
    intro
    rw [sub_mul, Seed.linv]
    abel

end Sound

section
variable {d : ℕ} [Fintype ι] [DecidableEq ι] {P : Plan d}
  {m n k : ℝ} {A B C : ℋ ℝ} {x y z : ℋ (Symb d (EndMat ι))}

theorem mul_err (hx : P.S m A x) (hy : P.S n B y) (hz : P.S k C z) :
    Ev (x ⋆ₛ (1 - y ⋆ₛ z) = x - x ⋆ₛ y ⋆ₛ z) := by
  have e : P.S 0 1 (1 : ℋ (Symb d (EndMat ι))) := .const 1
  evt [hx.compM_sub e (hy.compM hz (1/2)) (1/2), hx.compM_one (1/2),
    hx.compM_assoc hy hz (1/2)] with h i j
  rw [h, i, j]

theorem err_mul (hx : P.S m A x) (hy : P.S n B y) (hz : P.S k C z) :
    Ev ((1 - x ⋆ₛ y) ⋆ₛ z = z - x ⋆ₛ (y ⋆ₛ z)) := by
  have e : P.S 0 1 (1 : ℋ (Symb d (EndMat ι))) := .const 1
  evt [e.sub_compM (hx.compM hy (1/2)) hz (1/2), hz.one_compM (1/2),
    hx.compM_assoc hy hz (1/2)] with h i j
  rw [h, i, j]

private theorem slide (hx : P.S m A x) (hy : P.S n B y) :
    Ev ((1 - x ⋆ₛ y) ⋆ₛ x = x ⋆ₛ (1 - y ⋆ₛ x)) := by
  evt [err_mul hx hy hx, mul_err hx hy hx, hx.compM_assoc hy hx (1/2)] with l r a
  rw [l, r, a]

end

namespace Sound
variable [Fintype ι] [DecidableEq ι] {G : Budget} {s : ℋ (Seed ι)} (H : Sound G s)
include H

omit H in
private theorem newton {m : ℤ} (hm : m ≤ -2) {a t : ℋ (TM ι)}
    (ha : G.Ok 12 2 16 a) (ht : G.Ok 11 (-2) 2 t)
    (hl : G.Ok 11 m 20 (1 - t ⋆ₜ a))
    (hr : G.Ok 11 m 20 (1 - a ⋆ₜ t)) :
    ∃ b : ℋ (TM ι), G.Ok 11 (-2) 2 b ∧
      G.Ok 11 (m-1) 20 (1 - b ⋆ₜ a) ∧ G.Ok 11 (m-1) 20 (1 - a ⋆ₜ b) := by
  let l : ℋ (TM ι) := 1 - t ⋆ₜ a
  let r : ℋ (TM ι) := 1 - a ⋆ₜ t
  let b : ℋ (TM ι) := t + l ⋆ₜ t
  have hd : G.Ok 11 (-2) 2 (l ⋆ₜ t) := (hl.circ ht).save
  refine ⟨b, ht.add hd, ?_, ?_⟩
  -- In each direction the error squares.
  · have h : G.Ok 11 (m-1) 20 (l ⋆ₜ l) := (hl.circ hl).save
    refine h.change fun v hv => ?_
    evt [mul_err (hl.val hv) (ht.val hv) (ha.val hv),
      (ht.val hv).add_compM (hd.val hv) (ha.val hv) (1/2)] with square plus
    simp only [b, l, wcirc, Pi.one_apply, Pi.add_apply, Pi.sub_apply] at square plus ⊢
    rw [square, plus, ← sub_sub]
  · have h : G.Ok 11 (m-1) 20 (r ⋆ₜ r) := (hr.circ hr).save
    refine h.change fun v hv => ?_
    evt [err_mul (ha.val hv) (ht.val hv) (hr.val hv),
      (ha.val hv).compM_add (ht.val hv) (hd.val hv) (1/2),
      slide (ht.val hv) (ha.val hv)] with square plus flip
    simp only [b, l, r, wcirc, Pi.one_apply, Pi.add_apply, Pi.sub_apply] at square plus ⊢
    rw [square, plus, flip, ← sub_sub]

theorem param {A : ℋ (Bool → TM ι)} (ha : ∀ e, G.Ok 12 (-2) 16 (A e - s.A0 e)) (e : Bool)
    (n : ℕ) :
    ∃ t : ℋ (TM ι), G.Ok 11 (-2) 2 t ∧
      G.Ok 11 (-n-2) 20 (1 - t ⋆ₜ (A e - A (!e))) ∧
      G.Ok 11 (-n-2) 20 (1 - (A e - A (!e)) ⋆ₜ t) := by
  induction n with
  | zero => exact ⟨_, (H.Linv e).relax, H.param_rough ha e⟩
  | succ n ih =>
    obtain ⟨t, ht, hl, hr⟩ := ih
    rw [show -(n.succ : ℤ) - 2 = -n - 2 - 1 by omega]
    exact newton (by omega) ((H.graph (ha e)).sub (H.graph (ha (!e)))) ht hl hr

/-! ## Inverse intertwining -/

-- Leibniz for the connection on the inverse defect.

omit H in
private theorem leibniz {a g k d : ℋ (TM ι)}
    (ha : G.Ok 12 2 16 a) (hg : G.Ok 12 2 16 g)
    (hk : G.Ok 12 (-2) 1 k) (hd : G.Ok 12 2 16 d)
    (t : ℋ ℝ) (ht : Ev (t ∈ G.time.dom)) :
    Ev ((- inter a a (1 - k ⋆ₜ d) - k ⋆ₜ inter g a d) t =
      (inter a g k ⋆ₜ d) t) := by
  have av := ha.val ht
  have gv := hg.val ht
  have kv := hk.val ht
  have dv := hd.val ht
  have x := (hk.dt.add (hk.circ hg)).val ht
  have y := (hd.dt.add (hd.circ ha)).val ht
  -- Expand: the two products involving k # g # d cancel by associativity,
  -- the time derivative terms by the product rule, the a terms by the
  -- mul_err and err_mul identities.
  evt [err_mul kv dv av, mul_err av kv dv,
    kv.compM_sub y (gv.compM dv (1/2)) (1/2),
    kv.compM_add (hd.dt.val ht) (dv.compM av (1/2)) (1/2),
    x.sub_compM (av.compM kv (1/2)) dv (1/2),
    (hk.dt.val ht).add_compM (kv.compM gv (1/2)) dv (1/2),
    kv.compM_assoc gv dv (1/2),
    hk.st.ts.dt_compM hd.st.ts (by unfold depth; split <;> simp) (1/2), ht]
    with l r r1 r2 l1 l2 assoc time ht
  have der : dt (1 - k ⋆ₜ d) t = _ :=
    Eq.trans (show _ = -dt (k ⋆ₜ d) t from funext fun _ => deriv_const_sub _)
      (congrArg Neg.neg (time t ht))
  simp only [inter, wcirc, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply] at der l1 r1 ⊢
  rw [der, l, r, r1, r2, l1, l2, assoc]
  abel

private theorem inter_bound {e : Bool} {a b x : ℋ (TM ι)}
    (ha : G.Ok 12 0 16 (a - s.C e)) (hb : G.Ok 12 0 16 (b - s.C e))
    (hx : G.Ok 11 (-2) 20 x) :
    G.Ok 10 (-2) 42 (inter a b x) := by
  simpa only [sub_self, zero_mul, sub_zero] using!
    H.principal (e := e) (f := e) ha.relax hb.relax hx (by decide) (by decide)

/-- An approximate inverse at principal level already intertwines:
the connection is order-preserving here, the connection applied
to the graph difference is small, so use the Leibniz rule. -/
theorem intertwine {A : ℋ (Bool → TM ι)}
    (ha : ∀ e, G.Ok 12 (-2) 16 (A e - s.A0 e))
    (hr : ∀ e, G.Ok 11 (-2) 34 (s.R (A e))) (e : Bool) :
    G.Ok 10 (-4) 62 (inter (A e) (s.n - A (!e)) (s.Linv e)) := by
  let x : ℋ (TM ι) := inter (A e) (s.n - A (!e)) (s.Linv e)
  have a := H.graph (ha e)
  have b := H.graph (ha (!e))
  have d := a.sub b
  have g := H.n.sub b
  have k := H.Linv e
  have u := H.graph_lead (ha e)
  have v := H.swap (H.graph_lead (ha (!e)))
  rw [Bool.not_not] at v
  obtain ⟨l, r⟩ := H.param_rough ha e
  have fwd : G.Ok 11 (-2) 34 (inter (s.n - A (!e)) (A e) (A e - A (!e))) :=
    ((hr e).sub (hr (!e))).change fun _ => H.difference a b
  have rough : G.Ok 10 (-2) 42 x := H.inter_bound u v k.relax
  -- Compose on the right with the graph difference; then undo it.
  have right : G.Ok 10 (-2) 42 (x ⋆ₜ (A e - A (!e))) :=
    ((H.inter_bound u u l).neg.sub (k.circ fwd)).change
      (leibniz a g k.relax d)
  refine ((rough.circ r).add (right.circ k)).change fun t ht => ?_
  evt [mul_err (rough.val ht) (d.val ht) (k.val ht)] with cut
  simp only [wcirc, Pi.add_apply, Pi.sub_apply, Pi.one_apply] at cut ⊢
  rw [cut, sub_add_cancel]

end Sound
end Ric

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
