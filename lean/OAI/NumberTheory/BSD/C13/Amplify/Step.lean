module

public import OAI.NumberTheory.BSD.C13.Factor
public import OAI.NumberTheory.BSD.C13.Amplify.Gain
public import Mathlib.Data.Fintype.Card
public import OAI.NumberTheory.BSD.C13.Frame.Defs
import OAI.NumberTheory.BSD.C13.Frame.Good
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Vec
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BSD.C13.CashRat

set_option autoImplicit false
noncomputable section
open scoped OAI.NumberTheory.BSD.CashRat

namespace OAI.NumberTheory.BSD.C13.Amplify
variable {ι : Type*} {ν : ℝ} {α γ : ℚ}

@[expose] public section

structure Step (ι : Type*) (ν : ℝ) (α γ : ℚ) where
  i : ι
  otherA : ι → ℚ
  otherC : ι → ℚ
  b : ℚ
  w : ℚ
  β : ℚ
  h : ℚ
  ha : ∀ j, α < otherA j
  hc : ∀ j, γ < otherC j
  hν : 0 < ν
  hα : 0 ≤ α
  hγ : 0 ≤ γ
  hb : α < b
  hw : γ < w
  hβ : 0 < β
  hh : 0 < h
  strict : (w : ℝ) * (w + h) < ν * b * h

namespace Step
variable (s : Step ι ν α γ)

def x := s.b + 2 * s.β
def y := s.b + s.β
def z := s.w + 5 * s.h
def v := s.w + s.h

def p := s.x / s.b
def k := (s.v * s.p - s.w) / s.h
def dL := s.x * (s.p - 1)
def dM := s.w * s.v / s.h * (s.p - 1)^2

def energy : ℝ := s.dL * ν - s.dM

open Classical in
def a (q : ℚ) : ι → ℚ := Function.update s.otherA s.i q
open Classical in
def c (q : ℚ) : ι → ℚ := Function.update s.otherC s.i q

@[simp] lemma a_i (q) : s.a q s.i = q := by simp [a]
@[simp] lemma c_i (q) : s.c q s.i = q := by simp [c]

lemma a_other (q) {j} (h : j ≠ s.i) : s.a q j = s.otherA j := by simp [a,h]
lemma c_other (q) {j} (h : j ≠ s.i) : s.c q j = s.otherC j := by simp [c,h]

lemma a_lt {q} (hq : α < q) : ∀ j, α < s.a q j := by
  intro j
  by_cases e : j = s.i
  · simpa [e]
  rw [s.a_other _ e]
  exact s.ha j

lemma c_lt {q} (hq : γ < q) : ∀ j, γ < s.c q j := by
  intro j
  by_cases e : j = s.i
  · simpa [e]
  rw [s.c_other _ e]
  exact s.hc j

lemma hx : α < s.x := by cash [s.hb, s.hβ] unfold [x]
lemma hy : α < s.y := by cash [s.hb, s.hβ] unfold [y]
lemma hz : γ < s.z := by cash [s.hw, s.hh] unfold [z]
lemma hv : γ < s.v := by cash [s.hw, s.hh] unfold [v]

lemma b_pos : 0 < s.b := s.hα.trans_lt s.hb
lemma x_pos : 0 < s.x := s.hα.trans_lt s.hx
lemma w_pos : 0 < s.w := s.hγ.trans_lt s.hw
lemma v_pos : 0 < s.v := s.hγ.trans_lt s.hv

lemma bp : s.b * s.p = s.x := mul_div_cancel₀ _ s.b_pos.ne'

lemma hk : s.h * s.k = s.v * s.p - s.w := mul_div_cancel₀ _ s.hh.ne'

lemma p_gt : 1 < s.p :=
  (one_lt_div s.b_pos).mpr (by cash [s.hβ] unfold [x])

lemma dL_pos : 0 < s.dL := mul_pos s.x_pos (sub_pos.mpr s.p_gt)

lemma dM_pos : 0 < s.dM :=
  mul_pos (div_pos (mul_pos s.w_pos s.v_pos) s.hh) (pow_pos (sub_pos.mpr s.p_gt) _)

lemma dL_eq : s.b * s.p^2 = s.x + s.dL := by
  rw [dL, ← s.bp]
  ring

lemma dM_eq : s.v * s.p^2 - s.h * s.k^2 = s.w - s.dM := by
  unfold dM k v
  have := s.hh
  field_simp
  ring

lemma energy_pos : 0 < s.energy := by
  have lt : (s.w : ℝ) * s.v / s.h < ν * s.b :=
    (div_lt_iff₀ (by exact_mod_cast s.hh)).mpr (by simpa [v] using s.strict)
  rw [energy, dM, dL, ← s.bp]
  push_cast
  have p : (1 : ℝ) < s.p := by exact_mod_cast s.p_gt
  have h := mul_lt_mul_of_pos_right lt (pow_pos (sub_pos.mpr p) 2)
  apply sub_pos.mpr (h.trans ?_)
  cash only [s.hν, s.b_pos, p]

end Step

def stepBound (ν : ℝ) (α γ : ℚ) (cost : (ι → ℚ) → (ι → ℚ) → ℝ) : Prop :=
  ∀ s : Step ι ν α γ, cost (s.a s.x) (s.c s.w) ≤ 2 * cost (s.a s.y) (s.c s.z)

end

variable {cost : (ι → ℚ) → (ι → ℚ) → ℝ}

private def mix [DecidableEq ι] (x y : ℚ) (t : Finset ι) : ι → ℚ :=
  fun i => if i ∈ t then y else x

private theorem allSteps [Fintype ι] (hs : stepBound ν α γ cost)
    (hν : 0 < ν) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    {a c : ℝ} {x w y z : ℚ} (ha : α < a) (hc : γ < c)
    (h : GainStep ν a c x w y z) :
    cost (fun _ => x) (fun _ => w) ≤
      2 ^ Fintype.card ι * cost (fun _ => y) (fun _ => z) := by
  classical
  obtain ⟨b, h, hb, hw, hbx, hh, hy, hz, strict⟩ := h
  have hb' : α < b := by exact_mod_cast ha.trans_le hb
  have hw' : γ < w := by exact_mod_cast hc.trans_le hw
  have ha' (t : Finset ι) (i) : α < mix x y t i := by
    unfold mix; split <;> cash only [hb', hbx, hy]
  have hc' (t : Finset ι) (i) : γ < mix w z t i := by
    unfold mix; split <;> cash only [hw', hh, hz]
  suffices aux : ∀ t : Finset ι, cost (fun _ => x) (fun _ => w) ≤
      2 ^ t.card * cost (mix x y t) (mix w z t) by
    delta mix at aux
    simpa using aux Finset.univ
  intro t
  induction t using Finset.induction with
  | empty => delta mix; simp
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi, pow_succ, mul_assoc]
    apply ih.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let s : Step ι ν α γ :=
      ⟨i, mix x y t, mix w z t, b, w, (x-b)/2, h,
       ha' t, hc' t, hν, hα, hγ, hb', hw', by cash only [hbx], hh, strict⟩
    have ex : s.x = x := by dsimp [s, Step.x]; ring
    have ey : s.y = y := by dsimp [s, Step.y]; cash only [hy]
    have pre (u v : ℚ) : Function.update (mix u v t) i u = mix u v t := by
      funext j
      by_cases e : j = i <;> simp [mix, e, hi]
    have post (u v : ℚ) : Function.update (mix u v t) i v = mix u v (insert i t) := by
      funext j
      by_cases e : j = i <;> simp [mix, e]
    have H := hs s
    rw [ex, ey, show s.z = z from hz.symm] at H
    simpa only [Step.a, Step.c, s, pre, post] using H

public theorem stepBound.gain [Fintype ι] (hs : stepBound ν α γ cost)
    (hν : 0 < ν) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    {a c a' c' : ℚ} (hg : Gain (Fintype.card ι) ν a c a' c')
    (ha : (α : ℝ) < min (a:ℝ) (c/ν)) (hc : γ < c)
    (hn : 0 ≤ cost (fun _ => a') (fun _ => c')) :
    cost (fun _ => a) (fun _ => c) / ((a : ℝ) * c)^Fintype.card ι ≤
      2 * (cost (fun _ => a') (fun _ => c') / ((a' : ℝ) * c')^Fintype.card ι) := by
  have ap : 0 < a := by cash only [ha,hα] over ℝ
  have cp : 0 < c := hγ.trans_lt hc
  obtain ⟨ap', cp'⟩ := hg.pos hν ap cp
  obtain ⟨_, _, n, x, w, ex, ew, ex', ew', chain, loss⟩ := hg
  have iter (j) (hj : j ≤ n) :
      cost (fun _ => x j) (fun _ => w j) ≤
        (2 ^ j)^Fintype.card ι * cost (fun _ => a') (fun _ => c') := by
    induction j with
    | zero => simp [ex', ew']
    | succ j ih =>
      apply (allSteps hs hν hα hγ ha (Rat.cast_lt.mpr hc) (chain j hj)).trans
      rw [pow_succ', mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) (by positivity)
  have endp := iter n le_rfl
  rw [ex, ew] at endp
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_of_nonneg_right endp (by positivity)).trans
  rw [mul_right_comm, ← mul_pow, ← mul_assoc _ (a':ℝ), mul_right_comm 2]
  exact mul_le_mul_of_nonneg_right loss hn

@[expose] public section

namespace Step

variable (s : Step ι ν α γ)
variable {I : Scope} {S : Split I} (P : Pairs S ι)

open scoped ComplexOrder
open FMat

/-- Fixed vertical step. -/
def H : Width := s.β • outer (P.y s.i).row

/-- Fixed horizontal step. -/
def K : Width := (5 * s.h) • outer (P.z s.i).row

/-- Auxiliary unrestricted row. -/
def off (n : ℚ) : MarkRow :=
  -((s.k * n) • (P.mu s.i).row)

/-- Moving auxiliary step. -/
def J (n : ℚ) : Width :=
  s.h • outer ((P.z s.i).row + s.off P n)

/-- Companion unrestricted step; factor K + D through J (on sections). -/
def D (n : ℚ) : Width := (5 * s.h) • outer (s.off P n)

def C : Width :=
  s.dL • outer P.lam.row - s.dM • outer (P.mu s.i).row

open Classical in
def direction (q : ℚ) : ι → ℚ := Pi.single s.i q

@[simp] lemma direction_i (q) : s.direction q s.i = q := by simp [direction]
lemma direction_other (q) {j} (h : j ≠ s.i) : s.direction q j = 0 := by simp [direction,h]
@[simp] lemma direction_zero : s.direction 0 = 0 := by simp [direction]

/-- Paired width, changing the widths u,v and direction q of the i-th tile. -/
def L (u v q : ℚ) : Width :=
  P.center (s.a u) (s.c v) (s.direction q)

/-- Zero-center case, before or after change. -/
def raw (u v : ℚ) : Width :=
  P.center (s.a u) (s.c v) 0

/-- Starting width for vertical exact row. -/
def R (n : ℚ) : Width := s.L P s.b s.v (s.p*n)

def input (n : ℚ) : Width := s.L P s.x s.w n + n^2 • s.C P

lemma step_H : EStep I (s.H P) :=
  .smul_outer (P.y_good _) s.hβ.le

lemma step_K : EStep I (s.K P) :=
  .smul_outer (P.z_good _) (mul_nonneg (by norm_num) s.hh.le)

lemma off_good (n) : GoodRowIn S.u .E (s.off P n) :=
  ((S.good_axis_u (P.mu_mem _)).qsmul _).neg

lemma step_J (n) : EStep I (s.J P n) :=
  .smul_outer ((P.z_good _).add ((s.off_good P n).mono S.u_sub)) s.hh.le

lemma step_D (n) : EStep S.u (s.D P n) :=
  .smul_outer (s.off_good P n) (mul_nonneg (by norm_num) s.hh.le)

lemma good_C : GoodWidthIn S.u (s.C P) :=
  ((S.good_axis_u P.lam_mem).smul_outer _).sub
    ((S.good_axis_u (P.mu_mem _)).smul_outer _)

/-- Energy lower bound in the λ direction when μ has unit energy. -/
lemma C_energy (g : Width →ₗ[ℝ] ℝ) (hl : ν ≤ g (outer P.lam.row))
    (hm : g (outer (P.mu s.i).row) = 1) :
    s.energy ≤ g (s.C P) := by
  rw [C, map_sub, map_rat_smul, map_rat_smul, hm]
  simp only [Rat.smul_def, mul_one, energy]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hl (by exact_mod_cast s.dL_pos.le)) _

@[simp] lemma L_zero (u v) : s.L P u v 0 = s.raw P u v := by rw [L, direction_zero, raw]

private lemma L_sub (u v q u' v' q') :
    s.L P u v q - s.L P u' v' q' = P.tile s.i u v q - P.tile s.i u' v' q' := by
  rw [L, L, P.center_change s.i]
  · simp
  · intro j hj; rw [s.a_other _ hj, s.a_other _ hj]
  · intro j hj; rw [s.c_other _ hj, s.c_other _ hj]
  · intro j hj; rw [s.direction_other _ hj, s.direction_other _ hj]

lemma raw_add_H (u v) :
    s.raw P u v + s.H P = s.raw P (u + s.β) v := by
  symm
  rw [← sub_eq_iff_eq_add']
  rw [← L_zero, ← L_zero, L_sub, P.tile_zero, P.tile_zero, H, add_smul]
  abel

lemma raw_add_K :
    s.raw P s.x s.w + s.K P = s.raw P s.x s.z := by
  symm
  rw [← sub_eq_iff_eq_add', ← L_zero, ← L_zero, L_sub, P.tile_zero, P.tile_zero, K, z, add_smul]
  abel

lemma raw_x_sub_H (v) : s.raw P s.x v - s.H P = s.raw P s.y v := by
  rw [sub_eq_iff_eq_add, raw_add_H, show s.y + s.β = s.x by simp [x,y,two_mul,add_assoc]]

lemma raw_y_sub_H (v) : s.raw P s.y v - s.H P = s.raw P s.b v := by
  rw [sub_eq_iff_eq_add, raw_add_H, y]

private lemma vertical (y l : MarkRow) (n : ℚ) :
    s.x • outer (y - n • l) + n^2 • (s.dL • outer l) =
      s.b • outer (y - (s.p*n) • l) + s.β • outer y + s.β • outer y := by
  simp only [outer_sub, outer_smul_of_trivial, crossW_smul_right]
  match_scalars
  · simp [x,two_mul,add_assoc]
  · linear_combination -n^2 * s.dL_eq
  · linear_combination n * s.bp

private lemma horizontal (z m : MarkRow) (n : ℚ) :
    s.w • outer (z - n • m) - n^2 • (s.dM • outer m)
      + s.h • outer (z - (s.k*n) • m) =
      s.v • outer (z - (s.p*n) • m) := by
  simp only [outer_sub, outer_smul_of_trivial, crossW_smul_right]
  match_scalars
  · simp [v]
  · linear_combination -n^2 * s.dM_eq
  · linear_combination -n * s.hk

lemma input_add_J (n) :
    s.input P n + s.J P n = s.R P n + s.H P + s.H P := by
  rw [input, R, C, J, off, ← sub_eq_add_neg, H, smul_sub]
  have e := s.L_sub P s.x s.w n s.b s.v (s.p*n)
  rw [Pairs.tile, Pairs.tile] at e
  linear_combination (norm := abel) e + s.vertical (P.y s.i).row P.lam.row n
    + s.horizontal (P.z s.i).row (P.mu s.i).row n

lemma mm_L (u v q) : S.mm (s.L P u v q) = s.raw P u v := by
  simp [L, raw]

lemma mm_R (n) : S.mm (s.R P n) = s.raw P s.b s.v := s.mm_L ..

lemma mm_input (n) : S.mm (s.input P n) = s.raw P s.x s.w := by
  rw [input, map_add, mm_L, map_smul, S.mm_of_u (s.good_C P).2, smul_zero, add_zero]

lemma mm_raw (u v) : S.mm (s.raw P u v) = s.raw P u v := by simp [raw]

lemma good_L (u v q) : GoodWidthIn I (s.L P u v q) :=
  P.good_center ..

lemma good_raw (u v) : GoodWidthIn I (s.raw P u v) :=
  P.good_center ..

lemma good_input (n) : GoodWidthIn I (s.input P n) :=
  (s.good_L ..).add (((s.good_C P).mono S.u_sub).qsmul S.allDiv _)

lemma mm_H : S.mm (s.H P) = s.H P :=
  S.mm_of_m ((S.good_axis_m (P.y_mem _)).smul_outer _).2

end Step

/-- The diagonal threshold. -/
abbrev base {I : Scope} {S : Split I} (P : Pairs S ι) (α γ : ℚ) : Width :=
  S.diag (P.coef (fun _ => α) (fun _ => γ))

section Tail
open scoped ComplexOrder
variable {I : Scope} {S : Split I} {P : Pairs S ι} {T : Width}
variable (hT : T = base P α γ)

include hT

lemma base_nonneg (hα : 0 ≤ α) (hγ : 0 ≤ γ) : 0 ≤ T := by
  rw [hT]
  apply S.diag_nonneg
  rw [P.forall_mem]
  simp [hα,hγ]

lemma tail_const {u v : ℚ} (hu : α < u) (hv : γ < v) (t) :
    S.inTail T (P.center (fun _ => u) (fun _ => v) t) := by
  rw [hT]
  exact P.inTail_center_coef (fun _ => hu) (fun _ => hv) t

namespace Step
variable (s : Step ι ν α γ)

lemma tail_raw {u v} (hu : α < u) (hv : γ < v) : S.inTail T (s.raw P u v) := by
  rw [hT]
  exact P.inTail_center_coef (s.a_lt hu) (s.c_lt hv) 0

lemma tail_L {u v} (hu : α < u) (hv : γ < v) (n) : S.inTail T (s.L P u v n) := by
  rw [hT]
  exact P.inTail_center_coef (s.a_lt hu) (s.c_lt hv) _

lemma tail_R (n) : S.inTail T (s.R P n) :=
  s.tail_L hT s.hb s.hv _

lemma tail_input (n) : S.inTail T (s.input P n) :=
  (s.tail_L hT s.hx s.hw n).add_u ((s.good_C P).qsmul S.allDiv_u _)

end Step

end Tail

/-- Normalize, divide by constant rank factor, and conserve over centers. -/
lemma gain_center [Fintype ι] {I : Scope} {S : Split I} {P : Pairs S ι}
    {T : Width} (hT : T = base P α γ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hν : 0 < ν)
    {fee len : Width → ℝ}
    (hs : ∀ s : Step ι ν α γ,
      fee (s.raw P s.x s.w) ≤ 2 * fee (s.raw P s.y s.z))
    (hcons : ∀ a c, S.inTail T (P.center a c 0) → P.Conserved a c fee)
    (hnn : ∀ a c, S.inTail T (P.center a c 0) → 0 ≤ fee (P.center a c 0))
    {k : ℝ} (hk : 0 ≤ k)
    (hlen : ∀ a c, S.inTail T (P.center a c 0) → ∀ t,
      len (P.center a c t) = k * S.vol (P.coef a c))
    {a c a' c' : ℚ} (hg : Gain (Fintype.card ι) ν a c a' c')
    (ha : (α : ℝ) < min (a : ℝ) (c/ν)) (hc : γ < c) (t) :
    let W := P.center (fun _ => a) (fun _ => c) t
    let W' := P.center (fun _ => a') (fun _ => c') 0
    fee W / len W ≤ 2 * (fee W' / len W') := by
  have a0 : α < a := Rat.cast_lt.mp (lt_of_lt_of_le ha (min_le_left ..))
  have a1 : α < a' := Rat.cast_lt.mp (ha.trans_le hg.1)
  have t0 := tail_const hT a0 hc 0
  have t1 := tail_const hT a1 (hc.trans_le hg.2.1) 0
  have step : stepBound ν α γ (fun a c => fee (P.center a c 0)) := hs
  dsimp only
  rw [hcons _ _ t0 t, hlen _ _ t0, hlen _ _ t1, P.vol_coef_const, P.vol_coef_const,
      div_mul_eq_div_div_swap, div_mul_eq_div_div_swap _ k, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (step.gain hν hα hγ hg ha hc (hnn _ _ t1)) hk

end


/-!
## The aspect-ratio argument for exact rank lift

Here we prove the numerical implication used to obtain a pair of sections
with *zero* lifting obstacle, given

1. an upper bound `allowance` on the price loss of requiring a lift;
2. an energy inequality about price loss versus rank loss;
3. a triangle-like inequality on rank loss under factorization.

These properties are justified separately by arithmetic-bundle arguments.
The bounds must be uniform in the sections as well as the center variable.
-/

open RankCircuits.EC (Geo)
open scoped ComplexOrder

variable {I : Scope} {S : Split I} {P : Pairs S ι} {T : Width}

variable {σ : Type*}

/-- Upper bound on price loss of requiring a lift. Evaluated at
`W` the base of a pencil sequence with step `H`. -/
@[expose] public def allowance (call mass : Width → ℝ) (u : Finset σ)
    (d : σ → Width → ℝ) (H W : Width) : ℝ :=
  call W - mass W + ∑ i ∈ u, (call W + d i (W+H+H) - 2 * d i (W+H))

/-- Upper bound stays uniform as the center moves, since second differences
are insensitive to change preserving the marker block. -/
public theorem allowance_bounded {call mass : Width → ℝ} {u : Finset σ}
    {d : σ → Width → ℝ} {H : Width}
    {a c : ι → ℚ}
    (bd : ∃ b, ∀ t, call (P.center a c t) ≤ b)
    (cmass : P.Conserved a c mass) (cd : ∀ i ∈ u, P.Conserved a c (d i))
    (diag : S.inTail T (P.center a c 0))
    (sd : ∀ i ∈ u, ∀ X Y : Width, S.inTail T X → S.inTail T Y → S.mm X = S.mm Y →
      d i (X+H+H) - 2 * d i (X+H) + d i X = d i (Y+H+H) - 2 * d i (Y+H) + d i Y) :
    ∃ b, ∀ t, allowance call mass u d H (P.center a c t) ≤ b := by
  obtain ⟨b,hb⟩ := bd
  refine ⟨allowance (fun _ => b) mass u d H (P.center a c 0), fun t => ?_⟩
  unfold allowance
  rw [cmass t]
  refine add_le_add (sub_le_sub_right (hb t) _) (Finset.sum_le_sum fun i hi => ?_)
  have eq : S.mm (P.center a c t) = S.mm (P.center a c 0) := by simp
  have in_t := diag.mono_mm (P.good_center _ _ t) eq.ge
  cash only [sd i hi _ _ in_t diag eq, cd i hi t, hb t]

variable (s : Step ι ν α γ) (hT : T = base P α γ)
variable {E : Geo} {rankLoss priceLoss : Width → MarkVal → Width → ℝ}

include hT in
/-- Energy-counting bound at centered widths, uniform in the section of `J`. -/
public theorem Step.loss_bound
    {cap price call : Width → ℝ}
    (cap_bd : ∀ a c, S.inTail T (P.center a c 0) → ∃ b, ∀ t, cap (P.center a c t) ≤ b)
    (conserved : ∀ a c, S.inTail T (P.center a c 0) → P.Conserved a c price)
    (call_bd : ∀ a c, S.inTail T (P.center a c 0) → ∃ b, ∀ t, call (P.center a c t) ≤ b)
    (upper : ∀ {J}, EStep I J → ∀ e ∈ marks E J,
      ∀ {W R}, S.inTail T W → S.inTail T R → W + J = R + s.H P + s.H P →
        priceLoss J e W ≤ cap R)
    (lower : ∀ {J}, EStep I J → ∀ e ∈ marks E J,
      ∀ {W}, S.inTail T W → price W - call W ≤ priceLoss J e W)
    (twist : ∀ {J}, EStep I J → ∀ e ∈ marks E J,
      ∀ {W}, S.inTail T W → ∀ n : ℚ,
        (n:ℝ)^2 * s.energy * rankLoss J e W ≤
          priceLoss J e (W + n^2 • s.C P) - priceLoss J e W) :
    ∃ b, ∀ (n : ℚ), ∀ e ∈ marks E (s.J P n),
      (n:ℝ)^2 * s.energy * rankLoss (s.J P n) e (s.L P s.x s.w n) ≤ b := by
  have v := s.tail_raw hT s.hb s.hv
  have x := s.tail_raw hT s.hx s.hw
  obtain ⟨b,hb⟩ := cap_bd _ _ v
  obtain ⟨c,hc⟩ := call_bd _ _ x
  refine ⟨b - (price (s.raw P s.x s.w) - c), fun n e he => ?_⟩
  have j := s.step_J P n
  have l := s.tail_L hT s.hx s.hw n
  apply (twist j e he l n).trans
  exact sub_le_sub
    ((upper j e he (s.tail_input hT n) (s.tail_R hT n) (s.input_add_J P n)).trans (hb _))
    ((sub_le_sub (conserved _ _ x (s.direction n)).ge (hc _)).trans (lower j e he l))

private lemma nonpos_of_sq_bound {x b : ℝ} (hx : ∀ n : ℚ, (n:ℝ)^2 * x ≤ b) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_rat_gt (max (b/x) 1)
  have hn1 := (le_max_right _ _).trans_lt hn
  have hn2 := (div_lt_iff₀ pos).mp ((le_max_left _ _).trans_lt hn)
  have hn3 : (n:ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]; exact le_mul_of_one_le_right (zero_lt_one.trans hn1).le hn1.le
  exact (hx n).not_gt (hn2.trans_le (mul_le_mul_of_nonneg_right hn3 pos.le))

/-- There is a fixed pair with no rank loss. -/
public theorem Step.loss_small [MarkAPI] [MarkRR]
    (bd : ∃ b, ∀ n : ℚ, ∀ e ∈ marks E (s.J P n),
      (n:ℝ)^2 * s.energy * rankLoss (s.J P n) e (s.L P s.x s.w n) ≤ b)
    (blind : ∀ {J}, EStep I J → ∀ e ∈ marks E J,
      ∀ {W W'}, GoodWidthIn I W → GoodWidthIn I W' → S.mm W = S.mm W' →
        rankLoss J e W = rankLoss J e W')
    (factor : ∀ {K D J}, EStep I K → EStep S.u D → EStep I J →
      ∀ (f : MarkPair E K) (g : MarkPair E D) (j : MarkPair E J), f.Factors g j →
      ∀ e, f.Uses e → ∀ {W}, GoodWidthIn I W →
        rankLoss K e W ≤ rankLoss J j.s W + rankLoss J j.t W) :
    ∃ f : MarkPair E (s.K P),
      ∀ e, f.Uses e → rankLoss (s.K P) e (s.raw P s.x s.w) ≤ 0 := by
  obtain ⟨f,hf⟩ := MarkPair.factor E (P.z_good s.i).1 (q := 5) (by norm_num) s.hh.le
  obtain ⟨b,hb⟩ := bd
  refine ⟨f, fun e he => ?_⟩
  apply nonpos_of_mul_nonpos_right _ s.energy_pos
  refine nonpos_of_sq_bound (b := b+b) fun n => ?_
  obtain ⟨g,j,fac⟩ := hf (s.off_good P n).1
  have good := s.good_L P s.x s.w n
  have eq : S.mm (s.raw P s.x s.w) = S.mm (s.L P s.x s.w n) := by
    rw [s.mm_raw, s.mm_L]
  rw [blind (s.step_K P) e he.mem (s.good_raw ..) good eq, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_left
    (factor (s.step_K P) (s.step_D P n) (s.step_J P n) f g j fac e he good)
    (mul_nonneg (sq_nonneg _) s.energy_pos.le)).trans
  rw [mul_add]
  exact add_le_add (hb n j.s j.s_mem) (hb n j.t j.t_mem)

end OAI.NumberTheory.BSD.C13.Amplify
