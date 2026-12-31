module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Evolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs

/-!
# Algebraic renewal estimates

* Operator uncertainty estimate. Algebraic heart of He6.2; use
  resolvents as a convenient way of averaging the translations. We
  prove the estimate directly in operator norm.
* Three-letter game (He5–6). Extracts long central runs via coarse
  window exclusions and the directed central transition. Forces
  concentration inside these runs via contraction intertwining at
  every step, using growth bounds also for games with modifications
  to the final mask of each step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Late

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped RealArith Ultra.Grow

open Set Filter Ultra
open scoped Topology

variable {A : Type} [CStarAlgebra A]

def res (Y : A) (t : ℝ) : A := Ring.inverse (1 - t • Y)

lemma res_sq_aux {Y : A} (hy : star Y = -Y) {t : ℝ} (h : IsUnit (1 - t • Y)) :
    let R := res Y t
    star R * R + star R * R = R + star R := by
  intro R
  let a := 1 - t • Y
  have ha : star a + a = 1 + 1 := by
    unfold a
    rw [star_sub, star_one, star_smul, hy, star_trivial, smul_neg]
    abel
  have hr : a * R = 1 := Ring.mul_inverse_cancel _ h
  calc
    _ = star R * (1 + 1) * R := by rw [mul_add, mul_one, add_mul]
    _ = R + star R := by
      rw [← ha, mul_add, add_mul, ← star_mul, hr, star_one, one_mul, mul_assoc, hr, mul_one]

lemma norm_square {x y : A} (h : star x * x + star x * x = y + star y) :
    ‖x‖ * ‖x‖ ≤ ‖y‖ := by
  have ht := norm_add_le y (star y)
  rw [← h, ← two_smul ℂ, norm_smul, CStarRing.norm_star_mul_self, norm_star,
    Complex.norm_ofNat] at ht
  linarith only [ht]

lemma res_norm_aux {Y : A} (hy : star Y = -Y) {t : ℝ} (h : IsUnit (1 - t • Y)) :
    ‖res Y t‖ ≤ 1 := by
  have hs := norm_square (res_sq_aux hy h)
  linarith only [sq_nonneg (‖res Y t‖ - 1), hs]

lemma res_unit {Y : A} (hy : star Y = -Y) (t : ℝ) : IsUnit (1 - t • Y) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| * ‖Y‖)
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  let d := t / n
  have hd : ‖d • Y‖ < 1 := by
    rwa [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn₀, div_mul_eq_mul_div,
      div_lt_one hn₀]
  have hall (i : ℕ) : IsUnit (1 - (i * d) • Y) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ : ‖res Y (i * d) * (d • Y)‖ < 1 :=
        (norm_mul_le ..).trans_lt
          ((mul_le_of_le_one_left (norm_nonneg _) (res_norm_aux hy ih)).trans_lt hd)
      have hm := ih.mul (isUnit_one_sub_of_norm_lt_one h₁)
      have hr : (1 - (i * d) • Y) * res Y (i * d) = 1 := Ring.mul_inverse_cancel _ ih
      rw [mul_sub, mul_one, ← mul_assoc, hr, one_mul] at hm
      rwa [Nat.cast_succ, add_mul, one_mul, add_smul, ← sub_sub]
  simpa only [d, mul_div_cancel₀ _ hn₀.ne'] using hall n

lemma res_norm {Y : A} (hy : star Y = -Y) (t : ℝ) : ‖res Y t‖ ≤ 1 :=
  res_norm_aux hy (res_unit hy t)

lemma res_left {Y : A} (hy : star Y = -Y) (t : ℝ) :
    (1 - t • Y) * res Y t = 1 :=
  Ring.mul_inverse_cancel _ (res_unit hy t)

lemma res_right {Y : A} (hy : star Y = -Y) (t : ℝ) :
    res Y t * (1 - t • Y) = 1 :=
  Ring.inverse_mul_cancel _ (res_unit hy t)

lemma res_eq {Y : A} (hy : star Y = -Y) (t : ℝ) :
    res Y t = 1 + t • (Y * res Y t) := by
  rw [← sub_eq_iff_eq_add, ← smul_mul_assoc]
  simpa only [sub_mul, one_mul] using res_left hy t

lemma res_deriv {Y : A} (hy : star Y = -Y) (t : ℝ) :
    HasDerivAt (res Y) (res Y t * Y * res Y t) t := by
  have hd : HasDerivAt (fun t : ℝ => 1 - t • Y) (-Y) t := by
    simpa using ((hasDerivAt_id' t).smul_const Y).const_sub 1
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (res_unit hy t).unit
  rw [← Ring.inverse_unit, IsUnit.unit_spec] at h
  have hi := h.comp_hasDerivAt t hd
  simpa only [map_neg, neg_apply, neg_neg,
    ContinuousLinearMap.mulLeftRight_apply] using! hi

lemma res_primitive {Y : A} (hy : star Y = -Y) (t : ℝ) :
    HasDerivAt (fun s => s • res Y s) (res Y t * res Y t) t := by
  have h := (hasDerivAt_id' t).smul (res_deriv hy t)
  rw [one_smul] at h
  have he : res Y t * res Y t = t • (res Y t * Y * res Y t) + res Y t := by
    nth_rw 2 [res_eq hy]
    rw [mul_add, mul_one, mul_smul_comm, mul_assoc, add_comm]
  rwa [he]

lemma res_comm {Y : A} (hy : star Y = -Y) (Z : A) (t : ℝ) :
    Z * res Y t - res Y t * Z = t • (res Y t * (Z * Y - Y * Z) * res Y t) := by
  let R := res Y t
  let a := 1 - t • Y
  have h₁ : R * a = 1 := res_right hy t
  have h₂ : a * R = 1 := res_left hy t
  have h₃ : a * Z - Z * a = t • (Z * Y - Y * Z) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  calc
    _ = R * (a * Z - Z * a) * R := by
      rw [mul_sub, sub_mul, ← mul_assoc, h₁, one_mul, mul_assoc, mul_assoc, h₂, mul_one]
    _ = _ := by rw [h₃, mul_smul_comm, smul_mul_assoc]

attribute [irreducible] res

/-- Frequency dominates the cost budget. -/
structure Scale where
  b : Budget
  k : Hy ℝ
  one : Ev (1 ≤ k)
  large : 1 ≺[b] k

variable {s : Scale}

lemma Scale.pos (s : Scale) : Ev (0 < s.k) :=
  s.one.mono fun h => zero_lt_one.trans_le h

lemma Scale.mono (s : Scale) {a d : ℝ} (h : a ≤ d) : s.k ^ a ≲[s.b] s.k ^ d := by
  have le : Ev (s.k ^ a ≤ s.k ^ d) := s.one.mono fun hk =>
    Real.rpow_le_rpow_of_exponent_le hk h
  ugrow [s.pos, le]

lemma Scale.strict (s : Scale) {a d : ℝ} (h : a < d) : s.k ^ a ≺[s.b] s.k ^ d := by
  intro he
  have hu : s.k ^ (d - a) ≲[s.b] 1 := by ugrow [s.pos, he]
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (d - a))
  replace hn := (div_lt_iff₀' (sub_pos.mpr h)).mp hn
  have hm := hu.pow n
  simp only [one_pow] at hm
  refine s.large (Budget.Bound.trans (.of_le (s.pos.mono le_of_lt) ?_) hm)
  refine s.one.mono fun hk => ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact Real.self_le_rpow_of_one_le hk hn.le

def Size (s : Scale) {E : Type} [SeminormedAddCommGroup E] (x : Hy E) (a : ℝ) : Prop :=
  ‖x‖ ≲[s.b] s.k ^ a

namespace Size
variable {E : Type} [SeminormedAddCommGroup E] {x y : Hy E} {a d : ℝ}

lemma bound (h : Size s x a) : ‖x‖ ≲[s.b] s.k ^ a := h

lemma mono (h : Size s x a) (hle : a ≤ d := by rarith) : Size s x d :=
  h.bound.trans (s.mono hle)

lemma eventually (h : Size s x a) (d : ℝ) (hlt : a < d := by rarith) :
    Ev (‖x‖ ≤ s.k ^ d) := by
  ugrow [h.bound, s.strict hlt, s.pos]

lemma congr (h : Size s x a) (he : Ev (x = y)) : Size s y a :=
  .trans (.of_ev_eq (he.mono fun e => congrArg _ e.symm)) h

lemma of_eq (h : Size s x a) (he : ∀ [UIdx], x = y) : Size s y a :=
  h.congr (.of_forall he)

lemma add (hx : Size s x a) (hy : Size s y a) : Size s (x + y) a :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
    (hx.bound.add hy.bound)

lemma sub (hx : Size s x a) (hy : Size s y a) : Size s (x - y) a :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_sub_le ..)))
    (hx.bound.add hy.bound)

variable {x y : Hy A}

lemma mul (hx : Size s x a) (hy : Size s y d) : Size s (x * y) (a + d) :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_mul_le ..)))
    ((hx.bound.mul hy.bound).trans (.of_ev_eq (s.pos.mono fun h => (Real.rpow_add h ..).symm)))

lemma star (hx : Size s x a) : Size s (star x) a :=
  .trans (.of_ev_eq (.of_forall (norm_star _))) hx

lemma smul {t : Hy ℝ} (hx : Size s x a) (ht : t ≲[s.b] s.k ^ d) :
    Size s (t • x) (d + a) := by
  unfold Size
  simp only [norm_smul, Real.norm_eq_abs]
  ugrow [hx.bound, ht, s.pos]

lemma of_smul {t : Hy ℝ} (hx : Size s (t • x) a) (ht : s.k ^ d ≲[s.b] t) :
    Size s x (a - d) := by
  unfold Size at *
  simp only [norm_smul, Real.norm_eq_abs] at hx
  ugrow [hx, ht, s.pos]

end Size

/-- Hypotheses of the uncertainty estimate. `F` is the forward product up to
the midpoint; concentrated in one observable `X`. Later there will be
a backward test concentrated in the other observable, written here as
`-iY` (so `Y` itself is skew). We have an approximate left parametrix `D`
for the commutator `C` of the observables, on the support of interest.
`B` is a band cutoff. -/
structure Uncertainty (s : Scale) (F X Y C D B : Hy A) : Prop where
  herm : Ev (star X = X)
  skew : Ev (star Y = -Y)
  c_eq : Ev (C = X * Y - Y * X)
  cutoff : Ev (B * F = F)
  growth : Size s F (1/1000)
  conc : Size s (X * F) (-84/100)
  c : Size s C 0
  cb : Size s (C * B) (-9/10)
  by_comm : Size s (B * Y - Y * B) (-9/10)
  d : Size s D (104/100)
  dx : Size s (D * X - X * D) (7/100)
  dy : Size s (D * Y - Y * D) (7/100)
  param : Size s (F - D * C * F) (-8/10)
  ny : Size s (D * C * Y - Y * (D * C)) (-9/10)

namespace Uncertainty
variable {F X Y C D B : Hy A} (h : Uncertainty s F X Y C D B)
include h

lemma size_res (t : Hy ℝ) : Size s (res Y t) 0 := by
  unfold Size
  simp only [Real.rpow_zero]
  exact .of_le (.of_forall (norm_nonneg _)) (h.skew.mono fun hy => res_norm hy _)

lemma size_comm {t : Hy ℝ} (ht : t ≲[s.b] s.k ^ (34/100 : ℝ))
    {Z : Hy A} {a : ℝ} (hz : Size s (Z * Y - Y * Z) a) :
    Size s (Z * res Y t - res Y t * Z) (a + 34/100) :=
  let hr := h.size_res t
  (((hr.mul hz).mul hr).smul ht).mono.congr (h.skew.mono fun hy => (res_comm hy ..).symm)

lemma main_term (t : Hy ℝ) :
    Size s (star F * D * (X * res Y t - res Y t * X) * F) (21/100) := by
  have hr := h.size_res t
  have hX : Size s (star F * X) (-84/100) :=
    h.conc.star.congr (h.herm.mono fun hx => by rw [star_mul, hx])
  have hdx : Size s (star F * D * X) (20/100) := by
    refine Size.of_eq (.add (hX.mul h.d).mono (h.growth.star.mul h.dx).mono) ?_
    intro
    rw [mul_sub, mul_assoc, add_sub_cancel, mul_assoc]
  refine Size.of_eq (.sub ((hdx.mul hr).mul h.growth).mono
    (((h.growth.star.mul h.d).mul hr).mul h.conc).mono) ?_
  intro
  rw [mul_sub, sub_mul]
  simp only [mul_assoc]

/-- High-frequency input makes C small even with a resolvent interposed,
by commuting the input cutoff through the resolvent. -/
lemma through {t : Hy ℝ} (ht : t ≲[s.b] s.k ^ (34/100 : ℝ)) :
    Size s (C * res Y t * F) (-55/100) := by
  refine Size.congr (.sub (((h.cb.mul (h.size_res t)).mul h.growth)).mono
    ((h.c.mul (h.size_comm ht h.by_comm)).mul h.growth).mono) ?_
  refine h.cutoff.mono fun hf => ?_
  rw [mul_sub, sub_mul]
  simp only [mul_assoc, hf, sub_sub_cancel]

/-- The expectation of R² is small on F. The main term is from
`D × [X,R] / t`; commuting D through R and then DC through R and
using the parametrix leaves three errors, each small. -/
lemma square_small (t : Hy ℝ)
    (hl : s.k ^ (27/100 : ℝ) ≲[s.b] t) (ht : t ≲[s.b] s.k ^ (34/100 : ℝ)) :
    Size s (star F * (res Y t * res Y t) * F) (-6/100) := by
  let R : Hy A := res Y t
  have hr : Size s R 0 := h.size_res _
  have first : Size s (star F * D * (R * C * R) * F) (-6/100) := by
    refine (Size.of_smul ((h.main_term t).congr ?_) hl).mono
    filter_upwards [h.skew, h.c_eq] with i hy hc
    rw [res_comm hy, hc, mul_smul_comm, smul_mul_assoc]
  -- F* D R C R F = F* R D C R F + F* [D,R] C R F.
  have throughD : Size s (star F * R * (D * C) * R * F) (-6/100) := by
    refine Size.of_eq (.sub first
      ((h.growth.star.mul (h.size_comm ht h.dy)).mul (h.through ht)).mono) ?_
    intro
    dsimp [R]
    rw [mul_sub, sub_mul]
    simp only [mul_assoc, sub_sub_cancel]
  have throughN : Size s (star F * R * R * (D * C) * F) (-6/100) := by
    refine Size.of_eq (.sub throughD
      (((h.growth.star.mul hr).mul (h.size_comm ht h.ny)).mul h.growth).mono) ?_
    intro
    dsimp [R]
    rw [mul_sub, sub_mul]
    simp only [mul_assoc, sub_sub_cancel]
  refine Size.of_eq (.add throughN (((h.growth.star.mul hr).mul hr).mul h.param).mono) ?_
  intro
  dsimp [R]
  rw [mul_sub]
  simp only [mul_assoc, add_sub_cancel]

/-- Thus the expectation of R is small too, by taking a primitive. -/
lemma mean_small :
    Size s (star F * res Y (s.k ^ (34/100 : ℝ)) * F) (-5/100) := by
  let a : Hy ℝ := s.k ^ (27/100 : ℝ)
  let b : Hy ℝ := s.k ^ (34/100 : ℝ)
  let f : Hy (ℝ → A) := fun t => star F * (t • res Y t) * F
  have hd : Ev (∀ t ∈ Ico a b, ‖star F * (res Y t * res Y t) * F‖ ≤ s.k ^ (-5/100 : ℝ)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hl : Ev (s.k ^ (27/100 : ℝ) ≤ t) := ht.mono fun h => h.1
    have hu : Ev (t ≤ s.k ^ (34/100 : ℝ)) := ht.mono fun h => h.2.le
    exact (h.square_small t (by ugrow [s.pos, hl]) (by ugrow [s.pos, hl, hu])).eventually _
  have hm : Ev (‖f b - f a‖ ≤ s.k ^ (-5/100 : ℝ) * (b - a)) := by
    filter_upwards [h.skew, hd, s.one] with i hy hd hk
    refine norm_image_sub_le_of_norm_deriv_le_segment' (fun t _ => ?_) hd b
      (right_mem_Icc.mpr (Real.rpow_le_rpow_of_exponent_le hk (by rarith)))
    exact (((res_primitive hy t).const_mul _).mul_const _).hasDerivWithinAt
  have hdiff : Size s (f b - f a) (29/100) := by
    unfold Size
    dsimp only [a, b] at hm ⊢
    ugrow [hm, s.one]
  have ha : a ≲[s.b] s.k ^ (27/100 : ℝ) := .rfl
  have hf : Size s (f a) (29/100) :=
    ((h.growth.star.mul ((h.size_res a).smul ha)).mul h.growth).mono
  have hb : s.k ^ (34/100 : ℝ) ≲[s.b] b := .rfl
  refine (Size.of_smul ((hdiff.add hf).of_eq ?_) hb).mono
  intro
  rw [sub_add_cancel]
  unfold f
  rw [mul_smul_comm, smul_mul_assoc]

lemma small :
    Size s (res Y (s.k ^ (34/100 : ℝ)) * F) (-25/1000) := by
  let b : Hy ℝ := s.k ^ (34/100 : ℝ)
  let R : Hy A := res Y b
  have hm : Size s (star F * R * F) (-5/100) := h.mean_small
  have hid : Ev (‖R * F‖ * ‖R * F‖ ≤ ‖star F * R * F‖) := by
    refine h.skew.mono fun hy => norm_square ?_
    rw [star_mul, star_mul, star_mul, star_star]
    have e : star R * R + star R * R = R + star R :=
      res_sq_aux hy (res_unit hy _)
    calc
      _ = star F * (star R * R + star R * R) * F := by
        rw [mul_add, add_mul]
        simp only [mul_assoc]
      _ = _ := by rw [e, mul_add, add_mul, ← mul_assoc]
  change Size s (R * F) _
  unfold Size
  ugrow [hid, s.pos, hm.bound]

theorem dispersion {G : Hy A} (hg : Size s G (1/1000))
    (hc : Size s (G * Y) (-84/100)) : Size s (G * F) (-2/100) := by
  let b : Hy ℝ := s.k ^ (34/100 : ℝ)
  have hb : b ≲[s.b] s.k ^ (34/100 : ℝ) := .rfl
  refine Size.congr (.sub (hg.mul h.small).mono ((hc.mul h.small).smul hb).mono)
    (h.skew.mono fun hy => ?_)
  nth_rw 1 [res_eq hy]
  rw [add_mul, one_mul, smul_mul_assoc, mul_add, mul_smul_comm]
  simp only [mul_assoc, b, add_sub_cancel_right]

end Uncertainty

/-! ## Three letters -/

set_option backward.isDefEq.respectTransparency.types false in
inductive Letter
  | out
  | plus
  | minus
  deriving DecidableEq, Inhabited, Fintype

open Letter

/-- Coarse itinerary restriction tested on a window of length m+2. -/
structure Window (m : ℕ) (w : ℕ → Letter) : Prop where
  center : ∃ i, i < m+2 ∧ w i ≠ out
  enter : w 0 = plus → w 1 ≠ out
  exit : w (m+1) = minus → w m ≠ out

lemma Window.congr {m : ℕ} {w v : ℕ → Letter} (h : Window m w)
    (he : ∀ i < m+2, w i = v i) : Window m v where
  center := by
    obtain ⟨i, hi, hc⟩ := h.center
    exact ⟨i, hi, (he i hi).symm ▸ hc⟩
  enter := by rw [← he 0 (by omega), ← he 1 (by omega)]; exact h.enter
  exit := by rw [← he _ (by omega), ← he _ (by omega)]; exact h.exit

lemma long_run {m n : ℕ} {w : ℕ → Letter} (hn : 100 * (m+2) ≤ n)
    (windows : ∀ i, i+(m+2) ≤ n → Window m (fun j => w (i+j)))
    (adjacent : ∀ i, i+2 ≤ n → w i = plus → w (i+1) ≠ minus) :
    ∃ l r, r ≤ n ∧ 3*l + n ≤ 3*r ∧ ∀ i, l ≤ i → i < r → w i ≠ out := by
  obtain ⟨k, hk, hc⟩ := (windows (n/2) (by omega)).center
  set j := n/2 + k
  change w j ≠ out at hc
  cases h : w j
  · exact (hc h).elim
  · refine ⟨j, n-m-1, by omega, by omega, fun i hi hi' => ?_⟩
    suffices w i = plus by rw [this]; decide
    induction i, hi using Nat.le_induction with
    | base => exact h
    | succ i _ ih =>
      have p := ih (by omega)
      have q : w (i+1) ≠ out := (windows i (by omega)).enter p
      have r := adjacent i (by omega) p
      cases hi : w (i+1)
      · exact (q hi).elim
      · rfl
      · exact (r hi).elim
  · refine ⟨m, j+1, by omega, by omega, fun i hi hi' => ?_⟩
    suffices w i = minus by rw [this]; decide
    have ij : i ≤ j := by omega
    clear hi'
    induction ij using Nat.decreasingInduction with
    | self => exact h
    | of_succ i ij ih =>
      have p := ih (by omega)
      have q := (windows (i-m) (by omega)).exit
      rw [← add_assoc, Nat.sub_add_cancel hi] at q
      cases hi : w i
      · exact (q p hi).elim
      · exact (adjacent i (by omega) hi p).elim
      · rfl

/-! ## Operator game -/

open Micro

/-- Numerical parameters for the finite game. -/
def growth (k : ℝ) := k ^ (1/1000 : ℝ)
def forbidden (k : ℝ) := k ^ (-9/100 : ℝ)
def cost (k : ℝ) := k ^ (-88/100 : ℝ)
def narrow (k : ℝ) := k ^ (-84/100 : ℝ)
def target (k : ℝ) := k ^ (-1/100 : ℝ)

/-- Envelope for the two concentration inductions. -/
def width (k δ : ℝ) (l : ℕ) :=
  growth k ^ 3 * (2*δ)^l + 2 * (growth k * cost k * growth k)

structure Margins (n m : ℕ) (k δ : ℝ) : Prop where
  room : 100 * (m+2) ≤ n
  nonneg : 0 ≤ k
  contract : 0 ≤ δ ∧ 2*δ ≤ 1/2
  narrow : ∀ l, n ≤ 10*l → width k δ l ≤ narrow k
  forbidden : growth k * forbidden k * growth k ≤ target k

variable {n m : ℕ} {k δ : ℝ}

lemma Margins.zero (h : Margins n m k δ) : growth k * growth k * growth k ≤ width k δ 0 := by
  have := h.nonneg
  unfold width
  rw [pow_zero, mul_one, pow_succ, pow_succ, pow_one]
  refine le_add_of_nonneg_right ?_
  unfold growth cost
  positivity

lemma Margins.step (h : Margins n m k δ) (l : ℕ) :
    growth k * cost k * growth k + |δ| * (width k δ l + width k δ l)
      ≤ width k δ (l+1) := by
  unfold width
  rw [abs_of_nonneg h.contract.1, pow_succ _ l]
  have he : 0 ≤ growth k * cost k * growth k := by
    have := h.nonneg
    unfold growth cost
    positivity
  linarith only [mul_le_mul_of_nonneg_right h.contract.2 he]

abbrev Word := ℕ → Letter

variable {I : Type}

def play (T : ℕ → Letter → Op I I) (s : Word) : ℕ → ℕ → Op I I :=
  chain fun i => T i (s i)

abbrev Link := Fin 2 × Fin 2

def extra (T : ℕ → Letter → Op I I) (S : Link → Op I I)
    (s : Word) (a : ℕ → Link) : ℕ → ℕ → Op I I :=
  chain fun i => S (a i) * T i (s i)

def total (T : ℕ → Letter → Op I I) (i : ℕ) : Op I I :=
  T i out + T i plus + T i minus

/-- Growth for arbitrary words, also allowing insertion of extra masks after each step;
forbidden substrings; intertwining with observables on central letters;
uncertainty principle (last field). -/
@[mk_iff]
structure Arena (w : Wt I) (n m : ℕ) (k δ : ℝ)
    (T : ℕ → Letter → Op I I) (P Q : Fin 2 → Op I I)
    (L R : Link → Op I I) : Prop where
  plain (s : Word) (i j : ℕ) (h : i ≤ j) (hj : j ≤ n) :
    Bd w w (play T s i j) (growth k)
  left (s a i j) (h : i ≤ j) (hj : j ≤ n) : Bd w w (extra T L s a i j) (growth k)
  right (s a i j) (h : i ≤ j) (hj : j ≤ n) : Bd w w (extra T R s a i j) (growth k)
  p (a) : Bd w w (P a) (growth k)
  q (a) : Bd w w (Q a) (growth k)
  window (s : Word) (i : ℕ) (hi : i+(m+2) ≤ n)
      (bad : ¬ Window m (fun j => s (i+j))) :
    Bd w w (play T s i (i+(m+2))) (forbidden k)
  pair (i : ℕ) (hi : i+2 ≤ n) : Bd w w (T (i+1) minus * T i plus) (forbidden k)
  forward (i : ℕ) (hi : i < n) (e : Letter) (he : e ≠ out) (a) :
    Bd w w (P a * T i e - δ • ∑ b, L (a,b) * T i e * P b) (cost k)
  backward (i : ℕ) (hi : i < n) (e : Letter) (he : e ≠ out) (a) :
    Bd w w (T i e * Q a - δ • ∑ b, Q b * R (a,b) * T i e) (cost k)
  cross (i : ℕ) (hi : i < n) (e : Letter) (he : e ≠ out) (F G H : Op I I)
      (hf : Bd w w F (growth k)) (hg : Bd w w G (growth k)) (hh : Bd w w H (growth k))
      (end_step : F = T i e * H)
      (hp : Bd w w (P 0 * F) (narrow k)) (hq : Bd w w (G * Q 0) (narrow k)) :
    Bd w w (G * F) (target k)

variable {w : Wt I} {T : ℕ → Letter → Op I I} {P Q : Fin 2 → Op I I}
  {L R : Link → Op I I} {word : Word}

/-- Induction step for concentration. -/
lemma advance (mrg : Margins n m k δ) {i : ℕ}
    {A B V : Op I I} {U : Fin 2 → Op I I}
    (ha : Bd w w A (growth k)) (hb : Bd w w B (growth k))
    (h : Bd w w (V - δ • ∑ j, U j) (cost k))
    (ih : ∀ j, Bd w w (A * U j * B) (width k δ i)) :
    Bd w w (A * V * B) (width k δ (i+1)) := by
  have he : Bd w w (A * (V - δ • ∑ j, U j) * B) _ := (ha.comp h).comp hb
  rw [Fin.sum_univ_two, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    mul_add, add_mul] at he
  have hi := he.add (((ih 0).add (ih 1)).rsmul δ)
  rw [sub_add_cancel] at hi
  exact hi.mono (mrg.step i)

lemma extra_update_left {i r : ℕ} (hi : i < r) (a : ℕ → Link) (v : Link) :
    extra T L word (Function.update a i v) i r =
      extra T L word a (i+1) r * (L v * T i (word i)) := by
  unfold extra
  rw [chain_cons _ hi]
  simp only [Function.update_self]
  change (_ : Op I I) * (_ : Op I I) = _
  congr 1
  apply chain_congr
  intro j hj _
  rw [Function.update_of_ne (by omega : j ≠ i)]

lemma extra_update_right {l i : ℕ} (hi : l ≤ i) (a : ℕ → Link) (v : Link) :
    extra T L word (Function.update a i v) l (i+1) =
      L v * T i (word i) * extra T L word a l i := by
  unfold extra
  rw [chain_succ _ hi]
  simp only [Function.update_self]
  change (_ : Op I I) * (_ : Op I I) = _
  congr 1
  apply chain_congr
  intro j _ hj
  rw [Function.update_of_ne (by omega : j ≠ i)]

lemma extra_self (i : ℕ) (a : ℕ → Link) : extra T L word a i i = 1 := chain_self _ _

lemma play_succ {i j : ℕ} (h : i ≤ j) :
    play T word i (j+1) = T j (word j) * play T word i j :=
  chain_succ _ h

lemma play_cons {i j : ℕ} (h : i < j) :
    play T word i j = play T word (i+1) j * T i (word i) :=
  chain_cons _ h

lemma play_cut {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    play T word i k = play T word j k * play T word i j :=
  chain_cut _ h h'

namespace Arena
variable (h : Arena w n m k δ T P Q L R) (mrg : Margins n m k δ)
include h mrg

lemma focus {l r : ℕ} (hl : l ≤ r) (hr : r ≤ n)
    (center : ∀ i, l ≤ i → i < r → word i ≠ out)
    (len : n ≤ 10*(r-l)) : Bd w w (P 0 * play T word 0 r) (narrow k) := by
  suffices aux : ∀ i, l ≤ i → i ≤ r → ∀ a u,
      Bd w w (extra T L word a i r * P u * play T word 0 i) (width k δ (i-l)) by
    have ha := aux r hl le_rfl (fun _ => (0,0)) 0
    rw [extra_self, one_mul] at ha
    exact ha.mono (mrg.narrow _ len)
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _ a u
    rw [Nat.sub_self]
    exact (((h.left _ _ _ _ hl hr).comp (h.p u)).comp
      (h.plain _ _ _ (Nat.zero_le _) (hl.trans hr))).mono mrg.zero
  | succ i hi ih =>
    intro hir a u
    rw [Nat.succ_sub hi, play_succ (Nat.zero_le i), mul_assoc, ← mul_assoc (P u), ← mul_assoc]
    refine advance mrg (h.left _ _ _ _ hir hr)
      (h.plain _ _ _ (Nat.zero_le i) (by omega))
      (h.forward i (by omega) _ (center _ hi hir) u) ?_
    intro v
    have hh := ih (by omega) (Function.update a i (u,v)) v
    rwa [extra_update_left hir, mul_assoc _ _ (P v)] at hh

lemma focus_right {l r : ℕ} (hl : l ≤ r) (hr : r ≤ n)
    (center : ∀ i, l ≤ i → i < r → word i ≠ out)
    (len : n ≤ 10*(r-l)) : Bd w w (play T word l n * Q 0) (narrow k) := by
  suffices aux : ∀ i, i ≤ r → l ≤ i → ∀ a u,
      Bd w w (play T word i n * Q u * extra T R word a l i) (width k δ (r-i)) by
    have ha := aux l hl le_rfl (fun _ => (0,0)) 0
    rw [extra_self, mul_one] at ha
    exact ha.mono (mrg.narrow _ len)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro _ a u
    rw [Nat.sub_self]
    exact (((h.plain _ _ _ hr le_rfl).comp (h.q u)).comp
      (h.right _ _ _ _ hl hr)).mono mrg.zero
  | of_succ i hi ih =>
    intro hli a u
    have hin : i < n := by omega
    rw [show r-i = (r-(i+1))+1 by omega, play_cons hin, mul_assoc _ _ (Q u)]
    refine advance mrg (h.plain _ _ _ hin le_rfl)
      (h.right _ _ _ _ hli hin.le)
      (h.backward i hin _ (center _ hli hi) u) ?_
    intro v
    have hh := ih (by omega) (Function.update a i (u,v)) v
    rw [extra_update_right hli] at hh
    simpa only [mul_assoc] using hh

lemma word_bound (word : Word) : Bd w w (play T word 0 n) (target k) := by
  by_contra hlarge
  have exclude {i j : ℕ} (hi : i ≤ j) (hj : j ≤ n)
      (small : Bd w w (play T word i j) (forbidden k)) : False := by
    apply hlarge
    rw [play_cut (Nat.zero_le i) (hi.trans hj), play_cut hi hj]
    exact (((h.plain _ _ _ hj le_rfl).comp small).comp
      (h.plain _ _ _ (Nat.zero_le i) (hi.trans hj))).mono mrg.forbidden
  obtain ⟨l,r,hr,len,center⟩ := long_run (w := word) mrg.room
    (fun i hi => by_contra fun bad =>
      exclude (by omega) hi (h.window _ i hi bad))
    (fun i hi hp hm => exclude (by omega : i ≤ i+2) hi (by
      rw [play_succ (by omega), play, chain_one, hp, hm]
      exact h.pair i hi))
  apply hlarge
  have := mrg.room
  let i := (l+r)/2 - 1
  have ic := center i (by unfold i; omega) (by unfold i; omega)
  have hin : i < n := by unfold i; omega
  rw [play_cut (Nat.zero_le _) hin]
  exact h.cross i hin _ ic _ _ _
    (h.plain _ _ _ (Nat.zero_le _) hin)
    (h.plain _ _ _ hin le_rfl)
    (h.plain _ _ _ (Nat.zero_le i) hin.le)
    (play_succ (Nat.zero_le _))
    (h.focus mrg (l := l) (by omega) hin (fun _ a b => center _ a (by omega)) (by omega))
    (h.focus_right mrg (by omega) hr (fun _ a b => center _ (by omega) b) (by omega))

lemma total_bound : Bd w w (chain (total T) 0 n) (3 ^ n * target k) := by
  suffices aux : ∀ i ≤ n, ∀ v,
      Bd w w (play T v i n * chain (total T) 0 i) (3 ^ i * target k) by
    simpa [play, show (LinearMap.id : Op I I) = 1 from rfl] using
      aux n le_rfl (fun _ => out)
  intro i
  induction i with
  | zero =>
    intro _ v
    rw [chain_self, pow_zero, one_mul]
    change Bd w w (_ * (1 : Op I I)) _
    rw [mul_one]
    exact h.word_bound mrg _
  | succ i ih =>
    intro hi v
    have he (e : Letter) :
        Bd w w (play T v (i+1) n * (T i e * chain (total T) 0 i)) (3 ^ i * target k) := by
      have hsame : play T (Function.update v i e) (i+1) n = play T v (i+1) n :=
        chain_congr (fun j hj _ => by rw [Function.update_of_ne (by omega : j ≠ i)])
      have ha := ih (by omega) (Function.update v i e)
      rwa [play_cons hi, hsame, Function.update_self, mul_assoc] at ha
    rw [chain_succ _ (Nat.zero_le i), pow_succ,
      show 3 ^ i * 3 * target k =
        3 ^ i * target k + 3 ^ i * target k + 3 ^ i * target k by ring]
    change Bd w w (_ * ((T i out + T i plus + T i minus) * _)) _
    rw [add_mul, add_mul, mul_add, mul_add]
    exact ((he out).add (he plus)).add (he minus)

end Arena

/-! ## Margins at the logarithmic stopping time -/

def factor (p r : ℝ) := Real.exp (-0.8 * r * p)

structure Duration (s : Scale) (p r : ℝ) (n : Hy ℕ) : Prop where
  period : 1 ≤ p
  rate : 10^12 ≤ r
  long (m : ℕ) : Ev (m ≤ n)
  word_penalty : Ev (3 ^ n ≤ s.k ^ (1/100000 : ℝ))
  decays : Ev (∀ l : ℕ, n ≤ 10*l → (2 * factor p r)^l ≤ s.k ^ (-4 : ℝ))

namespace Duration

variable {p r : ℝ} {n : Hy ℕ} (h : Duration s p r n)
include h

lemma product : 10^12 ≤ r * p :=
  h.rate.trans (le_mul_of_one_le_right (by rarith [h.rate]) h.period)

lemma factor_small : 2 * factor p r ≤ Real.exp (-(r*p)/2) := by
  calc
    _ ≤ Real.exp 1 * factor p r :=
      mul_le_mul_of_nonneg_right
        (by rarith [Real.add_one_le_exp 1])
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [factor, ← Real.exp_add, Real.exp_le_exp]
      linarith only [h.product]

lemma contracts : 0 ≤ factor p r ∧ 2 * factor p r ≤ 1/2 := by
  refine ⟨(Real.exp_pos _).le, h.factor_small.trans ?_⟩
  rw [neg_div, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by rarith [h.product]) (Real.add_one_le_exp _))

lemma margins (m : ℕ) : Ev (Margins n m s.k (factor p r)) := by
  have hbad : Ev (growth s.k * forbidden s.k * growth s.k ≤ target s.k) := by
    unfold growth forbidden target
    ugrow [s.pos, s.large]
  have hw : Ev (growth s.k ^ 3 * s.k ^ (-4 : ℝ) +
      2 * (growth s.k * cost s.k * growth s.k) ≤ narrow s.k) := by
    unfold growth cost narrow
    ugrow [s.pos, s.large]
  filter_upwards [h.long (100*(m+2)), s.pos, hbad, hw, h.decays] with _ hn hk hb hw hd
  refine ⟨hn,hk.le,h.contracts,fun l hl => le_trans ?_ hw,hb⟩
  unfold width
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hd l hl)
    (by unfold growth; positivity)) _

lemma total_cost : Ev (3 ^ n * target s.k ≤ s.k ^ (-1/200 : ℝ)) := by
  unfold target
  ugrow [s.pos, s.large, h.word_penalty,
    show Ev (0 ≤ (3:ℝ) ^ n) from .of_forall (by intro; positivity)]

end Duration

/-! ## Use of the uncertainty lemma in the ℓ² operator gauge -/

abbrev Hil (I : Type) := lp (fun _ : I => ℂ) 2
abbrev Alg (I : Type) := Hil I →L[ℂ] Hil I

variable {x : Arr I} {c : ℝ}

lemma ball_iff (x : Hil I) : Ball 1 x c ↔ ‖x‖ ≤ c := by
  constructor
  · intro h
    refine lp.norm_le_of_forall_sum_le (by norm_num) h.nonneg (fun s => ?_)
    simpa using h.bound s
  · intro h
    refine ⟨(norm_nonneg x).trans h, fun s => le_trans ?_ (pow_le_pow_left₀ (norm_nonneg x) h 2)⟩
    simpa using lp.sum_rpow_le_norm_rpow (by norm_num) x s

lemma mem_hil (hx : Fits 1 x) : Memℓp x 2 := by
  obtain ⟨c,hc⟩ := hx
  apply memℓp_gen' (C := c ^ 2)
  intro s
  simpa using hc.bound s

def Realizes (A : Op I I) (a : Alg I) : Prop := ∀ y : Hil I, A y = a y

lemma exists_realizes {U : Op I I} (hu : Maps 1 1 U) : ∃ a, Realizes U a := by
  have hy (y : Hil I) := (ball_iff y).mpr le_rfl
  let f : Hil I →ₗ[ℂ] Hil I :=
    { toFun := fun y => ⟨U y, mem_hil (hu.ap (hy y).fits)⟩
      map_add' := fun x y => lp.ext (U.map_add x y)
      map_smul' := fun c x => lp.ext (U.map_smul c x) }
  exact ⟨f.mkContinuous _ (fun y => (ball_iff (f y)).mp (hu.self.ap (hy y))), fun _ => rfl⟩

variable {U V : Op I I} {u v : Alg I}

lemma Realizes.iff (h : Realizes U u) : Bd 1 1 U c ↔ ‖u‖ ≤ c := by
  constructor
  · intro hu
    refine u.opNorm_le_bound hu.nonneg (fun y => ?_)
    apply (ball_iff (u y)).mp
    rw [← h y]
    exact hu.ap ((ball_iff y).mpr le_rfl)
  · intro hu
    refine ⟨(norm_nonneg _).trans hu, fun {x r} hx => ?_⟩
    let y : Hil I := ⟨x, mem_hil hx.fits⟩
    change Ball 1 (U y) _
    rw [h y]
    exact (ball_iff (u y)).mpr ((u.le_opNorm y).trans (mul_le_mul hu
      ((ball_iff y).mp hx) (norm_nonneg _) ((norm_nonneg _).trans hu)))

lemma Realizes.mul (h : Realizes U u) (g : Realizes V v) :
    Realizes (U * V) (u * v) := by
  intro x
  change U (V x) = _
  rw [g x]
  exact h _

lemma Realizes.sub (h : Realizes U u) (g : Realizes V v) :
    Realizes (U - V) (u - v) := by
  intro x
  exact congrArg₂ (· - ·) (h x) (g x)

lemma Realizes.unique (h : Realizes U u) (g : Realizes U v) : u = v :=
  ContinuousLinearMap.ext fun x => lp.ext ((h x).symm.trans (g x))

lemma Realizes.neg (h : Realizes U u) : Realizes (-U) (-u) :=
  fun x => congrArg Neg.neg (h x)

lemma Realizes.column [DecidableEq I] (h : Realizes U u) (i j : I) :
    u (lp.single 2 j 1) i = mat U i j := by
  rw [← h, mat]
  have he : ((lp.single 2 j 1 : Hil I) : Arr I) = unit j := by
    funext l
    by_cases hj : j = l
    · subst l
      simp [unit]
    · simp [unit, Ne.symm hj]
  rw [he]

lemma Realizes.adjoint (h : Realizes U u) (g : Realizes V v)
    (eqn : ∀ i j, star (mat U j i) = mat V i j) :
    star u = v := by
  classical
  refine lp.ext_continuousLinearMap (by norm_num) fun j =>
    ContinuousLinearMap.ext fun c => ?_
  change star u (lp.single 2 j c) = v (lp.single 2 j c)
  rw [← show c • (1 : ℂ) = c from mul_one _, lp.single_smul, map_smul, map_smul]
  refine congrArg _ (lp.ext (funext fun i => ?_))
  have hi := ContinuousLinearMap.adjoint_inner_right u (lp.single 2 i 1) (lp.single 2 j 1)
  rw [lp.inner_single_left, lp.inner_single_right, h.column] at hi
  rw [g.column, ← eqn]
  simpa using! hi

def AtCost (s : Scale) (x y : Wt I) (U : Hy (Op I I)) (a : ℝ) :=
  OBd s.b x y U (s.k ^ a)

namespace AtCost
variable {x y z : Wt I} {U V : Hy (Op I I)} {a b : ℝ}

lemma bd (h : AtCost s x y U a) : OBd s.b x y U (s.k ^ a) := h

lemma of_one (h : OBd s.b x y U 1) : AtCost s x y U 0 := by
  unfold AtCost
  simp only [Real.rpow_zero]
  exact h

lemma mono (h : AtCost s x y U a) (he : a ≤ b := by rarith) : AtCost s x y U b :=
  h.bd.trans (s.mono he)

lemma mul (hu : AtCost s y z U a) (hv : AtCost s x y V b) :
    AtCost s x z (U * V) (a + b) :=
  (hu.bd.comp hv.bd).trans (.of_ev_eq (s.pos.mono fun hk => (Real.rpow_add hk ..).symm))

lemma add (hu : AtCost s x y U a) (hv : AtCost s x y V a) :
    AtCost s x y (U + V) a := hu.bd.add hv.bd

lemma sub (hu : AtCost s x y U a) (hv : AtCost s x y V a) :
    AtCost s x y (U - V) a := hu.bd.sub hv.bd

lemma neg (hu : AtCost s x y U a) : AtCost s x y (-U) a := hu.bd.neg

lemma smul (hu : AtCost s x y U a) (c : ℂ) : AtCost s x y (c • U) a :=
  (hu.bd.smul (.const _)).trans (.of_ev_eq (.of_forall (one_mul _)))

lemma congr (hu : AtCost s x y U a) (he : Ev (U = V)) : AtCost s x y V a :=
  hu.bd.congr he

lemma of_eventually (h : Ev (Bd x y U (s.k ^ a))) : AtCost s x y U a :=
  RBd.of_ball h

lemma eventually (h : AtCost s x y U a) (b : ℝ) (lt : a < b := by rarith) :
    Ev (Bd x y U (s.k ^ b)) := by
  obtain ⟨hm, hn⟩ := RBd.iff.mp h.bd
  have he : Ev (bdNorm x y U ≤ s.k ^ b) := by ugrow [s.pos, s.strict lt, hn]
  filter_upwards [hm, he] with i hm he using hm.self.mono he

end AtCost

def Rep (U : Hy (Op I I)) (u : Hy (Alg I)) : Prop := Ev (Realizes U u)

namespace Rep
variable {U V : Hy (Op I I)} {u v : Hy (Alg I)}

lemma mul (hu : Rep U u) (hv : Rep V v) : Rep (U * V) (u * v) := by
  unfold Rep at *
  filter_upwards [hu,hv] with i hu hv using hu.mul hv

lemma sub (hu : Rep U u) (hv : Rep V v) : Rep (U - V) (u - v) := by
  unfold Rep at *
  filter_upwards [hu,hv] with i hu hv using hu.sub hv

lemma eq (hu : Rep U u) (hv : Rep V v) (he : Ev (U = V)) : Ev (u = v) := by
  unfold Rep at *
  filter_upwards [hu,hv,he] with i hu hv he using hu.unique (he.symm ▸ hv)

lemma herm (hu : Rep U u) (he : Ev (∀ i j, star (mat U j i) = mat U i j)) :
    Ev (star u = u) := by
  unfold Rep at *
  filter_upwards [hu,he] with i hu he using hu.adjoint hu he

lemma skew (hu : Rep U u) (he : Ev (∀ i j, star (mat U j i) = -mat U i j)) :
    Ev (star u = -u) := by
  unfold Rep at *
  filter_upwards [hu,he] with i hu he using hu.adjoint hu.neg he

lemma iff (hu : Rep U u) (hw : w = 1) {a : ℝ} : AtCost s w w U a ↔ Size s u a := by
  subst w
  unfold Rep at hu
  constructor
  · rintro ⟨c,hc,hb⟩
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) hb
    filter_upwards [hu, hc] with i hu hc using hu.iff.mp hc
  · intro h
    exact ⟨‖u‖, hu.mono fun hu => hu.iff.mpr le_rfl, h⟩

end Rep

lemma AtCost.rep {U : Hy (Op I I)} {a : ℝ} (hu : AtCost s w w U a) (hw : w = 1) :
    ∃ u : Hy (Alg I), Rep U u := by
  subst w
  exact ev_exists.mp (hu.bd.maps.mono fun hm => exists_realizes hm)

/-- Uncertainty estimate, on ℓ². -/
lemma uncertainty {s : Scale} (w : Wt I) (hw : w = 1)
    (F G X Y C D B : Hy (Op I I))
    (herm : Ev (∀ i j, star (mat X j i) = mat X i j))
    (skew : Ev (∀ i j, star (mat Y j i) = -mat Y i j))
    (c_eq : Ev (C = X * Y - Y * X))
    (cutoff : Ev (B * F = F))
    (f : AtCost s w w F (1/1000))
    (g : AtCost s w w G (1/1000))
    (xf : AtCost s w w (X * F) (-84/100))
    (gy : AtCost s w w (G * Y) (-84/100))
    (x : AtCost s w w X 0)
    (y : AtCost s w w Y 0)
    (b : AtCost s w w B 0)
    (c : AtCost s w w C 0)
    (cb : AtCost s w w (C * B) (-9/10))
    (by_comm : AtCost s w w (B * Y - Y * B) (-9/10))
    (d : AtCost s w w D (104/100))
    (dx : AtCost s w w (D * X - X * D) (7/100))
    (dy : AtCost s w w (D * Y - Y * D) (7/100))
    (param : AtCost s w w (F - D * C * F) (-8/10))
    (ny : AtCost s w w (D * C * Y - Y * (D * C)) (-9/10)) :
    AtCost s w w (G * F) (-2/100) := by
  obtain ⟨F', hf⟩ := f.rep hw
  obtain ⟨G', hg⟩ := g.rep hw
  obtain ⟨X', hx⟩ := x.rep hw
  obtain ⟨Y', hy⟩ := y.rep hw
  obtain ⟨C', hc⟩ := c.rep hw
  obtain ⟨D', hd⟩ := d.rep hw
  obtain ⟨B', hb⟩ := b.rep hw
  have h : Uncertainty s F' X' Y' C' D' B' := {
    herm := hx.herm herm
    skew := hy.skew skew
    c_eq := hc.eq ((hx.mul hy).sub (hy.mul hx)) c_eq
    cutoff := (hb.mul hf).eq hf cutoff
    growth := (hf.iff hw).mp f
    conc := ((hx.mul hf).iff hw).mp xf
    c := (hc.iff hw).mp c
    cb := ((hc.mul hb).iff hw).mp cb
    by_comm := (((hb.mul hy).sub (hy.mul hb)).iff hw).mp by_comm
    d := (hd.iff hw).mp d
    dx := (((hd.mul hx).sub (hx.mul hd)).iff hw).mp dx
    dy := (((hd.mul hy).sub (hy.mul hd)).iff hw).mp dy
    param := ((hf.sub ((hd.mul hc).mul hf)).iff hw).mp param
    ny := ((((hd.mul hc).mul hy).sub (hy.mul (hd.mul hc))).iff hw).mp ny
  }
  exact ((hg.mul hf).iff hw).mpr
    (h.dispersion ((hg.iff hw).mp g) (((hg.mul hy).iff hw).mp gy))

/-! ## Helpers to apply the game -/

lemma Duration.close {p r : ℝ} {n : Hy ℕ} (h : Duration s p r n)
    (m : ℕ) (T : Hy (ℕ → Letter → Op I I))
    (P Q : Hy (Fin 2 → Op I I)) (L R : Hy (Link → Op I I))
    (U : Hy (Op I I))
    (sum : Ev (∀ i < n, total T i = U))
    (arena : Ev (Arena w n m s.k (factor p r) T P Q L R)) :
    Ev (Bd w w (U ^ n) (s.k ^ (-1/200 : ℝ))) := by
  filter_upwards [sum, arena, h.margins m, h.total_cost] with i hs ha hm hc
  have he : chain (total T) 0 n = U ^ n :=
    (chain_congr (fun j _ hj => hs j hj)).trans (by rw [chain_const, Nat.sub_zero])
  rw [← he]
  exact (ha.total_bound hm).mono hc

lemma ev_fin {J : Type} [Finite J] {p : Hy (J → Prop)} :
    Ev (∀ j, p j) ↔ ∀ j : J, Ev (p j) := eventually_all

lemma const_fin {J : Type} [Finite J] (x : Hy J) : ∃ y : J, Ev (x = y) := by
  by_contra! h
  obtain ⟨i,hi⟩ := (ev_fin.mpr (fun y => ev_not.mpr (h y))).exists
  exact hi x rfl

lemma std_bad (v : Hy Word) (h : Ev (¬ Window m v)) :
    ∃ v' : Word, ¬ Window m v' ∧ ∀ j : ℕ, Ev (v j = v' j) := by
  choose v' he using fun j : ℕ => const_fin (J := Letter) (v j)
  refine ⟨v', fun hw => ?_, he⟩
  have hall : Ev (∀ j : Fin (m+2), v j = v' j) := ev_fin.mpr (fun j => he j)
  obtain ⟨i,hi,he⟩ := (h.and hall).exists
  exact hi (hw.congr (fun j hj => (he ⟨j,hj⟩).symm))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Late
