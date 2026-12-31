module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Erf
public import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Independence on the belt

ADS, parts "Separation of vertical motions" and
"Localized tests with vanishing moments". Here `carry v` is the operator
K there (`v` is *signed*). We need no support control beyond compactness
in Y, hence no analyticity argument.

Given:
* `v` a combination of error functions tending to a **nonzero** constant;
* limiting instantaneous azimuthal read vector
  `source w Q = Qᵀ *ᵥ Φ` where the components of `Φ` are error
  functions of distinct widths;
* `[Q; QC]` of full column rank, `C` the limit scaled generator.

Main result `source_free` (+ `recurrence_hit` for its use)
implements the separation step in the formal transpose.
Let `p` be the limit annihilating polynomial (monic of degree `n+2` with
nonzero constant term); apply `p(K*)` to the probe. In the recurrence,
we annihilate the potentially unbounded term by Cayley–Hamilton. We choose the compactly supported probe dual
to powers `K^n` and `K^(n+1)` on these error functions, killing all lower
powers, to leave just a prescribed output vector. Rank is used in `two_spots`.
We can freely prescribe moments even after `p(K*)`.

Heart: `separate_wave`. The moments test `p(K)` applied to monomials.
After differentiating once, these and the powers of K on error functions all
sit at *distinct* asymptotic orders `exp (a Y²) Y^l` at positive infinity.
Use a lightweight symbol calculus `Symbol n f c`: f smooth,
f/Y^n tends to c, and higher derivatives divided by Y^n tend to zero.
To treat exponentially small tails conjugate by the exponential.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators ContDiff Real Topology

variable {n : ℕ} {v f g : ℝ → ℝ} {a b c : ℝ}

namespace Tail

def Limit (n : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun y => f y / y ^ n) atTop (𝓝 c)

theorem Limit.add (hf : Limit n f a) (hg : Limit n g b) :
    Limit n (f + g) (a + b) := by
  simp only [Limit, Pi.add_apply, add_div]
  exact Tendsto.add hf hg

theorem Limit.scale (hf : Limit n f a) (b : ℝ) :
    Limit n (fun y => b * f y) (b * a) := by
  simp only [Limit, mul_div_assoc]
  exact Tendsto.const_mul b hf

theorem Limit.mul {m : ℕ} (hf : Limit n f a) (hg : Limit m g b) :
    Limit (n + m) (f * g) (a * b) := by
  simp only [Limit, pow_add, Pi.mul_apply, ← div_mul_div_comm]
  exact Tendsto.mul hf hg

theorem Limit.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Limit n (f i) (a i)) :
    Limit n (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, a i) := by
  simp only [Limit, Finset.sum_div]
  exact tendsto_finsetSum s h

theorem Limit.raise (hf : Limit n f a) {m : ℕ} (h : n < m) : Limit m f 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
  have := Tendsto.mul hf (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop
      (show k ≠ 0 from by rintro rfl; exact Nat.lt_irrefl _ h)))
  simpa only [Limit, pow_add, Function.comp_def, div_eq_mul_inv,
    mul_inv, ← mul_assoc, mul_zero] using this

theorem limit_zero : Limit n 0 0 := by
  simp only [Limit, Pi.zero_apply, zero_div]; exact tendsto_const_nhds

theorem limit_degree_zero : Limit 0 f c ↔ Tendsto f atTop (𝓝 c) := by
  simp only [Limit, pow_zero, div_one]

structure Symbol (n : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  lead : Limit n f c
  higher : ∀ k : ℕ, k ≠ 0 → Limit n (iteratedDeriv k f) 0

theorem Symbol.exists_limit (hf : Symbol n f a) (k : ℕ) :
    ∃ b, Limit n (iteratedDeriv k f) b := by
  cases k with
  | zero => rw [iteratedDeriv_zero]; exact ⟨a, hf.lead⟩
  | succ k => exact ⟨0, hf.higher _ k.succ_ne_zero⟩

theorem Symbol.raise (hf : Symbol n f a) {m : ℕ} (h : n < m) : Symbol m f 0 :=
  ⟨hf.smooth, hf.lead.raise h, fun k hk => (hf.higher k hk).raise h⟩

theorem Symbol.deriv (hf : Symbol n f a) : Symbol n (deriv f) 0 :=
  { smooth := (contDiff_infty_iff_deriv.mp hf.smooth).2
    lead := iteratedDeriv_one (f := f) ▸ hf.higher 1 one_ne_zero
    higher k _ := by rw [← iteratedDeriv_succ']; exact hf.higher _ k.succ_ne_zero }

theorem symbol_of_deriv (hf : Differentiable ℝ f) (h : Limit n f a)
    (hd : Symbol n (deriv f) 0) : Symbol n f a := by
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨hf, hd.smooth⟩, h, ?_⟩
  rintro (_|_|k) hk
  · cases hk rfl
  · rw [iteratedDeriv_one]; exact hd.lead
  · rw [iteratedDeriv_succ']; exact hd.higher _ k.succ_ne_zero

private theorem Symbol.at' (hf : Symbol n f a) (k : ℕ) (x : ℝ) :
    ContDiffAt ℝ k f x :=
  (hf.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

theorem Symbol.add (hf : Symbol n f a) (hg : Symbol n g b) :
    Symbol n (f + g) (a + b) := by
  refine ⟨hf.smooth.add hg.smooth, hf.lead.add hg.lead, fun k hk => ?_⟩
  rw [show iteratedDeriv k (f + g) = _ + _ from funext fun x =>
    iteratedDeriv_add (hf.at' k x) (hg.at' k x)]
  exact (add_zero (0 : ℝ)) ▸ (hf.higher k hk).add (hg.higher k hk)

theorem Symbol.mul {m : ℕ} (hf : Symbol n f a) (hg : Symbol m g b) :
    Symbol (n + m) (f * g) (a * b) := by
  refine ⟨hf.smooth.mul hg.smooth, hf.lead.mul hg.lead, fun k hk => ?_⟩
  rw [show iteratedDeriv k (f * g) = _ from
    funext fun x => iteratedDeriv_mul (hf.at' k x) (hg.at' k x)]
  conv_rhs => rw [← Finset.sum_const_zero (s := Finset.range (k + 1))]
  apply Limit.sum
  intro i _
  by_cases hi : i = 0
  · subst i
    rw [iteratedDeriv_zero, Nat.sub_zero]
    simpa only [mul_zero] using! (hf.lead.scale (k.choose 0)).mul (hg.higher k hk)
  obtain ⟨b', h⟩ := hg.exists_limit (k - i)
  simpa only [mul_zero, zero_mul] using! ((hf.higher i hi).scale (k.choose i)).mul h

theorem symbol_const (a : ℝ) : Symbol 0 (fun _ => a) a := by
  refine ⟨contDiff_const, limit_degree_zero.mpr tendsto_const_nhds, fun k hk => ?_⟩
  rw [show iteratedDeriv k (fun _ : ℝ => a) = 0 by
    ext; rw [iteratedDeriv_const, ite_eq_right hk]; rfl]
  exact limit_zero

theorem Symbol.mul_left (hf : Symbol n f a) (hg : Symbol 0 g b) :
    Symbol n (g * f) (b * a) :=
  zero_add n ▸ hg.mul hf

theorem Symbol.scale (hf : Symbol n f a) (b : ℝ) :
    Symbol n (fun y => b * f y) (b * a) :=
  hf.mul_left (symbol_const _)

theorem symbol_Y : Symbol 1 (fun y => y) 1 := by
  apply symbol_of_deriv (f := fun y => y) differentiable_id
  · refine Tendsto.congr' ?_ tendsto_const_nhds
    exact (eventually_gt_atTop (0 : ℝ)).mono fun y hy =>
      by dsimp; rw [pow_one, div_self hy.ne']
  · rw [deriv_id'']
    exact (symbol_const _).raise Nat.zero_lt_one

theorem symbol_pow (n : ℕ) : Symbol n (fun y => y ^ n) 1 := by
  induction n with
  | zero => simp only [pow_zero]; exact symbol_const 1
  | succ n ih =>
    simp only [pow_succ]
    exact (one_mul (1 : ℝ)) ▸ ih.mul symbol_Y

theorem symbol_zero : Symbol n 0 0 := by
  cases n with
  | zero => exact symbol_const 0
  | succ n => exact (symbol_const 0).raise n.succ_pos

theorem Symbol.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Symbol n (f i) (a i)) :
    Symbol n (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact symbol_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

/-- Unwind Gaussian factor of rate `a` (typically negative). -/
def strip (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun y => Real.exp (-a * y ^ 2) * f y

theorem strip_zero (f : ℝ → ℝ) : strip 0 f = f := by
  ext
  simp only [strip, neg_zero, zero_mul, Real.exp_zero, one_mul]

theorem Limit.rate {m : ℕ} (hf : Limit n (strip a f) c) (hab : a < b) :
    Limit m (strip b f) 0 := by
  have h : Limit 0 (strip b f) 0 := by
    apply limit_degree_zero.mpr
    have hg := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
      (n / 2) (b-a) (sub_pos.mpr hab)).comp
        (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide))
    have ht := Tendsto.mul hf hg
    rw [mul_zero] at ht
    apply Tendsto.congr' _ ht
    refine (eventually_gt_atTop (0 : ℝ)).mono fun y hy => ?_
    dsimp only [strip, Function.comp_apply]
    rw [← Real.rpow_natCast_mul hy.le, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      Real.rpow_natCast, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hy.ne'),
      mul_right_comm _ (f y), ← Real.exp_add,
      ← add_mul, show -a + -(b-a) = -b by ring]
  cases m with
  | zero => exact h
  | succ m => exact h.raise m.succ_pos

structure Streak (a : ℝ) (n : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  sym : Symbol n (strip a f) c

theorem Streak.mul (hf : Streak a n f c) (hg : Symbol 0 g b) :
    Streak a n (g * f) (b * c) :=
  ⟨hg.smooth.mul hf.smooth,
    (show g * strip a f = strip a (g * f) from funext fun _ => mul_left_comm ..) ▸
      hf.sym.mul_left hg⟩

theorem Streak.deriv' (hf : Streak a n f c) :
    Streak a (n + 1) (deriv f) (c * (2*a)) := by
  have hd := contDiff_infty_iff_deriv.mp hf.smooth
  have h : strip a (deriv f) =
      strip a f * (fun y => 2*a*y) + deriv (strip a f) := by
    ext y
    have he := (((hasDerivAt_pow 2 y).const_mul (-a)).exp).mul (hd.1 y).hasDerivAt
    rw [Pi.add_apply, Pi.mul_apply, show deriv (strip a f) y = _ from he.deriv]
    simp only [strip, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    ring
  refine ⟨hd.2, ?_⟩
  rw [h]
  simpa only [mul_one, add_zero] using
    (hf.sym.mul (symbol_Y.scale (2*a))).add (hf.sym.deriv.raise (Nat.lt_succ_self n))

theorem Streak.decay (hf : Streak a n f c) (ha : a < 0) (k : ℕ) :
    Limit 0 (iteratedDeriv k f) 0 := by
  induction k generalizing n c f with
  | zero =>
    rw [iteratedDeriv_zero, ← strip_zero f]
    exact hf.sym.lead.rate ha
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih hf.deriv'

theorem Streak.lost (hf : Streak a n f c) (ha : a < 0) :
    Symbol 0 f 0 :=
  ⟨hf.smooth, by simpa only [iteratedDeriv_zero] using hf.decay ha 0,
    fun k _ => hf.decay ha k⟩

def rate (w : ℝ) : ℝ := -(w ^ 2)⁻¹

theorem rate_neg {w : ℝ} (hw : 0 < w) : rate w < 0 :=
  neg_neg_of_pos (inv_pos_of_pos (sq_pos_of_pos hw))

end Tail

open Tail

def wave (w y : ℝ) : ℝ := WGeo.erf (y / w)

theorem wave_smooth (w : ℝ) : ContDiff ℝ ∞ (wave w) :=
  WGeo.contDiff_erf.comp (contDiff_id.div_const w)

theorem wave_tail (w : ℝ) :
    Streak (rate w) 0 (deriv (wave w)) (2 / √π / w) := by
  refine ⟨(contDiff_infty_iff_deriv.mp (wave_smooth w)).2, ?_⟩
  have h : strip (rate w) (deriv (wave w)) = fun _ => 2 / √π / w := by
    ext y
    have hd := (WGeo.hasDerivAt_erf _).comp y ((hasDerivAt_id' y).div_const w)
    rw [strip, show deriv (wave w) y = _ from hd.deriv]
    rw [rate, neg_neg, mul_comm _ (y ^ 2), ← div_eq_mul_inv, div_pow,
      ← mul_assoc, mul_left_comm _ (2 / √π), ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one, ← mul_div_assoc, mul_one]
  rw [h]
  exact symbol_const _

theorem wave_symbol {w : ℝ} (hw : 0 < w) : Symbol 0 (wave w) 1 :=
  symbol_of_deriv
    (contDiff_infty_iff_deriv.mp (wave_smooth w)).1
    (limit_degree_zero.mpr
      (WGeo.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const hw)))
    ((wave_tail w).lost (rate_neg hw))

/-- Apply transport with signed velocity `v`. For the resolvent use minus
the model's meridional velocity. -/
def carry (v f : ℝ → ℝ) : ℝ → ℝ := v * deriv f

def carried (v : ℝ → ℝ) (j : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (carry v)^[j] f

theorem carried_zero (v f : ℝ → ℝ) : carried v 0 f = f :=
  rfl

theorem carried_succ (v f : ℝ → ℝ) (j : ℕ) :
    carried v (j+1) f = v * deriv (carried v j f) :=
  Function.iterate_succ_apply' (carry v) j f

theorem carried_smooth (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (carried v j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [carried_succ]; exact hv.mul (contDiff_infty_iff_deriv.mp ih).2

theorem carried_wave {w : ℝ} (hw : 0 < w) (hv : Symbol 0 v a) (ha : a ≠ 0) (j : ℕ) :
    ∃ c ≠ 0, Streak (rate w) j (deriv (carried v j (wave w))) c := by
  induction j with
  | zero =>
    have h := div_pos (div_pos zero_lt_two (Real.sqrt_pos_of_pos Real.pi_pos)) hw
    exact ⟨_, h.ne', wave_tail _⟩
  | succ j ih =>
    obtain ⟨c, hc, h⟩ := ih
    rw [carried_succ]
    exact ⟨_, mul_ne_zero (mul_ne_zero ha hc) (mul_ne_zero two_ne_zero (rate_neg hw).ne),
      (h.mul hv).deriv'⟩

theorem sum_deriv {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) (b : ι → ℝ) :
    deriv (fun y => ∑ i ∈ s, b i * f i y) =
    fun y => ∑ i ∈ s, b i * deriv (f i) y := by
  ext y
  have hd i hi := (contDiff_infty_iff_deriv.mp (h i hi)).1 y
  rw [deriv_fun_sum (fun i hi => (hd i hi).const_mul (b i))]
  exact Finset.sum_congr rfl fun i hi => deriv_const_mul _ (hd i hi)

theorem carried_power (hv : Symbol 0 v a) (m j : ℕ) :
    Symbol m (deriv (carried v j (fun y => y ^ (m+1))))
      (if j = 0 then (m.succ : ℝ) else 0) := by
  induction j with
  | zero =>
    rw [carried_zero, ite_eq_left rfl]
    have hd : deriv (fun y : ℝ => y ^ (m+1)) = fun y => (m.succ : ℝ) * y ^ m :=
      funext fun y => (hasDerivAt_pow (m+1) y).deriv
    rw [hd]
    simpa only [mul_one] using (symbol_pow m).scale m.succ
  | succ j ih =>
    rw [carried_succ, ite_eq_right j.succ_ne_zero]
    exact (ih.mul_left hv).deriv

/-- Density for the moment of order `m+1` after applying
`p(carry-adjoint)` to a probe. -/
def powerDensity (v : ℝ → ℝ) (l : ℕ) (p : ℕ → ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l+1), p j * carried v j (fun y => y ^ (m+1)) y

theorem powerDensity_smooth (hv : ContDiff ℝ ∞ v) (l : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (powerDensity v l p m) :=
  ContDiff.sum fun j _ =>
    contDiff_const.mul (carried_smooth hv (contDiff_id.pow (m+1)) j)

theorem powerDensity_tail (hv : Symbol 0 v a) (l : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    Symbol m (deriv (powerDensity v l p m)) (p 0 * m.succ) := by
  have hs (j : ℕ) : ContDiff ℝ ∞ (carried v j (fun y => y ^ (m+1))) :=
    carried_smooth hv.smooth (contDiff_id.pow (m+1)) _
  unfold powerDensity
  rw [sum_deriv _ (fun j _ => hs j)]
  have h := Symbol.sum (Finset.range (l+1))
    (fun j _ => (carried_power hv m j).scale (p j))
  simpa only [mul_ite, mul_zero, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr l.succ_pos)] using h

theorem separate_by_order {ι : Type*} [Fintype ι] (r : ι → ℝ × ℕ)
    (hr : Function.Injective r) (F : ι → ℝ → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (F i))
    (hf : ∀ i, ∃ c ≠ 0, Limit (r i).2 (strip (r i).1 (deriv (F i))) c)
    (w : ι → ℝ) (hw : ∀ y, ∑ i, w i * F i y = 0) (i : ι) : w i = 0 := by
  classical
  by_contra hi
  let s := Finset.univ.filter (fun j => w j ≠ 0)
  have mem (j : ι) : j ∈ s ↔ w j ≠ 0 := Finset.mem_filter.trans
    (and_iff_right (Finset.mem_univ _))
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => toLex (r j)) ⟨i, (mem i).mpr hi⟩
  obtain ⟨c, hc, hk'⟩ := hf k
  have hterm (j : ι) :
      Limit (r k).2 (fun y => w j * strip (r k).1 (deriv (F j)) y)
        (if j = k then w k * c else 0) := by
    by_cases hj : j = k
    · rw [ite_eq_left hj, hj]; exact hk'.scale _
    rw [ite_eq_right hj]
    by_cases h : w j = 0
    · simp only [h, zero_mul]; exact limit_zero
    have lt := (hmax _ ((mem _).mpr h)).lt_of_ne
      (toLex.injective.ne (hr.ne hj))
    obtain ⟨_, _, hL⟩ := hf j
    rw [← mul_zero (w j)]
    apply Limit.scale
    rcases Prod.Lex.toLex_lt_toLex.mp lt with ha|⟨he,hb⟩
    · exact hL.rate ha
    · rw [← he]; exact hL.raise hb
  have hdiff := sum_deriv Finset.univ (fun i _ => hs i) w
  rw [funext hw, deriv_const'] at hdiff
  have hzero : (fun y => ∑ j, w j * strip (r k).1 (deriv (F j)) y) = 0 := by
    ext y
    simp_rw [strip, mul_left_comm (w _) (Real.exp _), ← Finset.mul_sum]
    rw [← congrFun hdiff y, mul_zero]
    rfl
  have hsum := Limit.sum Finset.univ (fun j _ => hterm j)
  rw [hzero, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hsum
  exact mul_ne_zero ((mem k).mp hk) hc (tendsto_nhds_unique hsum limit_zero)

variable {ι : Type} [Fintype ι] {w : ι → ℝ} {l k : ℕ} {p : ℕ → ℝ}

theorem separate_wave
    (hw : ∀ i, 0 < w i) (hi : Function.Injective w)
    (hv : Symbol 0 v a) (ha : a ≠ 0) (hp : p 0 ≠ 0)
    (A : Fin l → ι → ℝ) (B : Fin k → ℝ)
    (h : ∀ y,
        (∑ j, ∑ i, A j i * carried v j.val (wave (w i)) y) +
        (∑ m, B m * powerDensity v l p (2*m.val) y) = 0) :
    (∀ j i, A j i = 0) ∧ B = 0 := by
  let r : (Fin l × ι) ⊕ Fin k → ℝ × ℕ :=
    Sum.elim (fun t => (rate (w t.2), t.1.val)) (fun m => (0, 2*m.val))
  have hr : Function.Injective r := by
    rintro (⟨j, i⟩ | m) (⟨j', i'⟩ | m') he
    · have he' : rate (w i) = rate (w i') := congrArg Prod.fst he
      rw [rate, rate, neg_inj, inv_inj, sq_eq_sq₀ (hw i).le (hw i').le] at he'
      rw [hi he', show j = j' from Fin.ext (congrArg Prod.snd he)]
    · exact ((rate_neg (hw i)).ne (congrArg Prod.fst he)).elim
    · exact ((rate_neg (hw i')).ne (congrArg Prod.fst he.symm)).elim
    · have he' : 2*m.val = 2*m'.val := congrArg Prod.snd he
      rw [show m = m' from Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide) he')]
  let F : (Fin l × ι) ⊕ Fin k → ℝ → ℝ :=
    Sum.elim
      (fun t => carried v t.1.val (wave (w t.2)))
      (fun m => powerDensity v l p (2*m.val))
  let c : (Fin l × ι) ⊕ Fin k → ℝ := Sum.elim (fun t => A t.1 t.2) B
  suffices hc : ∀ t, c t = 0 from
    ⟨fun j i => hc (.inl (j, i)), funext fun m => hc (.inr m)⟩
  apply separate_by_order r hr F
  · rintro (t | m)
    · exact carried_smooth hv.smooth (wave_smooth _) _
    · exact powerDensity_smooth hv.smooth _ _ _
  · rintro (⟨j, i⟩ | m)
    · obtain ⟨_, hc, hd⟩ := carried_wave (hw i) hv ha j.val
      exact ⟨_, hc, hd.sym.lead⟩
    · refine ⟨_, mul_ne_zero hp (Nat.cast_ne_zero.mpr (2*m.val).succ_ne_zero), ?_⟩
      rw [show (r (.inr m)).1 = 0 from rfl, strip_zero]
      exact (powerDensity_tail hv _ _ _).lead
  · intro y
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact h y

theorem span_of_test (R : (ι → ℝ) → Prop) (hz : R 0)
    (ha : ∀ x y, R x → R y → R (x+y)) (hs : ∀ (c : ℝ) x, R x → R (c • x))
    (ht : ∀ a : ι → ℝ, (∀ x, R x → a ⬝ᵥ x = 0) → a = 0)
    (t : ι → ℝ) : R t := by
  classical
  let U : Submodule ℝ (ι → ℝ) :=
    { carrier := {x | R x}, zero_mem' := hz, add_mem' := ha _ _, smul_mem' := hs }
  change t ∈ U
  suffices h : U = ⊤ by rw [h]; exact Submodule.mem_top
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  refine le_bot_iff.mp (fun φ hφ => ?_)
  let a : ι → ℝ := fun i => φ (Pi.single i 1)
  have happ (x) : a ⬝ᵥ x = φ x := by
    have he : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [dotProduct_comm]
    conv_rhs => rw [← he, map_sum]
    exact Finset.sum_congr rfl fun i _ => (φ.map_smul (x i) _).symm
  have he := ht a fun x hx =>
    (happ x).trans ((Submodule.mem_dualAnnihilator φ).mp hφ x hx)
  refine (Submodule.mem_bot ..).mpr (LinearMap.ext fun x => ?_)
  rw [← happ, he, zero_dotProduct]
  rfl

theorem odd_scale (hf : Function.Odd f) (a : ℝ) : Function.Odd (fun y => a * f y) :=
  Function.Even.mul_odd (f := fun _ => a) (fun _ => rfl) hf

theorem odd_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Function.Odd (f i)) : Function.Odd (fun y => ∑ i ∈ s, f i y) :=
  fun _ => (Finset.sum_congr rfl (fun i hi => hf i hi _)).trans (Finset.sum_neg_distrib _)

open MeasureTheory

structure Probe (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  odd : Function.Odd f
  supp : HasCompactSupport f

theorem Probe.int (hf : Probe f) (hg : Continuous g) :
    Integrable (fun y => f y * g y) :=
  (hf.smooth.continuous.mul hg).integrable_of_hasCompactSupport hf.supp.mul_right

theorem Probe.add (hf : Probe f) (hg : Probe g) : Probe (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.odd.add hg.odd, hf.supp.add hg.supp⟩

theorem Probe.scale (hf : Probe f) (a : ℝ) : Probe (fun y => a * f y) :=
  ⟨contDiff_const.mul hf.smooth, odd_scale hf.odd a,
    HasCompactSupport.mul_left (f := fun _ => a) hf.supp⟩

theorem probe_zero : Probe 0 :=
  ⟨contDiff_const, fun _ => (neg_zero).symm, HasCompactSupport.zero⟩

theorem vanish_test (hf : ContDiff ℝ ∞ f) (ho : Function.Odd f)
    (h : ∀ g, Probe g → ∫ y, g y * f y = 0) (y : ℝ) : f y = 0 := by
  by_contra hy
  let b : ContDiffBump (0 : ℝ) :=
    ⟨1, (1 + dist y 0) + 1, zero_lt_one,
      (le_add_of_nonneg_right dist_nonneg).trans_lt (lt_add_one _)⟩
  have hy' : dist y 0 < b.rOut :=
    (le_add_of_nonneg_left zero_le_one).trans_lt (lt_add_one _)
  let g : ℝ → ℝ := b * f
  have hg : Probe g :=
    ⟨b.contDiff.mul hf, Function.Even.mul_odd b.neg ho, b.hasCompactSupport.mul_right⟩
  have hpos (x) : 0 ≤ g x * f x := by
    change 0 ≤ b x * f x * f x
    rw [mul_assoc]
    exact mul_nonneg b.nonneg (mul_self_nonneg _)
  exact (integral_pos_of_integrable_nonneg_nonzero (x := y)
    (hg.smooth.continuous.mul hf.continuous) (hg.int hf.continuous)
    hpos (mul_ne_zero (mul_ne_zero (b.pos_of_mem_ball hy').ne' hy) hy)).ne' (h g hg)

theorem probe_interpolate (F : ι → ℝ → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (F i))
    (ho : ∀ i, Function.Odd (F i))
    (h : ∀ a : ι → ℝ, (∀ y, ∑ i, a i * F i y = 0) → a = 0) (t : ι → ℝ) :
    ∃ g, Probe g ∧ ∀ i, ∫ y, g y * F i y = t i := by
  let R := fun t : ι → ℝ => ∃ g, Probe g ∧ ∀ i, ∫ y, g y * F i y = t i
  apply span_of_test R _ _ _ _ t
  · refine ⟨0, probe_zero, fun i => ?_⟩
    simp only [Pi.zero_apply, zero_mul, integral_zero]
  · rintro x y ⟨f, hf, he⟩ ⟨g, hg, he'⟩
    refine ⟨_, hf.add hg, fun i => ?_⟩
    simp only [Pi.add_apply, add_mul, integral_add (hf.int (hs i).continuous)
      (hg.int (hs i).continuous), he, he']
  · rintro c x ⟨f, hf, he⟩
    refine ⟨_, hf.scale c, fun i => ?_⟩
    simp only [mul_assoc, integral_const_mul, he, Pi.smul_apply, smul_eq_mul]
  · intro a ha
    apply h
    apply vanish_test
      (ContDiff.sum fun i _ => contDiff_const.mul (hs i))
      (odd_sum _ fun i _ => odd_scale (ho i) _)
    intro g hg
    simp_rw [Finset.mul_sum, mul_left_comm (g _) (a _)]
    rw [integral_finsetSum _ (fun i _ => (hg.int (hs i).continuous).const_mul _)]
    simp_rw [integral_const_mul]
    exact ha (fun i => ∫ y, g y * F i y) ⟨g, hg, fun _ => rfl⟩

theorem even_deriv (hf : Function.Odd f) : Function.Even (deriv f) := by
  intro y
  apply neg_inj.mp
  rw [← deriv_comp_neg, funext hf, deriv.fun_neg]

theorem odd_deriv (hf : Function.Even f) : Function.Odd (deriv f) := by
  intro y
  apply neg_inj.mp
  rw [← deriv_comp_neg, funext hf, neg_neg]

theorem wave_odd (w : ℝ) : Function.Odd (wave w) := by
  intro y; rw [wave, wave, neg_div, WGeo.erf_neg]

theorem carried_odd (hv : Function.Odd v) (hf : Function.Odd f) (j : ℕ) :
    Function.Odd (carried v j f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [carried_succ]; exact hv.mul_even (even_deriv ih)

theorem powerDensity_odd (hv : Function.Odd v) (l : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    Function.Odd (powerDensity v l p (2*m)) :=
  odd_sum _ fun _ _ => odd_scale (carried_odd hv
    (Odd.neg_pow (show Odd (2*m+1) from ⟨m, rfl⟩)) _) _

structure DriftTail (v : ℝ → ℝ) : Prop where
  odd : Function.Odd v
  symbol : ∃ a ≠ 0, Symbol 0 v a

theorem DriftTail.smooth (hv : DriftTail v) : ContDiff ℝ ∞ v := by
  obtain ⟨_, _, h⟩ := hv.symbol; exact h.smooth

theorem current_waves (hw : ∀ i, 0 < w i) (c : ι → ℝ) (hc : ∑ i, c i ≠ 0) :
    DriftTail (fun y => ∑ i, c i * wave (w i) y) := by
  refine ⟨odd_sum _ (fun i _ => odd_scale (wave_odd _) _), _, hc, ?_⟩
  simpa only [mul_one] using Symbol.sum Finset.univ
    (fun i _ => (wave_symbol (hw i)).scale (c i))

/-- Choose a single odd compactly supported probe prescribing all the
first `l` transported readings per width, and prescribing moments after
the degree-`l` polynomial differential operator is applied. -/
theorem choose_probe
    (hw : ∀ i, 0 < w i) (hi : Function.Injective w)
    (hv : DriftTail v) (hp : p 0 ≠ 0) (l : ℕ)
    (A : ℕ → ι → ℝ) (B : Fin k → ℝ) :
    ∃ g, Probe g ∧
      (∀ j < l, ∀ i, ∫ y, g y * carried v j (wave (w i)) y = A j i) ∧
      (∀ m : Fin k, ∫ y, g y * powerDensity v l p (2*m.val) y = B m) := by
  let F : (Fin l × ι) ⊕ Fin k → ℝ → ℝ :=
    Sum.elim
      (fun t => carried v t.1.val (wave (w t.2)))
      (fun m => powerDensity v l p (2*m.val))
  let target : (Fin l × ι) ⊕ Fin k → ℝ := Sum.elim (fun t => A t.1.val t.2) B
  suffices ∃ g, Probe g ∧ ∀ i, ∫ y, g y * F i y = target i by
    obtain ⟨g, hg, ht⟩ := this
    exact ⟨g, hg, fun j hj i => ht (.inl (⟨j,hj⟩, i)), fun m => ht (.inr m)⟩
  apply probe_interpolate
  · rintro (t|m)
    · exact carried_smooth hv.smooth (wave_smooth _) _
    · exact powerDensity_smooth hv.smooth _ _ _
  · rintro (t|m)
    · exact carried_odd hv.odd (wave_odd _) _
    · exact powerDensity_odd hv.odd _ _ _
  · intro a ha
    simp_rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at ha
    obtain ⟨_, ha', hv'⟩ := hv.symbol
    obtain ⟨h₁, h₂⟩ := separate_wave hw hi hv' ha' hp
      (fun (j : Fin l) i => a (.inl (j, i))) (fun (m : Fin k) => a (.inr m)) ha
    apply funext; rintro (⟨j,i⟩ | m)
    · exact h₁ j i
    · exact congrFun h₂ m

open Matrix

theorem two_spots {κ : Type} [Fintype κ]
    (C : Matrix κ κ ℝ) (Q : Matrix ι κ ℝ)
    (h : ∀ x, Q *ᵥ x = 0 → Q *ᵥ (C *ᵥ x) = 0 → x = 0)
    (d : κ → ℝ) :
    ∃ x y, Qᵀ *ᵥ x + Cᵀ *ᵥ (Qᵀ *ᵥ y) = d := by
  let R := fun d => ∃ x y, Qᵀ *ᵥ x + Cᵀ *ᵥ (Qᵀ *ᵥ y) = d
  apply span_of_test R _ _ _ _ d
  · exact ⟨0, 0, by rw [mulVec_zero, mulVec_zero, add_zero]⟩
  · rintro _ _ ⟨x,y,rfl⟩ ⟨x',y',rfl⟩
    refine ⟨x+x', y+y', ?_⟩
    rw [mulVec_add, mulVec_add, mulVec_add, add_add_add_comm]
  · rintro c _ ⟨x,y,rfl⟩
    exact ⟨c • x, c • y, by rw [mulVec_smul, mulVec_smul, mulVec_smul, smul_add]⟩
  · intro a ha
    have H (x y) := ha _ ⟨x,y,rfl⟩
    simp only [dotProduct_add, dotProduct_mulVec, vecMul_transpose] at H
    classical
    apply h
    · funext i
      simpa only [dotProduct_single, mul_one, dotProduct_zero, add_zero] using!
        H (Pi.single i 1) 0
    · funext i
      simpa only [dotProduct_single, mul_one, dotProduct_zero, zero_add] using!
        H 0 (Pi.single i 1)

/-! ## Applying the interpolation

Transfer the prescription to readings on *derived probes* via the formal
adjoint. Include a zeroth-order term for the prelimit; it disappears in
these limit identities.
-/

variable {q : ℝ → ℝ}

def turn (v q g : ℝ → ℝ) : ℝ → ℝ := g*q - deriv (g*v)

def turned (v q : ℝ → ℝ) (j : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  (turn v q)^[j] g

theorem turned_zero (v q g : ℝ → ℝ) : turned v q 0 g = g := rfl

theorem turned_succ (v q g : ℝ → ℝ) (j : ℕ) :
    turned v q (j+1) g = turn v q (turned v q j g) :=
  Function.iterate_succ_apply' (turn v q) j g

theorem Probe.turn' (hg : Probe g)
    (hv : ContDiff ℝ ∞ v) (hq : ContDiff ℝ ∞ q) (ho : Function.Odd v) (he : Function.Even q) :
    Probe (turn v q g) :=
  { smooth := (hg.smooth.mul hq).sub
      (contDiff_infty_iff_deriv.mp (hg.smooth.mul hv)).2
    odd := fun y => by
      rw [turn, Pi.sub_apply, Pi.sub_apply, hg.odd.mul_even he y,
        odd_deriv (hg.odd.mul_odd ho) y]; abel
    supp := hg.supp.mul_right.sub hg.supp.mul_right.deriv }

theorem Probe.turned' (hg : Probe g) (hv : DriftTail v) (j : ℕ) :
    Probe (turned v 0 j g) := by
  induction j with
  | zero => exact hg
  | succ j ih =>
    rw [turned_succ]; exact ih.turn' hv.smooth contDiff_const hv.odd (fun _ => rfl)

theorem transfer_turn (hv : DriftTail v) (hg : Probe g) (hf : ContDiff ℝ ∞ f) :
    ∫ y, turn v 0 g y * f y = ∫ y, g y * carry v f y := by
  have sm : ContDiff ℝ ∞ (g*v) := hg.smooth.mul hv.smooth
  have sp : HasCompactSupport (g*v) := hg.supp.mul_right
  have sm' := contDiff_infty_iff_deriv.mp sm
  have hf' := contDiff_infty_iff_deriv.mp hf
  simp only [turn, carry, mul_zero, zero_sub, Pi.neg_apply, neg_mul, integral_neg]
  rw [← integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => (sm'.1 y).hasDerivAt) (fun y _ => (hf'.1 y).hasDerivAt)]
  · simp only [Pi.mul_apply, mul_assoc]
  · exact (sm.continuous.mul hf'.2.continuous).integrable_of_hasCompactSupport sp.mul_right
  · exact (sm'.2.continuous.mul hf.continuous).integrable_of_hasCompactSupport
      sp.deriv.mul_right
  · exact (sm.continuous.mul hf.continuous).integrable_of_hasCompactSupport sp.mul_right

theorem transfer_turned (hv : DriftTail v) (hg : Probe g) (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ∫ y, turned v 0 j g y * f y = ∫ y, g y * carried v j f y := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    have hc : ContDiff ℝ ∞ (carry v f) :=
      hv.smooth.mul (contDiff_infty_iff_deriv.mp hf).2
    rw [turned_succ, transfer_turn hv (hg.turned' hv _) hf, ih hc]
    rfl

def dress (v q : ℝ → ℝ) (l : ℕ) (p : ℕ → ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (l+1), p j * turned v q j g y

theorem transfer_power (hv : DriftTail v) (hg : Probe g)
    (l : ℕ) (p : ℕ → ℝ) (m : ℕ) :
    ∫ y, dress v 0 l p g y * y ^ (m+1) = ∫ y, g y * powerDensity v l p m y := by
  have hf : ContDiff ℝ ∞ (fun y : ℝ => y ^ (m+1)) := contDiff_id.pow _
  simp only [dress, Finset.sum_mul, mul_assoc, powerDensity, Finset.mul_sum]
  simp_rw [mul_left_comm (g _) (p _)]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [integral_const_mul, integral_const_mul, transfer_turned hv hg hf]
  · exact fun j _ => (hg.int (carried_smooth hv.smooth hf j).continuous).const_mul _
  · exact fun j _ => ((hg.turned' hv j).int hf.continuous).const_mul _

variable {κ : Type} [Fintype κ]

def source (w : ι → ℝ) (Q : Matrix ι κ ℝ) (y : ℝ) : κ → ℝ :=
  Qᵀ *ᵥ fun i => wave (w i) y

omit [Fintype κ] in
theorem source_coord (w : ι → ℝ) (Q : Matrix ι κ ℝ) (y : ℝ) (j : κ) :
    source w Q y j = ∑ i, Q i j * wave (w i) y := rfl

omit [Fintype κ] in
theorem source_cont (w : ι → ℝ) (Q : Matrix ι κ ℝ) : Continuous (source w Q) :=
  continuous_pi fun _ => continuous_finsetSum _
    fun i _ => continuous_const.mul (wave_smooth (w i)).continuous

theorem source_integral (w : ι → ℝ) (Q : Matrix ι κ ℝ) (hg : Probe g) :
    ∫ y, g y • source w Q y = Qᵀ *ᵥ (fun i => ∫ y, g y * wave (w i) y) := by
  have h : Integrable (fun y => g y • source w Q y) :=
    (hg.smooth.continuous.smul (source_cont w Q)).integrable_of_hasCompactSupport
      hg.supp.smul_right
  ext j
  calc
    _ = ∫ y, (g y • source w Q y) j :=
      ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm h).symm
    _ = ∫ y, ∑ i, Q i j * (g y * wave (w i) y) := by
      simp only [Pi.smul_apply, smul_eq_mul, source_coord, Finset.mul_sum]
      simp_rw [mul_left_comm (g _) (Q _ _)]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hg.int (wave_smooth (w i)).continuous).const_mul _)]
      simp_rw [integral_const_mul]
      rfl

/-- Readings of the limit source against derived probes. -/
def readings (f : ℝ → κ → ℝ) (v g : ℝ → ℝ) (j : ℕ) : κ → ℝ :=
  ∫ y, turned v 0 j g y • f y

/-- The limiting output freedom required by the resolvent argument.

The weak transport recurrence is `S (turned (j+1)) ≈ B S (turned j) − R j`.
With `R j = 0` for `j<n`, and applying
a monic annihilating polynomial of degree `n+2`, the combination in
this definition is the only term remaining (`B₀ = −Cᵀ`). -/
def Hits (B : Matrix κ κ ℝ) (n : ℕ) (pen : ℝ) (R : ℕ → κ → ℝ)
    (d : κ → ℝ) : Prop :=
  (∀ j < n, R j = 0) ∧
    -(B *ᵥ R n) - R (n+1) - pen • R n = d

def Free (f : ℝ → κ → ℝ) (B : Matrix κ κ ℝ) (v : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → ℝ), p 0 ≠ 0 →
    ∀ (d : κ → ℝ) (k : ℕ) (moms : Fin k → ℝ),
    ∃ g, Probe g ∧
      Hits B n (p (n+1)) (readings f v g) d ∧
      ∀ m : Fin k,
        ∫ y, dress v 0 (n+2) p g y * y ^ (2*m.val + 1) = moms m

theorem source_free
    (hw : ∀ i, 0 < w i) (hi : Function.Injective w)
    (C : Matrix κ κ ℝ) (Q : Matrix ι κ ℝ)
    (h : ∀ x, Q *ᵥ x = 0 → Q *ᵥ (C *ᵥ x) = 0 → x = 0)
    (hv : DriftTail v) :
    Free (source w Q) (-Cᵀ) v := by
  intro n p hp d k moms
  obtain ⟨x,y,hxy⟩ := two_spots C Q h d
  let A (j : ℕ) :=
    if j < n then 0 else if j = n then y else -(x + p (n+1) • y)
  obtain ⟨g,hg,hgA,hgm⟩ := choose_probe hw hi hv hp (n+2) A moms
  refine ⟨g, hg, ?_, fun m => (transfer_power hv hg ..).trans (hgm m)⟩
  have hr (j) (hj : j < n+2) : readings (source w Q) v g j = Qᵀ *ᵥ A j := by
    rw [readings, source_integral _ _ (hg.turned' hv j)]
    exact congrArg (Qᵀ *ᵥ ·) (funext fun i =>
      (transfer_turned hv hg (wave_smooth (w i)) j).trans (hgA j hj i))
  have hn : n < n+2 := n.lt_succ_self.trans (n+1).lt_succ_self
  constructor
  · intro j hj
    rw [hr j (hj.trans hn), show A j = 0 from ite_eq_left hj, mulVec_zero]
  · rw [hr n hn, hr (n+1) (n+1).lt_succ_self, neg_mulVec, neg_neg]
    unfold A
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right n.lt_succ_self.not_gt,
      ite_eq_right n.lt_succ_self.ne', mulVec_neg, mulVec_add, mulVec_smul, ← hxy]
    abel

/-! ## Annihilating polynomial

Continuous choice for the parameters in `Free`, for use already before
taking limits. Extra factor ensures at least degree two.
-/

variable [DecidableEq κ]

open Polynomial

private def padded {R : Type} [CommRing R] (B : Matrix κ κ R) : Polynomial R :=
  B.charpoly * (X ^ 2 + C 1)

private theorem padded_map {R S : Type} [CommRing R] [CommRing S]
    (B : Matrix κ κ R) (f : R →+* S) :
    (padded B).map f = padded (B.map f) := by
  rw [padded, padded, charpoly_map, Polynomial.map_mul, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, _root_.map_one]

private theorem padded_cont (j : ℕ) :
    Continuous (fun B : Matrix κ κ ℝ => (padded B).coeff j) := by
  let F : Matrix κ κ C(Matrix κ κ ℝ, ℝ) :=
    Matrix.of fun i j => ⟨fun B => B i j,
      continuous_apply_apply (ρ := fun _ _ => ℝ) i j⟩
  refine ((padded F).coeff j).continuous.congr (fun B => ?_)
  let h := (ContinuousMap.evalAlgHom ℝ ℝ B).toRingHom
  change h _ = _
  rw [← coeff_map, padded_map]
  rfl

theorem annihilators :
    ∃ (n : ℕ) (p : Matrix κ κ ℝ → ℕ → ℝ),
      (∀ j, Continuous (fun B => p B j)) ∧
      (∀ B, p B (n+2) = 1) ∧
      (∀ B, Matrix.det B ≠ 0 → p B 0 ≠ 0) ∧
      (∀ B y, ∑ j ∈ Finset.range (n+2+1), p B j • ((B^j) *ᵥ y) = 0) := by
  have hq := monic_X_pow_add_C (1 : ℝ) (n := 2) (by decide)
  have hd (B : Matrix κ κ ℝ) : (padded B).natDegree = Fintype.card κ + 2 := by
    rw [padded, B.charpoly_monic.natDegree_mul hq, natDegree_X_pow_add_C,
      charpoly_natDegree_eq_dim]
  refine ⟨Fintype.card κ, fun B => (padded B).coeff, padded_cont, ?_, ?_, ?_⟩
  · intro B
    rw [← hd B]
    exact B.charpoly_monic.mul hq
  · intro B h
    rw [det_eq_sign_charpoly_coeff] at h
    have hc : B.charpoly.coeff 0 ≠ 0 := right_ne_zero_of_mul h
    change constantCoeff (padded B) ≠ 0
    rw [padded, _root_.map_mul, _root_.map_add, _root_.map_pow,
      show constantCoeff (X : Polynomial ℝ) = 0 from coeff_X_zero,
      zero_pow (by decide), zero_add, show constantCoeff (C (1 : ℝ)) = 1 from coeff_C_zero, mul_one]
    exact hc
  · intro B y
    have h : aeval B (padded B) = 0 := by
      rw [padded, _root_.map_mul, aeval_self_charpoly, zero_mul]
    rw [aeval_eq_sum_range' ((hd B).trans_lt (Nat.lt_succ_self _))] at h
    simp only [← smul_mulVec, ← sum_mulVec, h, zero_mulVec]

theorem recurrence_hit {α : Type} {L : Filter α}
    {B : α → Matrix κ κ ℝ} {B₀ : Matrix κ κ ℝ}
    (hB : Tendsto B L (𝓝 B₀))
    (p : Matrix κ κ ℝ → ℕ → ℝ) (hp : ∀ j, Continuous (fun b => p b j))
    (n : ℕ) (hm : ∀ b, p b (n+2) = 1)
    (ha : ∀ b y, ∑ j ∈ Finset.range (n+2+1), p b j • ((b^j) *ᵥ y) = 0)
    (S : α → ℕ → κ → ℝ) (R : ℕ → κ → ℝ)
    (hr : ∀ j, Tendsto (fun x => S x (j+1) - B x *ᵥ S x j) L (𝓝 (-R j)))
    (d : κ → ℝ) (hd : Hits B₀ n (p B₀ (n+1)) R d) :
    Tendsto (fun x => ∑ j ∈ Finset.range (n+2+1), p (B x) j • S x j) L (𝓝 d) := by
  let D (j) (x) := S x j - (B x ^ j) *ᵥ S x 0
  have step (j y) (hy : Tendsto (D j) L (𝓝 y)) :
      Tendsto (D (j+1)) L (𝓝 (-R j + B₀ *ᵥ y)) := by
    have hv : Tendsto (fun x => B x *ᵥ D j x) L (𝓝 (B₀ *ᵥ y)) :=
      ((continuous_fst.matrix_mulVec continuous_snd).tendsto _).comp (hB.prodMk_nhds hy)
    simpa only [D, mulVec_sub, mulVec_mulVec, ← pow_succ',
      sub_add_sub_cancel] using (hr j).add hv
  have low (j) (hj : j ≤ n) : Tendsto (D j) L (𝓝 0) := by
    induction j with
    | zero =>
      simp only [D, pow_zero, one_mulVec, sub_self]
      exact tendsto_const_nhds
    | succ j ih =>
      simpa only [hd.1 j hj, neg_zero, mulVec_zero, zero_add]
        using step j _ (ih (Nat.le_of_succ_le hj))
  have pen : Tendsto (D (n+1)) L (𝓝 (-R n)) := by
    simpa only [mulVec_zero, add_zero] using step n _ (low n le_rfl)
  have hc j : Tendsto (fun x => p (B x) j) L (𝓝 (p B₀ j)) :=
    ((hp j).tendsto _).comp hB
  have he x :
      (∑ j ∈ Finset.range (n+2+1), p (B x) j • S x j) =
      (∑ j ∈ Finset.range (n+2+1), p (B x) j • D j x) := by
    simp only [D, smul_sub, Finset.sum_sub_distrib, ha, sub_zero]
  have hs := tendsto_finsetSum (Finset.range (n+1))
    (fun j hj => (hc j).smul (low j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))
  have ht := (hs.add ((hc (n+1)).smul pen)).add (step (n+1) _ pen)
  simp only [smul_zero, Finset.sum_const_zero, zero_add, smul_neg, mulVec_neg] at ht
  simp_rw [he, Finset.sum_range_succ _ (n+2), Finset.sum_range_succ _ (n+1), hm, one_smul]
  rw [← hd.2]
  convert ht using 2
  abel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect
