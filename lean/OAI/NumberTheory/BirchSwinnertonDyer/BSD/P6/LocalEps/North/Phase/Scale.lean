module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CY.Resolve
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Ell
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.NumberTheory.Real.Irrational

/-!
# The test scalar at the critical point and its normalization

The scalar is the value of the cyclotomic logarithm `D.T k` at the
test point. `Spot.norm_scalar` gives its norm and `Spot.scalar_eq` expresses
it in terms of the weight logarithm `ulog p (1 + w)`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase

open Common Common.Hodge CY CY.S Band Filter Topology IsUltrametricDist

variable {p : Nat.Primes}
variable {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]


/-! ## Multiplicative balls -/

section
variable {E : Type} [NormedCommRing E] [NormOneClass E] [NormMulClass E] [IsUltrametricDist E]
variable {x y : E} {r : ℝ}

lemma mul_ball (h : r ≤ 1) (hx : ‖x-1‖ ≤ r) (hy : ‖y-1‖ ≤ r) :
    ‖x*y-1‖ ≤ r := by
  rw [← sub_add_sub_cancel _ x _, ← mul_sub_one]
  refine (norm_add_le_max ..).trans (max_le ?_ hx)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hy
  rw [← sub_add_cancel x 1]
  exact (norm_add_le_max ..).trans (max_le (hx.trans h) norm_one.le)

lemma pow_ball (h : r ≤ 1) (hx : ‖x-1‖ ≤ r) (n : ℕ) : ‖x^n-1‖ ≤ r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans hx
  | succ _ ih => rw [pow_succ]; exact mul_ball h ih hx

end

/-! ## An irrational interior point -/

structure Ray (p : Nat.Primes) where
  r : Rad
  left : (core p).lo < r
  lt : r.val < 1
  solo (k : ℕ) : Solo p (B.radX p r k)

lemma ray_exists (p : Nat.Primes) : Nonempty (Ray p) := by
  have hp := Ready.p1 p
  have p0 := one_pos.trans hp
  have dp := Ready.depth p
  obtain ⟨x, hx, hx1, hx2⟩ := exists_irrational_btwn (show 3/4*B.depth p < B.depth p by linarith)
  let r : Rad := ⟨x / B.depth p, div_pos (by linarith) dp⟩
  refine ⟨⟨r, (lt_div_iff₀ dp).mpr hx1, (div_lt_one dp).mpr hx2, ?_⟩⟩
  intro k a b i j ha e
  have hb : b ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_mul] at e
    exact mul_ne_zero (norm_ne_zero_iff.mpr ha) (zpow_pos (Ready.rad_pos ..) i).ne' e
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    B.radX, B.valX, div_mul_cancel₀ x dp.ne',
    ← Real.rpow_intCast _ (-a.valuation), ← Real.rpow_intCast _ (-b.valuation),
    ← Real.rpow_mul_intCast p0.le, ← Real.rpow_mul_intCast p0.le,
    ← Real.rpow_add p0, ← Real.rpow_add p0] at e
  have e := (Real.strictMono_rpow_of_base_gt_one hp).injective e
  by_contra h
  apply hx
  refine ⟨((b.valuation:ℚ)-a.valuation)*p.val^k/(i-j), ?_⟩
  push_cast at e ⊢
  have hij : (i:ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  field_simp at e ⊢
  linear_combination e

namespace Ray

variable (D : Ray p)

abbrev band := pt D.r

lemma right : D.r < (core p).hi := D.lt.trans
  (show (1:ℝ)<p.val*(3/4) by linarith [show (2:ℝ) ≤ p.val by exact_mod_cast p.2.two_le])

lemma inside : D.band ≤ core p := ⟨D.left.le, D.right.le⟩

abbrev rad (k : ℕ) := B.radX p D.r k
abbrev size := D.rad 0

lemma size_pos : 0 < D.size := Ready.rad_pos ..
lemma size_lt : D.size < 1 := Ready.rad_lt_one ..

lemma size_t : ‖B.t p D.band‖ = D.size := by
  simpa only [size, rad, B.radX, B.valX, pow_zero, div_one] using B.norm_t _ D.inside D.lt

abbrev low (k : ℕ) := level p D.band k

variable {D} {k : ℕ}

lemma lm_norm (h : Ready p D.band k) (i) : ‖lm p D.band k i‖ = D.rad k ^ i :=
  (norm_mon h i).trans (max_self ..)

lemma norm_term {ι X : Type} [SeminormedAddCommGroup X] [IsUltrametricDist X]
    (s : Finset ι) (x : ι → X) (h : ∀ i j, 0 < ‖x i‖ → ‖x i‖ = ‖x j‖ → i = j)
    (i) (hi : i ∈ s) : ‖x i‖ ≤ ‖∑ j ∈ s, x j‖ := by
  classical
  obtain ⟨a, ha, le⟩ := Finset.exists_max_image s (fun i => ‖x i‖) ⟨i, hi⟩
  refine (le i hi).trans ?_
  rcases (norm_nonneg (x a)).eq_or_lt with e|e
  · rw [← e]; exact norm_nonneg _
  have hh : ‖∑ j ∈ s.erase a, x j‖ < ‖x a‖ := by
    rcases (s.erase a).eq_empty_or_nonempty with e'|ne
    · simpa [e']
    obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image _ (fun i => ‖x i‖) ne
    obtain ⟨n, m⟩ := Finset.mem_erase.mp hb
    exact (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hb').trans_lt
      ((le _ m).lt_of_ne fun q => n (h _ _ e q.symm).symm)
  rw [← Finset.add_sum_erase _ x ha, norm_add_eq_max_of_norm_ne_norm hh.ne']
  exact le_max_left ..

lemma evaluation (h : Ready p D.band k) (z : F) (hz : ‖z‖ = D.rad k) :
    ∃ f : D.low k →ₐ[ℚ_[p]] F, (∀ x, ‖f x‖ = ‖x‖) ∧
      f (lm p D.band k 1) = z := by
  let L := lm p D.band k
  have c : Frame p 1 L := level_frame h
  let f := c.extend (fun i => z ^ i)
  have ne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ Ready.rad_pos ..)
  have val (i) : f (L i) = z ^ i :=
    c.extend_e _ (d:=1) (fun j => by rw [norm_zpow, hz, one_mul, lm_norm h]) i
  have one : f 1 = 1 := by
    rw [← show L 0 = 1 from Subtype.ext (mon_zero _), val, zpow_zero]
  have pair (i j) : f (L i * L j) = f (L i) * f (L j) := by
    rw [← show L (i+j) = L i * L j from Subtype.ext (mon_add ..), val, val, val, zpow_add₀ ne]
  have mul (x y) : f (x*y) = f x * f y := by
    refine c.denseRange.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => ?_)
    refine c.denseRange.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) (fun b => ?_)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
      map_sum, smul_mul_assoc, mul_smul_comm, map_smul, pair]
  refine ⟨AlgHom.ofLinearMap f.toLinearMap one mul, fun x => ?_, (val 1).trans (zpow_one _ )⟩
  change ‖f x‖ = ‖x‖
  refine c.denseRange.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) (fun a => ?_)
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, val]
  apply le_antisymm
  · refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i hi => ?_)
    rw [norm_smul, norm_zpow, hz, ← lm_norm h]
    simpa only [one_mul] using c.le _ a i hi
  · refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i hi => ?_)
    rw [norm_smul, lm_norm h, ← hz, ← norm_zpow, ← norm_smul]
    refine norm_term _ (fun i => a i • z^i) ?_ i hi
    intro a' b' pos e
    rw [norm_smul, norm_smul, norm_zpow, norm_zpow, hz] at e
    exact D.solo k _ _ _ _ (fun h => by simp [h] at pos) e

/-- Period in the low algebra. -/
def T (D : Ray p) (k : ℕ) : D.low k :=
  (p.val ^ k) • ulog p (1 + lm p D.band k 1)

lemma near (h : Ready p D.band k) : ‖1 + lm p D.band k 1 - 1‖ < 1 := by
  rw [add_sub_cancel_left, lm_norm h, zpow_one]
  exact Ready.rad_lt_one ..

private lemma pow_y (D : Ray p) (k : ℕ) :
    (1 + B.X p D.band k)^(p.val^k) = 1 + B.X p D.band 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, B.X_step, ih]

lemma T_val (h : Ready p D.band k) : (D.T k).val.val = B.t p D.band := by
  let f := (S p D.band).val.comp (D.low k).val
  have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have hh : f (lm p D.band k 1) = B.X p D.band k :=
    congrArg Subtype.val (mon_one h)
  have n : ‖1+B.X p D.band k - 1‖ < 1 := by
    rw [← hh, ← map_one f, ← map_add, ← map_sub]
    exact near h
  change f (D.T k) = _
  rw [T, map_nsmul, map_ulog p f hf (isLogUnit_of_near (near h)), map_add, map_one, hh,
    ← ulog_pow p (isLogUnit_of_near n), pow_y]
  have h0 := (pow_ball n.le le_rfl (p.val^k)).trans_lt n
  rw [pow_y] at h0
  rw [← (hasSum_ulog p h0).tsum_eq, B.t, ← tsum_neg]
  apply tsum_congr
  intro i
  rw [add_sub_cancel_left, div_eq_mul_inv, mul_comm, mul_smul, ← smul_neg,
    neg_pow (B.X ..), pow_succ (-1 : B p D.band)]
  simp [Algebra.smul_def]

lemma norm_T (h : Ready p D.band k) : ‖D.T k‖ = D.size :=
  (congrArg norm (T_val h)).trans D.size_t

end Ray

/-! ## A small root -/

section
variable {E : Type} [NormedField E] [IsUltrametricDist E]

lemma little_root [CompleteSpace E] (x : E) (h : ‖x-1‖ < 1)
    (n : ℕ) (hn : ‖(n : E)‖ = 1) :
    ∃ y : E, y ^ n = x ∧ ‖y-1‖ = ‖x-1‖ := by
  have ne : (n : E) ≠ 0 := norm_ne_zero_iff.mp (by simp [hn])
  set r := ‖x-1‖
  have r0 : 0 ≤ r := norm_nonneg _
  let S := {z : E | ‖z-1‖ ≤ r}
  have one : 1 ∈ S := by simpa [S]
  let f (z : E) := z - (z^n-x)/n
  have hf : Set.MapsTo f S S := by
    intro z hz
    change ‖f z - 1‖ ≤ r
    rw [show f z-1=(z-1)+((x-1)+-(z^n-1))/n by unfold f; ring]
    refine (norm_add_le_max ..).trans (max_le hz ?_)
    rw [norm_div, hn, div_one]
    exact (norm_add_le_max ..).trans (max_le le_rfl (by rw [norm_neg]; exact pow_ball h.le hz n))
  have c : ContractingWith (⟨r, r0⟩ : NNReal) (hf.restrict f S S) := by
    refine ⟨h, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change dist (f a) (f b) ≤ r * dist a b
    let g := ∑ i ∈ Finset.range n, a^i * b^(n-1-i)
    have hg : ‖g-n‖ ≤ r := by
      unfold g
      rw [show (n:E) = ∑ _i ∈ Finset.range n, 1 by simp, ← Finset.sum_sub_distrib]
      exact norm_sum_le_of_forall_le_of_nonneg r0 fun i _ =>
        mul_ball h.le (pow_ball h.le ha _) (pow_ball h.le hb _)
    have e : f a - f b = ((n-g)/n)*(a-b) := by
      unfold f g
      field_simp
      linear_combination geom_sum₂_mul a b n
    rw [dist_eq_norm, dist_eq_norm, e, norm_mul, norm_div, hn, div_one, norm_sub_rev (n : E)]
    exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  obtain ⟨y, hy, e, _⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_le (by fun_prop) continuous_const).isComplete hf c one (edist_ne_top _ _)
  change y - (y^n-x)/n = y at e
  have eq : y^n = x := by simpa [ne, sub_eq_zero] using e
  exact ⟨y, eq, le_antisymm hy (by simpa [r, eq] using pow_ball (le_trans (show ‖y-1‖≤_ from hy) h.le) le_rfl n)⟩

end

/-! ## Separation and jumps -/

section
variable (s : Step p)

/-- Displacement in the cyclotomic direction. -/
def jump : ℚ_[p] := chiQp p s.σ - 1

lemma jump_val : jump s = (p:ℚ_[p])^(s.b+1)*s.u := by
  rw [jump, s.chi]
  push_cast
  ring

lemma norm_jump : ‖jump s‖ = tiny p ^ (s.b+1) := by
  rw [jump_val, norm_mul, norm_pow, s.unit, mul_one]
  rfl

lemma shift_pow (p : Nat.Primes) (j : ℕ) :
    ‖chiQp p (gamma p ^ j)-1‖ < 1/2 := by
  rw [map_pow, chi_gamma]
  have h : ‖(1+(q p:ℚ_[p]))-1‖ < 1/2 := by simpa using norm_q_lt p
  exact (pow_ball (by linarith) le_rfl j).trans_lt h

lemma chi_unit (g : Gp p) : IsLogUnit (chiQp p g) :=
  isLogUnit_of_norm_one (norm_chiQp_one p g)

lemma log_gamma (p : Nat.Primes) (j : ℕ) :
    ulog p (chiQp p (gamma p ^ j)) = j * gammaLog p := by
  rw [map_pow, ulog_pow p (chi_unit _), chi_gamma, nsmul_eq_mul, gammaLog]

lemma jump_norm : ‖jump s‖ = ‖(s.m:ℚ_[p])‖ * ‖gammaLog p‖ := by
  rw [jump, Step.σ, ← ulog_norm p (shift_pow ..), log_gamma, norm_mul]


lemma jump_half : ‖jump s‖ < 1/2 := shift_pow p _

lemma log_tors {g : Gp p} (hg : g ∈ H' p) : ulog p (chiQp p g) = 0 := by
  have h := ulog_pow p (chi_unit g) (tame p)
  rw [(mem_H' g).mp hg, ulog_one, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr (tame_pos p).ne')

lemma tiny_pos (p : Nat.Primes) : 0 < tiny p := norm_pos_iff.mpr
  (Nat.cast_ne_zero.mpr p.2.ne_zero)

/-- Separation of frequencies in an orbit. -/
lemma separate {g : Gp p} (hg : g ∈ H' p) (j : ℕ) (hj : j < s.m)
    (h : ‖chiQp p (gamma p ^ j * g) - 1‖ ≤ tiny p ^ (s.b+1)) :
    j = 0 ∧ chiQp p g = 1 := by
  rw [← norm_jump] at h
  have e := (ulog_norm p (h.trans_lt (jump_half s))).symm
  conv_rhs at e => rw [map_mul, ulog_mul p (chi_unit _) (chi_unit _), log_gamma, log_tors hg, add_zero, norm_mul]
  rw [e, jump_norm, mul_le_mul_iff_left₀ (norm_pos_iff.mpr (gammaLog_ne p)),
    Step.m, Nat.cast_pow, norm_pow] at h
  have : j = 0 := by
    by_contra hj'
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hj'),
      Padic.valuation_natCast, zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p] at h
    have l : s.t ≤ padicValNat p j :=
      le_of_not_gt fun l => h.not_gt (pow_lt_pow_right_of_lt_one₀ (tiny_pos p) (tiny_lt p) l)
    exact hj.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hj') (dvd_trans (pow_dvd_pow _ l) pow_padicValNat_dvd))
  subst j
  simpa [sub_eq_zero] using e

lemma jump_near {ε : ℝ} (h : 2 * ‖jump s‖ ≤ ε) :
    Near ε ((s.m : ℚ_[p]) * gammaLog p) (jump s) := by
  refine ⟨by rw [norm_mul, jump_norm], ?_⟩
  rw [← log_gamma]
  refine (ulog_error p (jump_half s).le).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

lemma jump_small (p : Nat.Primes) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : Step p, s.t = n → ‖jump s‖ ≤ ε := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (tiny_pos p).le (tiny_lt p)).mul_const ‖gammaLog p‖
  rw [zero_mul] at t
  filter_upwards [t.eventually (ge_mem_nhds h)] with n hn s hs
  rw [jump_norm, Step.m, hs, Nat.cast_pow, norm_pow]; exact hn
end

/-- Evaluation of the low coordinates at a resonance of `s.σ` on frequency
`s.k k`. Thus, on this mode, the leading scalar of `(1+w)^m σ` is **1**. -/
structure Spot (D : Ray p) (k : ℕ) (s : Step p) (w : F) where
  ready : Ready p D.band k
  small : ‖w‖ < 1
  f : D.low k →ₐ[ℚ_[p]] F
  norm (x) : ‖f x‖ = ‖x‖
  resonance : f ((1 + lm p D.band k 1)^s.u) = ((1+w)^s.m)⁻¹

namespace Spot

variable {D : Ray p} {k : ℕ} {s : Step p} {w : F}

omit [CompleteSpace F] [IsUltrametricDist F] in
lemma unit (s : Step p) : ‖(s.u : F)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', s.unit]

lemma exists_spot (h : Ready p D.band k) (hw : ‖w‖ = D.rad (k+s.t)) :
    Nonempty (Spot D k s w) := by
  have small : ‖w‖ < 1 := hw.trans_lt (Ready.rad_lt_one ..)
  have m : ‖w‖^s.m = D.rad k := by rw [hw, Ray.rad, Step.m, rad_iter]
  have eq : ‖((1+w)^s.m)⁻¹-1‖ = D.rad k :=
    (weight_step _ small s (m.symm ▸ rad_gt h)).trans m
  obtain ⟨y, e, hy⟩ := little_root _ (eq.trans_lt (Ready.rad_lt_one ..)) _ (unit s)
  obtain ⟨f, hf, hz⟩ := Ray.evaluation h _ (hy.trans eq)
  exact ⟨⟨h, small, f, hf, by rw [map_pow, map_add, map_one, hz, add_sub_cancel, e]⟩⟩

variable (o : Spot D k s w)

def scalar := o.f (D.T k)

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma norm_scalar : ‖o.scalar‖ = D.size := by rw [scalar, o.norm, Ray.norm_T o.ready]

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma continuous : Continuous o.f :=
  AddMonoidHomClass.continuous_of_bound o.f 1 (fun x => by rw [o.norm, one_mul])

lemma scalar_eq : o.scalar = - ((p : F)^k * s.m * ulog p (1+w)) / s.u := by
  apply (eq_div_iff (norm_ne_zero_iff.mp (by rw [unit]; simp))).mpr
  let z := 1+lm p D.band k 1
  have hz : IsLogUnit z := isLogUnit_of_near (Ray.near o.ready)
  have h : ulog p ((1+w)^s.m)⁻¹ = - (s.m * ulog p (1+w)) := by
    have hw : IsLogUnit (1+w) := isLogUnit_of_near (by simpa using o.small)
    rw [ulog_inv p (hw.pow _) (mul_inv_cancel₀ ((hw.pow _).isUnit.ne_zero)),
      ulog_pow p hw, nsmul_eq_mul]
  rw [← o.resonance, ← map_ulog p o.f o.continuous (hz.pow _), ulog_pow p hz, map_nsmul, nsmul_eq_mul] at h
  rw [scalar, Ray.T, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  linear_combination (p : F)^k * h

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma map_near {ε : ℝ} {x y : ℚ_[p]} (h : Near ε x y) :
    Near ε (algebraMap ℚ_[p] F x) (algebraMap ℚ_[p] F y) :=
  ⟨by rw [norm_algebraMap', norm_algebraMap', h.norm_eq],
   by rw [← map_sub, norm_algebraMap', norm_algebraMap']; exact h.bound⟩

lemma close {ε : ℝ} (h : 2 * ‖jump s‖ ≤ ε) :
    Near ε o.scalar (- ((p:F)^(s.k k) * ell p w)) := by
  have hm := (map_near (jump_near s h)).mul_left
    (- ((p:F)^k * ell p w) / s.u)
  rw [jump_val, map_mul, map_mul, map_pow, map_natCast, map_natCast, map_natCast] at hm
  have hg : algebraMap ℚ_[p] F (gammaLog p) ≠ 0 :=
    (map_ne_zero _).mpr (gammaLog_ne p)
  have hu : (s.u:F) ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; simp)
  rw [o.scalar_eq, Step.k, pow_add]
  convert hm using 1
  · rw [ell, Algebra.smul_def, map_inv₀]; field_simp
  · field_simp

include o in
lemma big {ε : ℝ} (h : 2 * ‖jump s‖ ≤ ε * D.size) (he : 0 ≤ ε) :
    1 ≤ ε * ‖ell p w‖ := by
  have he' : 2 * ‖jump s‖ ≤ ε :=
    h.trans (mul_le_of_le_one_right he D.size_lt.le)
  have n := (o.close he').norm_eq
  rw [o.norm_scalar, norm_neg, norm_mul, norm_pow,
    ← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap'] at n
  apply le_of_mul_le_mul_left _ (pow_pos (tiny_pos p) (s.k k))
  rw [mul_one, mul_left_comm, tiny, ← n]
  refine le_trans ?_ h
  rw [norm_jump, Step.k, pow_add]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (tiny_pos p).le _)
  exact (pow_le_one₀ (tiny_pos p).le (tiny_lt p).le).trans (by norm_num)
end Spot

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Phase
