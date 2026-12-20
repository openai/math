module
public import OAI.NumberTheory.BSD.C05.Frame.Central.Level
import OAI.NumberTheory.BSD.C05.Gauss.Moments
import OAI.NumberTheory.BSD.C05.Initial.Bilin
import Mathlib.Tactic.Module
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Paired correlations

For iid whites x, y we use
```
 L=(x, x), R=(y, -y), Z=(L+R)/√2
```
(Z has the base measure). We study correlations between standard
quantities (at Z) and paired quantities (at L). For a quadratic map q:
```
 2 E[q(Z) | x] = q(L) - E q(L) + 2 E q(Z)
```
This identity will be used both for q = charge and for q = central
optimizer component.
Also computes compression averages of homogeneous quantities and proves
the penalty bound for initial data.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped OAI.NumberTheory.BSD.GFrame.Studio.Fast
namespace OAI.NumberTheory.BSD.GFrame
open MeasureTheory
open scoped RealInnerProductSpace

variable {ι : Type*}

def twin (x : ι → ℝ) : Pair ι := (x, x)
def twinOpp (x : ι → ℝ) : Pair ι := (x, -x)
def mix45 (x : Pair ι) : Pair ι :=
  (√2)⁻¹ • (twin x.1 + twinOpp x.2)

variable [Fintype ι]

@[fun_prop] lemma slow_twin : Slow (twin (ι := ι)) := by unfold twin; fun_prop
@[fun_prop] lemma slow_twinOpp : Slow (twinOpp (ι := ι)) := by unfold twinOpp; fun_prop
@[fun_prop] lemma slow_mix45 : Slow (mix45 (ι := ι)) := by unfold mix45; fun_prop

lemma mp_mix45 : MeasurePreserving mix45 (base ι) (base ι) := by
  let r := (√2)⁻¹
  have hr : r^2 + r^2 = 1 := by
    norm_num [r, inv_pow]
  have e : (mix45 (ι := ι)) = fun z =>
      (r • z.1 + r • z.2, r • z.1 + (-r) • z.2) := by
    funext z
    ext <;> simp [mix45, twin, twinOpp, r, smul_add]
  rw [e]
  exact gaussian_mix_pair (white ι) hr (by rw [neg_sq]; exact hr) (by ring)

section
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {q : Pair ι → U}

lemma Quad.av_mix (hq : Quad q) (x : ι → ℝ) :
    (2 : ℝ) • av (white ι) (fun y => q (mix45 (x, y))) =
      q (twin x) + av (white ι) (fun y => q (twinOpp y)) := by
  rw [two_smul]
  nth_rw 2 [← av_comp (gaussian_neg (white ι)) (fun y => q (mix45 (x, y)))
    (hq.slow.comp (by fun_prop))]
  rw [← av_add, ← av_const (white ι) (q (twin x)), ← av_add]
  refine av_congr fun y => ?_
  have e : twinOpp (-y) = -twinOpp y := rfl
  simp only [mix45, e, ← sub_eq_add_neg, hq.map_smul, ← smul_add, hq.parallelogram,
    inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  module

lemma Quad.av_twinOpp (hq : Quad q) :
    av (white ι) (fun y => q (twinOpp y)) =
      (2 : ℝ) • av (base ι) q - av (white ι) (fun x => q (twin x)) := by
  rw [← av_comp mp_mix45 q hq.slow, av_fubini _ (hq.slow.comp slow_mix45), ← av_smul]
  simp only [hq.av_mix, av_add, av_const, add_sub_cancel_left]

lemma Quad.correlate (hq : Quad q) (b : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (p : (ι → ℝ) → U)
    (hp : Slow p := by fun_prop) :
    2 * av (base ι) (fun z => b (q (mix45 z)) (p z.1)) =
      av (white ι) (fun x => b (q (twin x)) (p x)) +
      b ((2 : ℝ) • av (base ι) q - av (white ι) (fun x => q (twin x))) (av (white ι) p) := by
  rw [av_fubini _ (Slow.bilin b (hq.slow.comp slow_mix45) (hp.comp (by fun_prop))),
    ← av_const_mul, ← hq.av_twinOpp, ← av_lm _ _ p, ← av_add]
  refine av_congr fun x => ?_
  dsimp only
  rw [av_lm₂, ← smul_eq_mul, ← LinearMap.smul_apply, ← _root_.map_smul, hq.av_mix,
    map_add, LinearMap.add_apply]

end

section
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

lemma inner_le_err {η : ℝ} (hη : 0 < η) (x y : U) :
    ⟪x, y⟫ ≤ (1+η) * ‖y‖^2 + η⁻¹ * ‖x-y‖^2 := by
  have h := real_inner_le_norm (x-y) y
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
  cash only [h, hη, sq_nonneg (η * ‖y‖ - ‖x-y‖)]

lemma inner_shift_le (x p r : U) :
    ⟪(2:ℝ) • r - x, p⟫ ≤ 2*‖r‖^2 + ‖x-p‖^2 := by
  have h := real_inner_le_norm r p
  have i := real_inner_le_norm (p-x) p
  rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_rev] at i
  rw [inner_sub_left, real_inner_smul_left]
  cash only [h, i, sq_nonneg (2*‖r‖ - ‖p‖), sq_nonneg (‖x-p‖ - ‖p‖)]

variable [FiniteDimensional ℝ U] {q : Pair ι → U}

lemma Quad.correlate_le (hq : Quad q) {η : ℝ} (hη : 0 < η)
    {p : (ι → ℝ) → U} (hp : Slow p) :
    2 * av (base ι) (fun z => ⟪q (mix45 z), p z.1⟫) ≤
      (1+η) * av (white ι) (fun x => ‖p x‖^2) + 2 * ‖av (base ι) q‖^2 +
      (1+η⁻¹) * av (white ι) (fun x => ‖q (twin x)-p x‖^2) := by
  refine (hq.correlate (innerₗ _) p hp).le.trans ?_
  have sq := hq.slow
  have hi := av_mono' (white ι) _ _ (fun x => inner_le_err hη (q (twin x)) (p x))
  rw [av_add, av_const_mul, av_const_mul] at hi
  refine (add_le_add hi (inner_shift_le ..)).trans ?_
  rw [← av_sub]
  exact (add_le_add le_rfl (add_le_add le_rfl (norm_av_sq_le
    ((sq.comp slow_twin).sub hp)))).trans_eq (by ring)
end

namespace Bench

variable (B : Bench)

/-- Paired energy. -/
def energyP := av (white B.ι) fun x => wnorm B.w (B.c (twin x)) ^ 2

/-- Squared norm of paired mean. -/
def bias := wnorm B.w (av (white B.ι) (fun x => B.c (twin x))) ^ 2

lemma bias_nonneg : 0 ≤ B.bias := sq_nonneg _

lemma energyP_cross :
    B.energyP - B.bias = 2 * av (base B.ι) (fun z =>
      wdot B.w (B.c (mix45 z)) (B.c (twin z.1))) := by
  simp only [energyP, bias, wnorm_sq B.w_nonneg]
  refine Eq.trans ?_ (B.quad_c.correlate (wdotBilin B.w)
    (fun x => B.c (twin x)) (B.slow_c.comp slow_twin)).symm
  rw [B.av_c, smul_zero, zero_sub, map_neg, LinearMap.neg_apply, sub_eq_add_neg]
  rfl

/-- If we have an upper bound on charge pairings, deduce a paired energy bound.
The upper bound may include another cross-term `h`. -/
lemma cross {h : Pair B.ι → (B.ι → ℝ) → ℝ}
    {e : Pair B.ι → ℝ} {f : (B.ι → ℝ) → ℝ}
    (he : Slow e) (hf : Slow f)
    (hh : Slow (fun z : Pair B.ι => h (mix45 z) z.1))
    (hb : ∀ z x, wdot B.w (B.c z) (B.c (twin x)) ≤ h z x + e z + f x) :
    B.energyP - B.bias ≤ 2 * av (base B.ι) (fun z => h (mix45 z) z.1)
      + 2 * av (base B.ι) e + 2 * av (white B.ι) f := by
  rw [B.energyP_cross, ← mul_add, ← mul_add,
    ← av_comp mp_mix45 e he,
    ← av_comp (ν := base B.ι) measurePreserving_fst f hf, ← av_add, ← av_add]
  exact mul_le_mul_of_nonneg_left (av_mono (fun z => hb (mix45 z) z.1) (by fun_prop)
    ((hh.add (he.comp slow_mix45)).add (hf.comp (by fun_prop)))) (by norm_num)

lemma energyP_le : B.energyP ≤ 4 * B.energy + 2 * B.bias := by
  have bound z x :
      wdot B.w (B.c z) (B.c (twin x)) ≤
        0 + wnorm B.w (B.c z)^2 + wnorm B.w (B.c (twin x))^2 / 4 := by
    refine (wdot_le B.w_nonneg ..).trans ?_
    linarith [sq_nonneg (wnorm B.w (B.c z) - wnorm B.w (B.c (twin x))/2)]
  have h := B.cross (by fun_prop) (by fun_prop) (by fun_prop) bound
  rw [av_zero, av_div_const] at h
  unfold energyP at *
  unfold energy
  linarith

end Bench

/-!
## Compression averages

At fixed input, a random shrink yields base Gaussian scaled
separately on the halves. After averaging over either paired or
standard inputs, we thus only pay radial factors, tending to one.
-/

open Filter
open scoped Topology

variable {m : ℕ}

def radius (x : Fin m → ℝ) := (√(m:ℝ))⁻¹ * √(x ⬝ᵥ x)

lemma radius_nonneg (x : Fin m → ℝ) : 0 ≤ radius x := by unfold radius; positivity

@[fun_prop] lemma slow_radius : Slow (radius (m := m)) := by
  unfold radius dotProduct; fun_prop

def radial (m k : ℕ) := av (white (Fin m)) (fun x => radius x ^ (2*k))

lemma radial_nonneg (m k) : 0 ≤ radial m k :=
  av_nonneg (fun x => pow_nonneg (radius_nonneg x) _) (slow_radius.pow _)

lemma radial_eq (m k) :
    radial m k = av (white (Fin m)) (fun x => (dotProduct x x / m)^k) := by
  unfold radial radius
  exact av_congr fun x => by
    rw [pow_mul, mul_pow, inv_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ m),
      Real.sq_sqrt (show 0 ≤ x ⬝ᵥ x from dotProduct_star_self_nonneg x), ← div_eq_inv_mul]

lemma radial_one (hm : 0 < m) : radial m 1 = 1 := by
  have : (m:ℝ) ≠ 0 := by positivity
  simp [radial_eq, av_white_dot, this]

lemma tendsto_radial (k) : Tendsto (fun m => radial m k) atTop (𝓝 1) := by
  simp_rw [radial_eq]; exact tendsto_white_radial k

lemma radial_two_ge (hm : 0 < m) : 1 ≤ radial m 2 := by
  have h := sq_av_le (μ := white (Fin m)) (slow_radius.pow 2)
  simp only [← pow_mul] at h
  change radial m 1 ^ 2 ≤ radial m 2 at h
  rwa [radial_one hm, one_pow] at h

@[fun_prop] lemma slow_shrink {X : Type*} [PseudoMetricSpace X]
    {f : X → Frame ι m} {s : X → Pair (Fin m)} (hf : Slow f) (hs : Slow s) :
    Slow (fun x => (shrink (f x)).map (s x)) := by
  simp_rw [shrink_map]; fun_prop

lemma shrink_law (s : Pair (Fin m)) (p : Pair ι → ℝ) (hp : Slow p) :
    av (cols ι m) (fun F => p ((shrink F).map s)) =
      av (base ι) (fun z => p (radius s.1 • z.1, radius s.2 • z.2)) := by
  simp only [shrink_map]
  rw [av_identDistrib (run_law ι s) (fun u => p ((√(m:ℝ))⁻¹ • u))]
  simp only [radius, mul_smul]
  rfl

lemma shrink_paired {p : Pair ι → ℝ} (hp : Slow p)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ z, p (a • z) = a ^ 4 * p z) :
    av (cols ι m) (fun F => av (white (Fin m)) (fun x => p ((shrink F).map (twin x)))) =
      radial m 2 * av (base ι) p := by
  rw [av_swap _, radial, ← av_mul_const]
  exact av_congr fun x => by
    rw [shrink_law (twin x) _ hp, ← av_const_mul]
    exact av_congr fun _ => hg _ (radius_nonneg x) _

namespace Bench

variable (B : Bench)

lemma shrink_av (m k : ℕ) {p : (B.Lane → ℝ) → ℝ} (hp : Slow p)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v, p (a • v) = a ^ (2*k) * p v) :
    av (cols B.ι m) (fun F => av (base (Fin m)) (fun z => p (B.c ((shrink F).map z)))) =
      radial m k ^ 2 * av (base B.ι) (fun z => p (B.c z)) := by
  rw [av_swap _]
  simp_rw [shrink_law _ (fun z => p (B.c z)) (hp.comp B.slow_c), B.c_scale,
    hg _ (mul_nonneg (radius_nonneg _) (radius_nonneg _)), av_const_mul]
  rw [av_mul_const, av_fubini _]
  simp_rw [mul_pow, av_const_mul, av_mul_const, sq]
  rfl

lemma compress_av (hm : 0 < m) {p : (B.Lane → ℝ) → ℝ} (hp : Slow p)
    (hg : ∀ a : ℝ, 0 ≤ a → ∀ v, p (a • v) = a ^ 2 * p v) :
    av (cols B.ι m) (fun F => av (base (Fin m)) (fun z => p ((B.compress F).c z))) =
      av (base B.ι) (fun z => p (B.c z)) :=
  (B.shrink_av m 1 hp hg).trans (by rw [radial_one hm, one_pow, one_mul])

lemma compress_moment (m k : ℕ) :
    av (cols B.ι m) (fun F => (B.compress F).moment k) = radial m k ^ 2 * B.moment k := by
  refine B.shrink_av (p := fun v => ∑ i, B.w i * v i ^ (2*k)) m k (by fun_prop) fun a _ v => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma compress_energy (hm : 0 < m) :
    av (cols B.ι m) (fun F => (B.compress F).energy) = B.energy := by
  simp_rw [← moment_one, compress_moment, radial_one hm, one_pow, one_mul]

lemma slow_penalty (m n : ℕ) : Slow (fun F : Frame B.ι m => (B.compress F).penalty n) := by
  change Slow (fun F : Frame B.ι m => ∑ k ∈ Finset.Icc 1 (n+2),
    av (base (Fin m)) (fun z => ∑ i, B.w i * B.c ((shrink F).map z) i ^ (2*k)) / denom k)
  fun_prop

lemma eventually_penalty (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ A : Bench, av (cols A.ι m) (fun F => (A.compress F).penalty n)
        ≤ (1+ε) * A.penalty n := by
  have h : ∀ᶠ m in atTop, ∀ k ≤ n+2, radial m k ^ 2 ≤ 1+ε := by
    refine (eventually_all_finite (Set.finite_Iic _)).mpr fun k _ => ?_
    exact ((tendsto_radial k).pow 2).eventually (eventually_le_nhds (by simpa))
  refine h.mono fun m hm A => ?_
  simp only [penalty, av_sum, av_div_const, compress_moment, Finset.mul_sum, mul_div_assoc]
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (hm k (Finset.mem_Icc.mp hk).2) (A.penalty_term_nonneg k)

lemma energy_points [DecidableEq B.ι] :
    B.energy = ∑ i, ∑ j, wnorm B.w (B.c (Pi.single i 1, Pi.single j 1)) ^ 2 := by
  simp only [energy, ← norm_wEuclidean B.w_nonneg]
  exact av_white_prod_bilin_norm_sq (B.cxy.compr₂ (wEuclidean B.w))

lemma paired_mean [DecidableEq B.ι] :
    av (white B.ι) (fun x => B.c (twin x)) = ∑ i, B.c (Pi.single i 1, Pi.single i 1) :=
  av_white_eq_sum (LinearMap.BilinMap.toQuadraticMap B.cxy)

variable (F : Frame B.ι m)

lemma C_single (i j : Fin m) :
    B.C F (Matrix.single i j 1) = B.c ((F i).1, (F j).2) := by
  simp [C_apply, Matrix.single, ite_and]

lemma hs (hm : 0 < m) :
    ∑ i, ∑ j, wnorm B.w (B.C F (Matrix.single i j 1)) ^ 2 =
      (m:ℝ)^2 * (B.compress F).energy := by
  rw [energy_points, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C_single, compress_c]
  change _ = _ * wnorm B.w _ ^ 2
  have : (m:ℝ) ≠ 0 := by positivity
  simp [run_def, Pi.single_apply, wnorm_smul B.w_nonneg, mul_pow, this]

lemma compress_bias :
    (B.compress F).bias = ((m:ℝ)⁻¹ * wnorm B.w (B.C F 1))^2 := by
  rw [bias, paired_mean]
  simp_rw [compress_c, run_diag_single, ← Finset.smul_sum]
  rw [C_one]
  change wnorm B.w _ ^ 2 = _
  simp [wnorm_smul B.w_nonneg]

lemma slow_C (A : Matrix (Fin m) (Fin m) ℝ) :
    Slow (fun F : Frame B.ι m => B.C F A) := by
  simp_rw [C_apply]; fun_prop

lemma slow_bias : Slow (fun F : Frame B.ι m => (B.compress F).bias) := by
  simp_rw [compress_bias]
  exact ((Slow.const _).mul (slow_wnorm (Slow.const _) (B.slow_C 1))).pow _

lemma av_C_one :
    av (cols B.ι m) (fun F => wnorm B.w (B.C F 1) ^ 2) = m * B.energy := by
  simp only [C_one, energy, wnorm_sq B.w_nonneg]
  rw [show (m:ℝ) * _ = ∑ _i : Fin m, av (base B.ι) (fun z => wdot B.w (B.c z) (B.c z))
    from by simp]
  exact av_bilin_sum_pi (fun _ : Fin m => base B.ι) (wdotBilin B.w)
    (fun _ => B.c) (fun _ => B.c) (fun _ => B.av_c) (fun _ => B.slow_c) (fun _ => B.slow_c)

lemma av_bias (hm : 0 < m) :
    m * av (cols B.ι m) (fun F => (B.compress F).bias) = B.energy := by
  simp only [compress_bias, mul_pow, av_const_mul, av_C_one]
  have : (m:ℝ) ≠ 0 := by positivity
  field_simp

lemma penalty_bound
    (h : ∀ i, av (base B.ι) (fun z => B.c z i ^ 2) ≤ 4) (n : ℕ) :
    B.penalty n ≤ 2 := by
  have bound k : B.moment k / denom k ≤ (1/4)^k := by
    refine (div_le_iff₀ (denom_pos _)).mpr (B.moment_le k fun i => ?_)
    have h₁ :
        av (base B.ι) (fun z => ‖B.c z i‖ ^ (2*k)) ≤
          ((2*k)^2 * av (base B.ι) (fun z => ‖B.c z i‖ ^ 2)) ^ k :=
      gaussian_bilin_moment (white B.ι) (white B.ι) (B.cxy.compr₂ (LinearMap.proj i)) k
    simp only [Real.norm_eq_abs, (even_two_mul k).pow_abs, sq_abs] at h₁
    rw [denom, pow_mul, ← mul_pow, show 1/4 * (8*(k:ℝ))^2 = (2*k)^2 * 4 by ring]
    exact h₁.trans (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (av_sq_nonneg (B.slow_c.eval i)))
      (mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)) k)
  have sub : Finset.Icc 1 (n+2) ⊆ Finset.range (n+3) :=
    fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  unfold penalty
  refine (Finset.sum_le_sum (fun k _ => bound k)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans ?_)
  rw [geom_sum_eq (by norm_num : (1:ℝ)/4 ≠ 1)]
  cash only [show (0:ℝ) ≤ (1/4)^(n+3) by positivity]

end Bench

/-!
## Orthogonal charges

An orthogonal pair of charges has first law that of a standard charge,
independent of the second. Used to make defects small.
-/

open scoped Matrix
open ProbabilityTheory

abbrev Coin (m : ℕ) := Matrix (Fin m) (Fin m) ℝ

def SplitPair (A D : Coin m) : Prop :=
  ∃ u v : Fin m → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧
    A = Matrix.vecMulVec u v ∧ Dᵀ *ᵥ u = 0 ∧ D *ᵥ v = 0

lemma split_rows (u : Fin m → ℝ) (D : Coin m) (h : Dᵀ *ᵥ u = 0) :
    D = ∑ i, Matrix.vecMulVec (Pi.single i 1 - u i • u) (D i) := by
  ext j k
  have h' : ∑ i, D i k * u i = 0 := congrFun h k
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply, sub_mul, Finset.sum_sub_distrib,
    show ∀ i, u i * u j * D i k = D i k * u i * u j from fun _ => by ring,
    ← Finset.sum_mul, h']

lemma independent_C (B : Bench) {u v : Fin m → ℝ} {D : Coin m} (hu : u ⬝ᵥ u = 1)
    (h : Dᵀ *ᵥ u = 0) (g : D *ᵥ v = 0) :
    IndepFun (fun F => run F (u, v)) (fun F => B.C F D) (cols B.ι m) := by
  let s i := (Pi.single i 1 - u i • u, D i)
  have hi := indep_run_family B.ι (u, v) s
    (fun i => by simp [s, dotProduct_sub, dotProduct_smul, hu])
    (fun i => (dotProduct_comm v (D i)).trans (congrFun g i))
  rw [split_rows u D h]
  simp only [map_sum, B.C_vecMulVec]
  exact hi.comp measurable_id
    (show Continuous (fun x : Fin m → Pair B.ι => ∑ i, B.c (x i)) from by fun_prop).measurable

lemma SplitPair.av_charge {A D : Coin m} (h : SplitPair A D) (B : Bench)
    (p : (B.Lane → ℝ) × (B.Lane → ℝ) → ℝ) (hp : Slow p) :
    av (cols B.ι m) (fun F => p (B.C F A, B.C F D)) =
      av (cols B.ι m) (fun F => av (base B.ι) (fun z => p (B.c z, B.C F D))) := by
  obtain ⟨u, v, hu, hv, rfl, h₁, h₂⟩ := h
  simp only [B.C_vecMulVec]
  have hs := B.slow_C D
  rw [av_indep (independent_C B hu h₁ h₂) (fun z y => p (B.c z, y)),
    av_fubini_symm _ (hp.comp ((B.slow_c.comp (by fun_prop)).prodMk (hs.comp (by fun_prop))))]
  exact av_congr fun F => av_comp (mp_run B.ι (u, v) hu hv)
    (fun z => p (B.c z, B.C F D)) (hp.comp (B.slow_c.prodMk (Slow.const _)))

lemma split_single {i : Fin m} {S : Finset (Fin m)} (hi : i ∉ S)
    {r : ℝ} (hr : r ^ 2 = 1) :
    SplitPair (r • Matrix.single i i 1) (r • ∑ j ∈ S, Matrix.single j j 1) := by
  have annihilate (a : ℝ) :
      (r • ∑ j ∈ S, Matrix.single j j 1) *ᵥ Pi.single i a = 0 := by
    rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    rw [Finset.sum_eq_zero, smul_zero]
    intro j hj
    rw [Matrix.single_mulVec, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi), mul_zero]
    exact Function.update_eq_self ..
  refine ⟨Pi.single i 1, Pi.single i r, by simp, by simpa [sq] using hr, ?_, ?_, annihilate _⟩
  · ext j k
    by_cases hj : j = i
    · simp [Matrix.vecMulVec_apply, Matrix.single, Pi.single_apply, hj, eq_comm]
    · simp [Matrix.vecMulVec_apply, Matrix.single, Pi.single_apply, hj, Ne.symm hj]
  · simpa only [Matrix.transpose_smul, Matrix.transpose_sum, Matrix.transpose_single]
      using annihilate 1

/-- Net lemma for cheap events indexed by orthogonal pairs. -/
lemma Cheap.net {X : Type*} [PseudoMetricSpace X] {D : Set X} (hD : TotallyBounded D)
    {κ H : ℝ} (f : (B : Bench) → B.State → Frame B.ι m → X → ℝ)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (cheap : ∀ x ∈ D, Cheap κ H m (fun B s F => f B s F x ≤ ε/2))
    {P : (B : Bench) → B.State → Frame B.ι m → Prop}
    (lip : ∀ B s F, P B s F → ∀ x ∈ D, ∀ y ∈ D, f B s F x ≤ f B s F y + L * dist x y) :
    Cheap κ H m (fun B s F => P B s F → ∀ x ∈ D, f B s F x ≤ ε) := by
  obtain ⟨t, ts, tf, tc⟩ := Metric.finite_approx_of_totallyBounded hD (ε/2/L) (by positivity)
  have := tf.fintype
  have c : Cheap κ H m (fun B s F => ∀ y : t, f B s F y ≤ ε/2) :=
    Cheap.all fun y => cheap y (ts y.property)
  refine c.mono fun B s F h hp x hx => ?_
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (tc hx)
  exact (lip B s F hp x hx y (ts hy)).trans ((add_le_add (h ⟨y, hy⟩)
    ((lt_div_iff₀' hL).mp hd).le).trans (add_halves ε).le)

end OAI.NumberTheory.BSD.GFrame
