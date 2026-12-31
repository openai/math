module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Cplx
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tensor interpolation

For fixed dimension use tensor grid on the unit torus.
Uniformly bounded reconstruction operator on the half-sized polydisk, with
geometric precision on functions holomorphic and bounded on a larger disk.
The samples and reconstruction functionals are efficiently computable.

Proof of error: exactness on low-degree polynomials + high-order Schwarz lemma.
Scale *all* sample nodes and evaluation point along with one complex parameter.
The discrepancy on applying the scaled interpolation to a holomorphic function
vanishes to high order as the grid collapses to a point.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter Finset Metric
open scoped Topology Real

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {d : ℕ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace Interp

variable {n : ℕ}

private def ζ (n : ℕ) := Complex.exp (2 * π * Complex.I / n)

private def root (i : Fin n) := ζ n ^ i.val

private def weight (n : ℕ) (z x : ℂ) :=
  (n : ℂ)⁻¹ * ∑ k ∈ range n, (z / x) ^ k

/-- The sampling grid. -/
def sample (d n : ℕ) (i : Fin (n ^ d)) : Fin d → ℂ :=
  fun j => root (finFunctionFinEquiv.symm i j)

private def coeff (z : Fin d → ℂ) (i : Fin (n ^ d)) :=
  ∏ j, weight n (z j) (sample d n i j)

/-- Reconstruction from samples. -/
def map (n : ℕ) (z : Fin d → ℂ) : (Fin (n ^ d) → F) →L[ℂ] F :=
  ∑ i, coeff z i • ContinuousLinearMap.proj i

theorem norm_sample_apply (d n : ℕ) (i : Fin (n ^ d)) (j : Fin d) :
    ‖sample d n i j‖ = 1 := by
  unfold sample root ζ
  rw [norm_pow, Complex.norm_exp]
  simp

theorem norm_sample_le (d n : ℕ) (i : Fin (n ^ d)) :
    ‖sample d n i‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => (norm_sample_apply ..).le

theorem analytic_map (n : ℕ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (map (F := F) n) z := by
  unfold map
  simp only [coeff, weight, div_eq_mul_inv]
  apply analyticAt_fun_sum; intro i _
  refine AnalyticAt.fun_smul ?_ analyticAt_const
  apply analyticAt_fun_prod; intro j _
  apply analyticAt_const.fun_mul
  apply analyticAt_fun_sum; intro k _
  apply AnalyticAt.fun_pow
  refine AnalyticAt.fun_mul ?_ analyticAt_const
  exact (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _

private theorem map_apply (z : Fin d → ℂ) (w : Fin (n ^ d) → F) :
    map n z w = ∑ i, coeff z i • w i := by
  rw [map, _root_.sum_apply]; rfl

private theorem coeff_bound {z : Fin d → ℂ} (hz : ‖z‖ ≤ 1 / 2) (i : Fin (n ^ d)) :
    ‖coeff z i‖ ≤ ((n : ℝ)⁻¹ * 2) ^ d := by
  calc
    _ ≤ ∏ _j : Fin d, ((n : ℝ)⁻¹ * 2) := by
      rw [coeff, norm_prod]
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      rw [weight, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply le_trans (b := ∑ k ∈ range n, (1 / 2 : ℝ) ^ k)
      · refine norm_sum_le_of_le _ fun k _ => ?_
        rw [norm_pow, norm_div, norm_sample_apply, div_one]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans hz) _
      rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
      linarith [show 0 ≤ (1 / 2 : ℝ) ^ n by positivity]
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

theorem norm_map_le (n : ℕ) {z : Fin d → ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖map (F := F) n z‖ ≤ 2 ^ d := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [map_apply]
  calc
    _ ≤ ∑ _i : Fin (n ^ d), ((n : ℝ)⁻¹ * 2) ^ d * ‖w‖ := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul (coeff_bound hz _) (norm_le_pi_norm ..) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        ← mul_assoc, ← mul_pow, ← mul_assoc]
      gcongr
      exact mul_le_of_le_one_left (by norm_num) mul_inv_le_one

/-! ### Polynomial exactness -/

private theorem exact_pow (z : ℂ) {k : ℕ} (hk : k < n) :
    ∑ i : Fin n, weight n z (root i) * root i ^ k = z ^ k := by
  have hn := (Nat.zero_lt_of_lt hk).ne'
  have hζ : IsPrimitiveRoot (ζ n) n := Complex.isPrimitiveRoot_exp _ hn
  have hnz (l : ℕ) := pow_ne_zero l (hζ.ne_zero hn)
  unfold weight
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  have h (l : ℕ) (i : Fin n) : (z / root i) ^ l * root i ^ k =
      z ^ l * ((ζ n ^ k) / (ζ n ^ l)) ^ i.val := by
    rw [div_pow, div_mul_eq_mul_div, mul_div_assoc, div_pow, root,
      pow_right_comm (ζ n) i.val k, pow_right_comm (ζ n) i.val l]
  simp only [h, ← mul_sum]
  rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
  · simp only [div_self (hnz k), one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    rw [mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), mul_one]
  · intro l hl hne
    have h1 : ζ n ^ k / ζ n ^ l ≠ 1 :=
      mt (div_eq_one_iff_eq (hnz l)).mp (mt (hζ.pow_inj hk (mem_range.mp hl)) hne.symm)
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq h1, div_pow,
      pow_right_comm _ k n, pow_right_comm _ l n, hζ.pow_eq_one, one_pow, one_pow,
      div_one, sub_self, zero_div, mul_zero]

private theorem exact_mono {k : ℕ} (hk : k < n) (p : Fin k → Fin d) (z : Fin d → ℂ) :
    ∑ i, coeff z i * ∏ a, sample d n i (p a) = ∏ a, z (p a) := by
  let e j := #{a | p a = j}
  have he (j) : e j < n := by
    refine lt_of_le_of_lt ((card_filter_le ..).trans_eq ?_) hk
    rw [card_univ, Fintype.card_fin]
  have hp (x : Fin d → ℂ) : ∏ a, x (p a) = ∏ j, x j ^ e j := by
    rw [← prod_fiberwise_of_maps_to (g := p) (fun a _ => mem_univ (p a))]
    unfold e
    refine prod_congr rfl fun j _ => ?_
    rw [← prod_const]; exact prod_congr rfl fun a ha => congrArg x (mem_filter.mp ha).2
  simp only [hp, coeff, ← prod_mul_distrib]
  let w j (i : Fin n) := weight n (z j) (root i) * root i ^ e j
  calc
    _ = ∑ u : Fin d → Fin n, ∏ j, w j (u j) :=
      finFunctionFinEquiv.symm.sum_comp (fun u => ∏ j, w j (u j))
    _ = _ := by
      rw [← Fintype.prod_sum]
      exact prod_congr rfl fun j _ => exact_pow _ (he j)

private theorem exact_ml {k : ℕ} (hk : k < n) (z : Fin d → ℂ)
    (A : (Fin d → ℂ) [×k]→L[ℂ] F) (t : ℂ) :
    ∑ i, coeff z i • A (fun _ => t • sample d n i) = A (fun _ => t • z) := by
  let e j : Fin d → ℂ := Pi.single j t
  have expand (x : Fin d → ℂ) : A (fun _ => t • x) =
      ∑ p : Fin k → Fin d, (∏ a, x (p a)) • A (fun a => e (p a)) := by
    have hx : t • x = ∑ j, x j • e j := by
      rw [← univ_sum_single (t • x)]
      exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul,
        mul_comm, ← smul_eq_mul, Pi.single_smul]
    rw [hx, A.map_sum]
    exact sum_congr rfl fun p _ => A.map_smul_univ _ _
  simp only [expand, smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [← sum_smul, exact_mono hk]

private theorem exact_partial (z : Fin d → ℂ) (p : FormalMultilinearSeries ℂ (Fin d → ℂ) F)
    (t : ℂ) :
    map n z (fun i => p.partialSum n (t • sample d n i)) = p.partialSum n (t • z) := by
  rw [map_apply]; simp only [FormalMultilinearSeries.partialSum, smul_sum]; rw [sum_comm]
  exact sum_congr rfl fun k hk => exact_ml (mem_range.mp hk) ..

/-! ### Error by Schwarz's lemma -/

open Asymptotics

private theorem schwarz {g : ℂ → F} {M : ℝ}
    (hg : DifferentiableOn ℂ g (ball 0 2))
    (hb : ∀ t ∈ ball 0 2, ‖g t‖ ≤ M)
    (ho : g =O[𝓝 0] fun t => ‖t‖ ^ n) :
    ‖g 1‖ ≤ M * (1 / 2) ^ n := by
  have h1 : (1 : ℂ) ∈ ball 0 2 := by simp
  cases n with
  | zero => rw [pow_zero, mul_one]; exact hb _ h1
  | succ n =>
    have h0 : g 0 = 0 := by
      obtain ⟨c, hc⟩ := ho.bound
      simpa using hc.self_of_nhds
    suffices dist (g 1) (g 0) ≤ M * (dist (1 : ℂ) 0 / 2) ^ (n + 1) by
      rw [h0, dist_zero_right, dist_zero_right, norm_one] at this
      exact this
    refine Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hg ?_ ?_ h1
    · simpa only [Set.MapsTo, h0, mem_closedBall, dist_zero_right] using hb
    · simp only [h0, sub_zero]
      apply ho.trans_isLittleO
      exact (isLittleO_pow_pow (Nat.lt_succ_self n)).comp_tendsto
        (by simpa using (continuous_norm.tendsto (0 : ℂ)))

private theorem error_bigO {f : (Fin d → ℂ) → F} (hf : AnalyticAt ℂ f 0) (z : Fin d → ℂ) :
    (fun t : ℂ => map n z (fun i => f (t • sample d n i)) - f (t • z))
      =O[𝓝 0] fun t => ‖t‖ ^ n := by
  obtain ⟨p, hp⟩ := hf
  have h (x : Fin d → ℂ) :
      (fun t : ℂ => f (t • x) - p.partialSum n (t • x)) =O[𝓝 0] fun t => ‖t‖ ^ n := by
    have ht : Tendsto (fun t : ℂ => t • x) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℂ => t • x) from
        continuous_id'.smul continuous_const).tendsto 0
    have h' := (hp.isBigO_sub_partialSum_pow n).comp_tendsto ht
    simp only [Function.comp_def, zero_add, norm_smul, mul_pow] at h'
    apply h'.trans
    exact ((isBigO_refl _ _).const_mul_left (‖x‖ ^ n)).congr_left (fun _ => mul_comm ..)
  have he : (fun t : ℂ => (fun i => f (t • sample d n i)) -
      (fun i => p.partialSum n (t • sample d n i))) =O[𝓝 0] fun t => ‖t‖ ^ n :=
    isBigO_pi.mpr fun _ => h _
  apply ((((map (F := F) n z).isBigO_comp _ _).trans he).sub (h z)).congr_left
  intro t
  rw [map_sub, exact_partial, sub_sub_sub_cancel_right]

theorem error (n : ℕ) {f : (Fin d → ℂ) → F} {M : ℝ}
    (hf : HolBound 2 f 0 M) {z : Fin d → ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    dist (map n z (fun i => f (sample d n i))) (f z) ≤ 16 ^ d * M * (1 / 2) ^ n := by
  have h0 : (0 : Fin d → ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  have hM := (norm_nonneg _).trans (hf.bound _ h0)
  rcases d.eq_zero_or_pos with h | hd
  · subst d
    have hs (i) : sample 0 n i = z := Subsingleton.elim ..
    rw [map_apply]
    simp only [coeff, hs, prod_of_isEmpty, one_smul, sum_const, card_univ, Fintype.card_fin,
      pow_zero, dist_self]
    positivity
  have hm {x : Fin d → ℂ} (hx : ‖x‖ ≤ 1) :
      Set.MapsTo (fun t : ℂ => t • x) (ball 0 2) (ball 0 2) := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ht ⊢
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt ht
  have hz' := hz.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  suffices ‖map n z (fun i => f ((1 : ℂ) • sample d n i)) - f ((1 : ℂ) • z)‖ ≤
      16 ^ d * M * (1 / 2) ^ n by simpa only [one_smul, dist_eq_norm]
  refine schwarz ?_ ?_ (error_bigO (hf.analytic _ h0) z)
  · have h {x : Fin d → ℂ} (hx : ‖x‖ ≤ 1) :
        DifferentiableOn ℂ (fun t : ℂ => f (t • x)) (ball 0 2) := by
      apply hf.analytic.differentiableOn.comp _ (hm hx)
      intro t _
      exact (analyticAt_id.fun_smul analyticAt_const).differentiableAt.differentiableWithinAt
    have hi : DifferentiableOn ℂ (fun (t : ℂ) i => f (t • sample d n i)) (ball 0 2) :=
      differentiableOn_pi.mpr fun _ => h (norm_sample_le ..)
    exact ((map (F := F) n z).differentiable.comp_differentiableOn hi).sub (h hz')
  intro t ht
  calc
    _ ≤ 2 ^ d * M + M := by
      apply (norm_sub_le ..).trans
      refine add_le_add ?_ (hf.bound _ (hm hz' ht))
      apply ((map (F := F) n z).le_of_opNorm_le (norm_map_le (F := F) n hz) _).trans
      exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hM).mpr fun _ =>
        hf.bound _ (hm (norm_sample_le ..) ht)) (by positivity)
    _ ≤ _ := by
      rw [← add_one_mul]
      apply mul_le_mul_of_nonneg_right _ hM
      calc
        (2 : ℝ) ^ d + 1 ≤ 2 ^ (d + 1) := by
          rw [pow_succ]; linarith [one_le_pow₀ (n := d) (by norm_num : (1 : ℝ) ≤ 2)]
        _ ≤ 2 ^ (4 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 16 ^ d := by rw [pow_mul]; norm_num

end Interp

/-! ### Computability -/

open Interp

@[nc] theorem RunsR.interp_sample {n : α → ℕ} {i : ∀ a, Fin (n a ^ d)}
    (hn : Runs m C n) (hp : C.Poly n) (hi : Runs m C (fun a => (i a).val)) :
    RunsR m C (fun a => Interp.sample d (n a) (i a)) := by
  have hζ : RunsR m C (fun a => ζ (n a)) := by
    have h : RunsR m C (fun a => 2 * π * (n a : ℝ)⁻¹) :=
      .mul (.mul (by nc) real_pi) (RunsQ.natCast hn).inv.runsR
    apply h.cexp_I.congr
    refine Eventually.of_forall fun a => ?_
    simp only [ζ, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_mul_inv]
    rw [mul_right_comm]
  unfold sample root
  apply RunsR.pi
  intro j
  apply hζ.pow_nat
  · exact (hi.div (hn.pow (.const j.val) (.const _))).mod hn
  · exact hp.mono (Eventually.of_forall fun _ => (Fin.isLt _).le)

@[nc] theorem RunsR.interp_map [NormedSpace ℝ F] [Coord F] [NCComplex F]
    {n : α → ℕ} {z : α → Fin d → ℂ} {w : ∀ a, Fin (n a ^ d) → F}
    (hn : Runs m C n) (hp : C.Poly n)
    (hz : RunsR m C z) (hw : RunsV m C w) :
    RunsR m C (fun a => Interp.map (n a) (z a) (w a)) := by
  simp only [Interp.map_apply]
  have hl := hn.pow (.const d) (.const _)
  have hpl := hp.pow d
  apply sum_fin hl hpl
  intro β D p e i hi
  refine csmul ?_ ((hw.lift e).applyFin (hl.lift e) (e.poly hpl) i hi.up (.const _)).r
  have hn' := hn.lift e
  have hp' := e.poly hp
  have hs := interp_sample (i := i) hn' hp' hi.up
  unfold coeff weight
  apply prod; intro j _
  apply mul
  · simpa using (RunsQ.natCast hn').inv.runsR.ofReal
  have hg : Guarded D (fun b => ‖sample _ _ (i b) j‖) := by
    simp only [norm_sample_apply]
    exact .const zero_lt_one
  have hd := ((hz.lift e).apply j).div (hs.apply j) hg
  apply sum_range hn' hp'
  intro γ D' q e' k hk hk'
  exact (hd.lift e').pow_nat hk.up ((e'.poly hp').mono (hk'.mono fun _ h => h.le))

end OAI.MathematicalPhysics.NewtonianGravity.NC
