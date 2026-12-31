module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.AlgebraRootDesign
public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Finite-dimensional spectra: stability and perturbation

`ReturnIndex.power_decay` follows from Gelfand's formula in complex
matrix space. `FlowIndex.perturb` recovers the return index and first
determinant coefficient at scale σ > 0 from pointwise tests for the
model matrix A. Indeed:

* The tests already give convergence of B := (N − I)/σ in operator norm.
* Any listing of eigenvalues of B converges (in the ultrapower) to
  some listing of those of A: they stay bounded and determine the
  characteristic polynomial continuously, including at collisions.
* The step eigenvalues 1 + σ z thus lie off-circle, on sides dictated
  by the half-plane locations; and their product gives the `eigTrace` coefficient.

## Eigenvalues via the determinant
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section
open Polynomial

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (A : E →L[ℝ] E)

private theorem eval_charpoly (t : ℝ) :
    (A.toLinearMap.charpoly.map (algebraMap ℝ ℂ)).eval (t : ℂ) =
      ((t • 1 - A).det : ℂ) := by
  rw [show (t : ℂ) = algebraMap ℝ ℂ t from rfl, eval_map_apply, LinearMap.eval_charpoly,
    Algebra.algebraMap_eq_smul_one t]
  rfl

public theorem card_eig : (eig A).card = Module.finrank ℝ E := by
  unfold eig Polynomial.aroots
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    A.toLinearMap.charpoly_monic.natDegree_map, LinearMap.charpoly_natDegree]

public theorem det_eig (t : ℝ) :
    ((t • 1 - A).det : ℂ) = ((eig A).map ((t : ℂ) - ·)).prod := by
  rw [← eval_charpoly]
  exact (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
    (A.toLinearMap.charpoly_monic.map _) _

public theorem eig_eq {s : Multiset ℂ}
    (h : ∀ t : ℝ, ((t • 1 - A).det : ℂ) = (s.map ((t : ℂ) - ·)).prod) : eig A = s := by
  have eq : A.toLinearMap.charpoly.map (algebraMap ℝ ℂ) = (s.map (X - C ·)).prod := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_charpoly, h, eval_multiset_prod,
      Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
  rw [eig, Polynomial.aroots, eq, roots_multiset_prod_X_sub_C]

omit [FiniteDimensional ℝ E] in
private theorem det_smul (t : ℝ) :
    (t • A).det = t ^ Module.finrank ℝ E * A.det :=
  LinearMap.det_smul t A.toLinearMap

public theorem eig_step {σ : ℝ} (hσ : σ ≠ 0) :
    eig (1 + σ • A) = (eig A).map (fun z => 1 + (σ : ℂ) * z) := by
  apply eig_eq
  intro t
  obtain ⟨u, rfl⟩ : ∃ u, t = 1 + σ * u :=
    ⟨(t - 1)/σ, by rw [mul_div_cancel₀ _ hσ, add_sub_cancel]⟩
  rw [add_smul, one_smul, add_sub_add_left_eq_sub, mul_smul, ← smul_sub, det_smul,
    Complex.ofReal_mul, Complex.ofReal_pow, det_eig, Multiset.map_map]
  simp only [Function.comp_def, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    add_sub_add_left_eq_sub, ← mul_sub]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_eig]

public theorem FlowIndex.det_ne {k : ℕ} {A : E →L[ℝ] E} (h : FlowIndex k A) :
    A.det ≠ 0 := by
  have h0 : (((0 : ℝ) • 1 - A).det : ℂ) ≠ 0 := by
    rw [det_eig, Complex.ofReal_zero]
    apply Multiset.prod_ne_zero
    intro e
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.mp e
    obtain rfl : z = 0 := (sub_eq_zero.mp hz0).symm
    exact h.1 _ hz rfl
  rw [zero_smul, zero_sub, ← neg_one_smul ℝ, det_smul] at h0
  exact fun e => h0 (by rw [e, mul_zero, Complex.ofReal_zero])

public theorem hurwitz_neg_one : Hurwitz (-1 : E →L[ℝ] E) := by
  have he : eig (-1 : E →L[ℝ] E) = Multiset.replicate (Module.finrank ℝ E) (-1) := by
    have h1 : (1 : E →L[ℝ] E).det = 1 := LinearMap.det_id
    apply eig_eq
    intro t
    have ht : t • (1 : E →L[ℝ] E) - -1 = (t + 1) • 1 := by
      rw [add_smul, one_smul, sub_neg_eq_add]
    rw [ht, det_smul, h1, mul_one, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one,
      Multiset.map_replicate, Multiset.prod_replicate, sub_neg_eq_add]
  intro z hz
  rw [he, Multiset.mem_replicate] at hz
  rw [hz.2, Complex.neg_re, Complex.one_re]
  exact neg_neg_of_pos one_pos

private theorem zero_iff (s : Multiset ℂ) (f : ℂ → ℝ) (r : ℝ) :
    ((∀ z ∈ s, f z ≠ r) ∧ (s.filter (fun z => r < f z)).card = 0) ↔
      ∀ z ∈ s, f z < r := by
  simp only [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem, Multiset.mem_filter,
    not_and, not_lt]
  exact ⟨fun h z hz => lt_of_le_of_ne (h.2 z hz) (h.1 z hz),
    fun h => ⟨fun z hz => (h z hz).ne, fun z hz => (h z hz).le⟩⟩

public theorem flowIndex_zero_iff : FlowIndex 0 A ↔ Hurwitz A :=
  zero_iff _ Complex.re 0

public theorem returnIndex_zero_iff : ReturnIndex 0 A ↔ ∀ z ∈ eig A, ‖z‖ < 1 :=
  zero_iff _ norm 1

end

/-! ## Spectral radius and power decay -/

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
open scoped Matrix.Norms.Operator NNReal ENNReal

open Real (log exp)

private theorem power_aux {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (a : B) (h : ∀ z ∈ spectrum ℂ a, ‖z‖ < 1) :
    ∃ γ, γ < 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖a ^ n‖ ≤ C * exp (γ * n) := by
  rcases subsingleton_or_nontrivial B with hs | hn
  · refine ⟨-1, neg_neg_of_pos one_pos, 1, one_pos, fun n => ?_⟩
    rw [Subsingleton.elim (a ^ n) 0, norm_zero, one_mul]
    exact (Real.exp_pos _).le
  have hr : spectralRadius ℂ a < ↑(1 : ℝ≥0) :=
    spectrum.spectralRadius_lt_of_forall_lt _ h
  rw [ENNReal.coe_one, ← ENNReal.ofReal_one] at hr
  obtain ⟨r, _, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
  have hr₀ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le h₁)
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖a ^ n‖ / r ^ n) := by
    refine ⟨1, ?_⟩
    have ht := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
    change ∀ᶠ n in atTop, _
    filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds h₁)] with n hn h'
    rw [div_le_one (pow_pos hr₀ n), ← Real.rpow_inv_natCast_pow (norm_nonneg _) hn.ne']
    apply pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _)
    rw [← one_div]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr₀).mp h').le
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  refine ⟨log r, Real.log_neg hr₀ ((ENNReal.ofReal_lt_ofReal_iff one_pos).mp h₂),
    max 1 C, lt_max_of_lt_left one_pos, fun n => ?_⟩
  rw [mul_comm (log r), Real.exp_nat_mul, Real.exp_log hr₀, ← div_le_iff₀ (pow_pos hr₀ n)]
  exact (hC (Set.mem_range_self n)).trans (le_max_right _ _)

open Classical Module.Free

local notation "I" => ChooseBasisIndex ℝ E

private def matrixEquiv : (E →L[ℝ] E) ≃ₐ[ℝ] Matrix I I ℝ :=
  (Module.End.toContinuousLinearMap E).symm.trans
    (LinearMap.toMatrixAlgEquiv (chooseBasis ℝ E))

private def rep : (E →L[ℝ] E) →ₐ[ℝ] Matrix I I ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix.comp matrixEquiv.toAlgHom

private theorem rep_spec (A : E →L[ℝ] E) (z : ℂ) :
    z ∈ spectrum ℂ (rep A) ↔ z ∈ eig A := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots (rep A).charpoly_monic.ne_zero]
  change z ∈ (((matrixEquiv A).map (algebraMap ℝ ℂ)).charpoly).roots ↔ _
  rw [Matrix.charpoly_map]
  rfl

private theorem eig_norm {A : E →L[ℝ] E} {z} (hz : z ∈ eig A) :
    ‖z‖ ≤ ‖rep A‖ := by
  rw [← rep_spec] at hz
  rcases isEmpty_or_nonempty I with h | h
  · rw [spectrum.of_subsingleton] at hz
    exact hz.elim
  · exact spectrum.norm_le_norm_of_mem hz

public theorem eventually_large_eig {b : ℝ} (hb : b < 1) :
    ∀ᶠ B : E →L[ℝ] E in 𝓝 1, ∀ z ∈ eig B, b < ‖z‖ := by
  let f := (rep (E := E)).toLinearMap
  have hc : ‖f (1 - 1)‖ < 1 - b := by simpa using hb
  filter_upwards [(f.continuous_of_finiteDimensional.comp (continuous_id.sub
    (continuous_const (y := 1)))).norm.continuousAt.eventually (gt_mem_nhds hc)]
    with B hB z hz
  have spec := eig_step (B - 1) one_ne_zero
  rw [one_smul, add_sub_cancel, Complex.ofReal_one] at spec
  rw [spec, Multiset.mem_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : ‖w‖ < 1 - b := (eig_norm hw).trans_lt hB
  rw [one_mul]
  have h := norm_sub_le (1 + w) w
  rw [add_sub_cancel_right, norm_one] at h
  linarith

private theorem eig_local (A : E →L[ℝ] E) :
    ∃ C, ∀ᶠ B in 𝓝 A, ∀ z ∈ eig B, ‖z‖ ≤ C := by
  let f := (rep (E := E)).toLinearMap
  obtain ⟨C, hc⟩ := exists_gt ‖f A‖
  refine ⟨C, ?_⟩
  filter_upwards [f.continuous_of_finiteDimensional.norm.continuousAt.eventually
    (gt_mem_nhds hc)] with B hb z hz
  exact (eig_norm hz).trans hb.le

public theorem ReturnIndex.power_decay {A : E →L[ℝ] E} (h : ReturnIndex 0 A) :
    ∃ γ, γ < 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖A ^ n‖ ≤ C * Real.exp (γ * n) := by
  obtain ⟨γ, hγ, C, hC, hc⟩ := power_aux (rep A)
    (fun z hz => (returnIndex_zero_iff A).mp h z ((rep_spec _ _).mp hz))
  have hi : Function.Injective (rep (E := E)).toLinearMap :=
    (Matrix.map_injective Complex.ofReal_injective).comp matrixEquiv.injective
  obtain ⟨K, hK, hk⟩ := (LinearMap.injective_iff_antilipschitz _).mp hi
  refine ⟨γ, hγ, K * C, mul_pos hK hC, fun n => ?_⟩
  have hle := hk.le_mul_dist (A ^ n) 0
  rw [dist_zero_right, map_zero, dist_zero_right, AlgHom.toLinearMap_apply, map_pow] at hle
  rw [mul_assoc]
  exact hle.trans (mul_le_mul_of_nonneg_left (hc n) K.coe_nonneg)

end

/-! ## Perturbation at a hyperbolic model -/

open SmoothBranching.Ultra
variable {A : E →L[ℝ] E}

private theorem near_iff_little {G : Type} [NormedAddCommGroup G]
    {v : G} {w : Hy G} : Near (𝓝 v) w ↔ ‖w - v‖ ≺₀ 1 := by
  rw [near_nhds_iff]
  simp only [dist_eq_norm]
  exact ⟨fun h => h.little, fun h => h.strict (.of_forall one_ne_zero)⟩

private theorem near_clm {B : Hy (E →L[ℝ] E)}
    (h : ∀ v, ∃ w : Hy E, Near (𝓝 v) w ∧ Near (𝓝 (A v)) (B w)) : Near (𝓝 A) B := by
  let t : Hy ℝ := (1 + ‖B‖)⁻¹
  have ht : Ev (‖t‖ + ‖t • B‖ = 1) := .of_forall (by
    intro i
    rw [norm_smul, ← mul_one_add]
    dsimp only [t]
    rw [Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity)])
  obtain ⟨r, hr⟩ := exists_near_of_norm_le (ht.mono fun e =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans e.le)
  obtain ⟨S, hS⟩ := exists_near_of_norm_le (ht.mono fun e =>
    (le_add_of_nonneg_left (norm_nonneg _)).trans e.le)
  have h1 := ((hr.norm.add hS.norm).congr ht).unique (.const 1)
  have e : S = r • A := by
    ext v
    obtain ⟨w, hw, hv⟩ := h v
    exact (hS.clm_apply hw).unique (hr.smul hv)
  subst S
  have rn : r ≠ 0 := by rintro rfl; simp at h1
  rw [← inv_smul_smul₀ rn A]
  exact ((hr.inv rn).smul hS).congr (.of_forall (by
    intro i; exact inv_smul_smul₀ (by dsimp [t]; positivity) _))

open Finset (univ)
local notation "I" => Fin (Module.finrank ℝ E)

private theorem exists_enum (s : Multiset ℂ) {n : ℕ} (h : s.card = n) :
    ∃ e : Fin n → ℂ, s = univ.val.map e := by
  subst n
  induction s using Quotient.inductionOn with
  | _ l =>
    exact ⟨l.get, (Fin.univ_val_map l.get |>.trans (congrArg _ (List.ofFn_get _))).symm⟩

private theorem eig_limit {B : Hy (E →L[ℝ] E)} (hb : Near (𝓝 A) B) :
    ∃ (z : I → ℂ) (y : Hy (I → ℂ)),
      eig A = univ.val.map z ∧ Ev (eig B = univ.val.map y) ∧
      ∀ i, Near (𝓝 (z i)) (y i) := by
  have he : Ev (∃ y : I → ℂ, eig B = univ.val.map y) :=
    .of_forall (exists_enum _ (card_eig _))
  obtain ⟨y, hy⟩ := ev_exists.mp he
  obtain ⟨C, hC⟩ := eig_local A
  have hn (i : I) : ∃ z, Near (𝓝 z) (y i) := by
    apply exists_near_of_norm_le (C := C)
    filter_upwards [hy, hb.tendsto.eventually hC] with _ hy hC
    exact hC _ (hy.symm ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  choose z hz using hn
  refine ⟨z, y, eig_eq _ (fun t => ?_), hy, hz⟩
  rw [Multiset.map_map]
  have h := ((Near.const (t • 1)).sub hb).map ContinuousLinearMap.continuous_det.continuousAt
  apply (h.map Complex.continuous_ofReal.continuousAt).unique
  have k : Near (𝓝 (∏ i, ((t : ℂ) - z i))) (∏ i, ((t : ℂ) - y i)) :=
    tendsto_finsetProd univ fun i _ => ((Near.const _).sub (hz i)).tendsto
  exact k.congr (hy.mono fun e => by rw [det_eig, e, Multiset.map_map]; rfl)

variable {σ : Hy ℝ}

private theorem unstable (hp : Ev (0 < σ)) (hs : Near (𝓝 0) σ)
    {z : ℂ} {y : Hy ℂ} (hy : Near (𝓝 z) y) (hz : z.re ≠ 0) :
    Ev (‖1 + (σ : ℂ)*y‖ ≠ 1 ∧ (1 < ‖1 + (σ : ℂ)*y‖ ↔ 0 < z.re)) := by
  have e (a : ℝ) (w : ℂ) :
      ‖1 + (a : ℂ)*w‖ ^ 2 = 1 + a * (2*w.re + a * Complex.normSq w) := by
    rw [Complex.sq_norm, Complex.normSq_add, map_one, map_mul,
      one_mul, Complex.conj_re, Complex.normSq_ofReal, Complex.re_ofReal_mul]
    ring
  have h := ((Near.const 2).mul (hy.map Complex.continuous_re.continuousAt)).add
    (hs.mul (hy.map Complex.continuous_normSq.continuousAt))
  rw [zero_mul, add_zero] at h
  rcases lt_or_gt_of_ne hz with hl|hg
  · filter_upwards [hp, h.mem (gt_mem_nhds (mul_neg_of_pos_of_neg zero_lt_two hl))] with _ hp hi
    have h1 : ‖1 + (σ : ℂ)*y‖ < 1 := by
      rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one, e, one_pow]
      exact (add_lt_iff_neg_left _).mpr (mul_neg_of_pos_of_neg hp hi)
    exact ⟨h1.ne, iff_of_false h1.not_gt hl.not_gt⟩
  · filter_upwards [hp, h.mem (lt_mem_nhds (mul_pos zero_lt_two hg))] with _ hp hi
    have h1 : 1 < ‖1 + (σ : ℂ)*y‖ := by
      rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _), e, one_pow]
      exact lt_add_of_pos_right _ (mul_pos hp hi)
    exact ⟨h1.ne', iff_of_true h1 hg⟩

private theorem product_slope {ι : Type} (hp : Ev (0 < σ)) (hs : Near (𝓝 0) σ)
    {z : ι → ℂ} {y : Hy (ι → ℂ)} (hy : ∀ i, Near (𝓝 (z i)) (y i)) (s : Finset ι) :
    Near (𝓝 (∑ i ∈ s, z i)) ((σ : ℂ)⁻¹ * (∏ i ∈ s, (1 + (σ : ℂ) * y i) - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty, sub_self, mul_zero]
    exact .const 0
  | @insert i s hi ih =>
    have kn := (Near.const 1).add ((hs.map Complex.continuous_ofReal.continuousAt).mul (hy i))
    rw [Complex.ofReal_zero, zero_mul, add_zero] at kn
    have h := (hy i).add (kn.mul ih)
    rw [one_mul, ← Finset.sum_insert hi] at h
    refine h.congr (hp.mono fun hp => ?_)
    rw [Finset.prod_insert hi]
    have hz : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
    ring

private theorem prod_eig : (A.det : ℂ) = (eig A).prod := by
  have e := det_eig A 0
  simp only [Complex.ofReal_zero, zero_smul, zero_sub] at e
  rw [Multiset.prod_map_neg, card_eig, ← neg_one_smul ℝ, det_smul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one] at e
  exact mul_left_cancel₀ (by simp) e

private theorem index_step {k : ℕ} (h : FlowIndex k A)
    (hp : Ev (0 < σ)) (hs : Near (𝓝 0) σ)
    {B N : Hy (E →L[ℝ] E)} (hb : Near (𝓝 A) B) (he : Ev (N = 1 + σ • B)) :
    Ev (ReturnIndex k N) ∧ ‖N - 1‖ ≺₀ 1 ∧
      Near (𝓝 (eigTrace A)) (σ⁻¹ * (N.det - 1)) := by
  obtain ⟨z, y, hz, hy, hzy⟩ := eig_limit hb
  unfold FlowIndex at h
  rw [hz] at h
  let n : Hy (I → ℂ) := fun i => 1 + (σ : ℂ)*y i
  have hn : Ev (eig N = univ.val.map n) := by
    filter_upwards [hp, he, hy] with _ hp he hy
    rw [he, eig_step _ hp.ne', hy, Multiset.map_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hk : Ev (∀ i, ‖n i‖ ≠ 1 ∧ (1 < ‖n i‖ ↔ 0 < (z i).re)) :=
      eventually_all.mpr fun i => unstable hp hs (hzy i)
        (h.1 _ (Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    filter_upwards [hk, hn] with _ hk hn
    rw [ReturnIndex, hn]
    constructor
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
      exact (hk i).1
    · rw [← h.2, Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map]
      exact congrArg _ (Multiset.filter_congr fun i _ => (hk i).2)
  · have h₁ := (Near.const 1).add (hs.smul hb)
    rw [zero_smul, add_zero] at h₁
    exact near_iff_little.mp (h₁.congr (he.mono fun e => e.symm))
  · have h₂ : Near (𝓝 (∑ i, z i)) (Complex.ofReal (σ⁻¹ * (N.det - 1))) :=
      (product_slope hp hs hzy univ).congr (hn.mono fun e => by
        rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
          prod_eig, e]
        rfl)
    have h₃ := h₂.map Complex.continuous_re.continuousAt
    rw [Complex.re_sum] at h₃
    rw [eigTrace, hz, Multiset.map_map]
    exact h₃

public theorem FlowIndex.perturb {k : ℕ} (h : FlowIndex k A)
    {σ : Hy ℝ} (hσ : Ev (0 < σ)) (hσ' : σ ≺₀ 1)
    {N : Hy (E →L[ℝ] E)}
    (hN : ∀ v : E, ∃ w : Hy E, ‖w - v‖ ≺₀ 1 ∧ ‖N w - w - σ • A v‖ ≺₀ σ) :
    Ev (ReturnIndex k N) ∧ ‖N - 1‖ ≺₀ 1 ∧
      Near (𝓝 (eigTrace A)) (σ⁻¹ * (N.det - 1)) := by
  have hs := near_zero_iff.mpr (hσ'.strict (.of_forall one_ne_zero))
  let B : Hy (E →L[ℝ] E) := σ⁻¹ • (N - 1)
  have he : Ev (N = 1 + σ • B) := hσ.mono fun hp => by
    rw [smul_inv_smul₀ hp.ne', add_sub_cancel]
  refine index_step h hσ hs (near_clm ?_) he
  intro v
  obtain ⟨w, hw, hk⟩ := hN v
  refine ⟨w, near_iff_little.mpr hw, near_iff_little.mpr ?_⟩
  calc
    _ ≲ σ⁻¹ * ‖N w - w - σ • A v‖ := .of_ev_eq (hσ.mono fun hp => by
      change ‖(σ⁻¹ • (N - 1)) w - A v‖ = _
      rw [← norm_smul_of_nonneg (inv_nonneg.mpr hp.le), smul_sub σ⁻¹ (_ - _) (σ • _),
        inv_smul_smul₀ hp.ne']
      rfl)
    _ ≺₀ σ⁻¹ * σ := (Bound.refl _).mul_little hk
    _ ≲ 1 := .of_ev_eq (hσ.mono fun hp => inv_mul_cancel₀ hp.ne')

public theorem Hurwitz.eventually_index (h : Hurwitz A) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ReturnIndex 0 (1 + σ • A) := by
  refine eventually_iff_near.mpr fun σ hs => ?_
  exact (index_step ((flowIndex_zero_iff _).mpr h) hs.mem_of_within
    (hs.mono nhdsWithin_le_nhds) (.const A) (.of_forall rfl)).1

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
