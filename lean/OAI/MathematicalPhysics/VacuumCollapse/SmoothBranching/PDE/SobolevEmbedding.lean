module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries

/-!
# Sobolev embedding and compactness on the 3-torus

A Fourier `HBall` bound at level `m` controls all derivatives through order
`m - 2` (for `m ≥ 2`). Conversely, bounded derivatives through order
`m` suffice. At level `m ≥ 3`, such balls are compact for the pointwise
topology; convergence in that topology implies strong convergence in
`H^{m-1}` and uniform convergence through order `m - 3`.

The target is a finite-dimensional real normed space (some estimates need
only a normed space). The domain is always the unit-periodic 3-torus,
represented by functions on the universal cover.

* `HBall.norm_le`, `HBall.contDiff`, `HBall.norm_iteratedFDeriv_le`:
  embedding, including regularity of the given continuous representative.
* `HBall.pd` and `HBall.succ`: go back and forth between one derivative and
  one power of the Fourier weight.
* `hBall_of_iteratedFDeriv`, `hBall_of_pds`: uniform bounds yield ball bounds;
  also `_l2` versions.
* `HBall.interp`, `HBall.interp_mid`: additive and midpoint interpolation.
* `isCompact_hBall`, `HBall.of_tendsto`, `HBall.tendsto_lower`,
  `HBall.tendstoUniformly_iteratedFDeriv`: compactness for the pointwise
  topology and improvement of convergence.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "X" => Fin 3 → ℝ

variable {f : X → E} {b : ℝ} {m k : ℕ}

/-! ### Estimates -/

/-- Constant in Sobolev embedding. -/
def embConst : ℝ := 1 + Real.sqrt (∑' n : Freq, ((weight n) ^ 2)⁻¹)

lemma embConst_pos : 0 < embConst := by unfold embConst; positivity

/-- Majorize by a product, using `4 / 3 > 1` in each of the three indices. -/
lemma summable_inv_weight_sq : Summable (fun n => ((weight n) ^ 2)⁻¹) := by
  let g (m : ℤ) := |(m : ℝ)| ^ (-(4 / 3 : ℝ)) + if m = 0 then 1 else 0
  have gs : Summable g :=
    (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 4 / 3)).add
      (hasSum_ite_eq 0 1).summable
  have gp : 0 ≤ g := fun m =>
    add_nonneg (by positivity) (ite_nonneg zero_le_one le_rfl)
  have gs3 := gs.mul_of_nonneg (gs.mul_of_nonneg gs gp gp) gp (fun x => mul_nonneg (gp _) (gp _))
  have hinj : Function.Injective (fun n : Fin 3 → ℤ => (n 0, n 1, n 2)) := by
    intro n m h
    rcases Prod.mk.inj h with ⟨h0, h12⟩
    rcases Prod.mk.inj h12 with ⟨h1, h2⟩
    funext i
    fin_cases i <;> assumption
  refine (gs3.comp_injective hinj).of_nonneg_of_le (by intro; positivity) ?_
  intro n
  have hp := weight_pos n
  let a := weight n ^ (-2 / 3 : ℝ)
  have h (i : Fin 3) : a ≤ g (n i) := by
    unfold g
    split_ifs with hi
    · exact le_add_of_nonneg_of_le (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_weight _) (by norm_num))
    · rw [add_zero, show -(4 / 3 : ℝ) = ↑(2 : ℕ) * (-2 / 3) by norm_num,
        Real.rpow_natCast_mul (abs_nonneg _), sq_abs]
      have hn : (n i : ℝ) ≠ 0 := Int.cast_ne_zero.2 hi
      exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero hn) (freq_sq_le_weight n i) (by norm_num)
  calc
    _ = a * (a * a) := by
      unfold a
      rw [← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num [Real.rpow_neg hp.le]
    _ ≤ g (n 0) * (g (n 1) * g (n 2)) :=
      mul_le_mul (h _) (mul_le_mul (h _) (h _) (by positivity) (gp _)) (by positivity) (gp _)

lemma HBall.sum_norm_coeff_le {f : X → ℝ} (h : HBall m f b) (hm : 2 ≤ m)
    (S : Finset Freq) : ∑ n ∈ S, ‖coeff f n‖ ≤ embConst * b := by
  have c := Real.sum_mul_le_sqrt_mul_sqrt S (fun n => (weight n)⁻¹)
    (fun n => weight n * ‖coeff f n‖)
  simp only [fun n => inv_mul_cancel_left₀ (weight_pos n).ne', mul_pow, inv_pow] at c
  refine c.trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) embConst_pos.le)
  · exact le_add_of_nonneg_of_le zero_le_one (Real.sqrt_le_sqrt
      (summable_inv_weight_sq.sum_le_tsum S (fun _ _ => by positivity)))
  · exact (Real.sqrt_le_iff).2 ⟨h.nonneg, (h.lower hm).scalar S⟩

lemma HBall.summable_coeff {f : X → ℝ} (h : HBall m f b) (hm : 2 ≤ m) : Summable (coeff f) :=
  (summable_of_sum_le (fun n => norm_nonneg (coeff f n)) (h.sum_norm_coeff_le hm)).of_norm

lemma HBall.norm_le (h : HBall m f b) (hm : 2 ≤ m) (x : X) :
    ‖f x‖ ≤ embConst * b := by
  obtain ⟨L, L1, Lx⟩ := exists_dual_vector'' ℝ (f x)
  let g := fun y => L (f y)
  have hg : HBall m g b := h.clm_of_le_one L L1
  have he : ‖(g x : ℂ)‖ = ‖f x‖ := by simp [g, Lx]
  rw [← he]
  have hs := hasSum_coeff hg.periodic hg.continuous (hg.summable_coeff hm) x
  refine le_of_tendsto hs.norm (Eventually.of_forall fun S => (norm_sum_le S _).trans ?_)
  simp only [norm_mul, norm_mode, mul_one]
  exact hg.sum_norm_coeff_le hm S

/-! ### Raising and lowering the index -/

lemma coeff_clm_pd (hp : IsPeriodic f) (hc : ContDiff ℝ 1 f) (i : Fin 3)
    (L : E →L[ℝ] ℝ) (n : Freq) :
    coeff (fun x => L (pd i f x)) n =
      Complex.I * freqVal n i * coeff (fun x => L (f x)) n := by
  rw [← coeff_fderiv (hp.comp L) (L.contDiff.comp hc)]
  congr 2
  funext x
  rw [fderiv_fun_comp x L.differentiableAt ((hc.differentiable one_ne_zero) x), L.fderiv]
  rfl

private lemma coeff_sq_pd (hp : IsPeriodic f) (hc : ContDiff ℝ 1 f) (i : Fin 3)
    (L : E →L[ℝ] ℝ) (n : Freq) :
    ‖coeff (fun x => L (pd i f x)) n‖ ^ 2 =
      freqVal n i ^ 2 * ‖coeff (fun x => L (f x)) n‖ ^ 2 := by
  rw [coeff_clm_pd hp hc, norm_mul, norm_mul, Complex.norm_I, one_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma IsPeriodic.pd (hp : IsPeriodic f) (i : Fin 3) : IsPeriodic (pd i f) :=
  hp.fderiv.comp (fun L => L (Pi.single i 1))

lemma IsPeriodic.pds (hp : IsPeriodic f) (l : List (Fin 3)) : IsPeriodic (pds l f) := by
  induction l with
  | nil => exact hp
  | cons i l ih => exact ih.pd i

lemma HBall.pd_of_contDiff (h : HBall (m + 1) f b) (hc : ContDiff ℝ 1 f) (i : Fin 3) :
    HBall m (pd i f) b := by
  refine ⟨h.periodic.pd i, ?_, h.nonneg, fun L S => le_trans ?_ (h.bound L S)⟩
  · exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · refine Finset.sum_le_sum fun n _ => ?_
    rw [coeff_sq_pd h.periodic hc, pow_succ (weight n), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (freqVal_sq_le_weight n i) (sq_nonneg _))
      (pow_nonneg (weight_pos n).le _)

lemma HBall.succ (h : HBall m f b) (hc : ContDiff ℝ 1 f) (hp : ∀ i, HBall m (pd i f) b) :
    HBall (m + 1) f (2 * b) := by
  refine ⟨h.periodic, h.continuous, mul_nonneg zero_le_two h.nonneg, fun L S => ?_⟩
  let a (g : X → E) (n : Freq) :=
    weight n ^ m * ‖coeff (fun x => L (g x)) n‖ ^ 2
  calc
    _ = ∑ n ∈ S, (a f n + ∑ i, a (pd i f) n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp_rw [a, coeff_sq_pd h.periodic hc]
      rw [pow_succ, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc, ← mul_add]
      congr 1
      rw [weight, add_mul, one_mul]
    _ = (∑ n ∈ S, a f n) + ∑ i, ∑ n ∈ S, a (pd i f) n := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := S)]
    _ ≤ (‖L‖ * b) ^ 2 + ∑ _ : Fin 3, (‖L‖ * b) ^ 2 :=
      add_le_add (h.bound L S) (Finset.sum_le_sum fun i _ => (hp i).bound L S)
    _ = _ := by simp; ring

lemma hBall_succ (h : HBall 0 f b) (hc : ContDiff ℝ 1 f) (hp : ∀ i, HBall m (pd i f) b) :
    HBall (m + 1) f (2 ^ (m + 1) * b) := by
  induction m with
  | zero => simpa only [pow_one, zero_add] using h.succ hc hp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    refine (ih fun i => (hp i).lower (Nat.le_succ _)).succ hc fun i => (hp i).mono ?_
    exact le_mul_of_one_le_left h.nonneg (one_le_pow₀ one_le_two)

lemma hBall_of_iteratedFDeriv_l2 (hp : IsPeriodic f) (hc : ContDiff ℝ m f) (hb : 0 ≤ b)
    (h : ∀ k ≤ m, ∫ x, ‖iteratedFDeriv ℝ k f x‖ ^ 2 ∂vol ≤ b ^ 2) :
    HBall m f (2 ^ m * b) := by
  induction m generalizing E with
  | zero =>
    rw [pow_zero, one_mul]
    exact HBall.of_integral_norm_sq_le hp hc.continuous hb
      (by simpa only [norm_iteratedFDeriv_zero] using h 0 le_rfl)
  | succ m ih =>
    have hmc : (m : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ m
    have hc₁ : ContDiff ℝ 1 f := hc.of_le (by exact_mod_cast Nat.succ_pos m)
    have hm := ih hp (hc.of_le hmc) (fun k hk => h k (Nat.le_succ_of_le hk))
    have hm' := ih hp.fderiv (hc.fderiv_right (by simp)) (fun k hk => by
      simp only [norm_iteratedFDeriv_fderiv]
      exact h (k + 1) (Nat.succ_le_succ hk))
    rw [pow_succ', mul_assoc]
    refine hm.succ hc₁ fun i => hm'.clm_of_le_one (ContinuousLinearMap.apply ℝ E (Pi.single i 1)) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun L => ?_)
    simpa [Pi.norm_single] using L.le_opNorm (Pi.single i 1)

lemma hBall_of_pds_l2 (hp : IsPeriodic f) (hc : ContDiff ℝ m f) (hb : 0 ≤ b)
    (h : ∀ l : List (Fin 3), l.length ≤ m → ∫ x, ‖pds l f x‖ ^ 2 ∂vol ≤ b ^ 2) :
    HBall m f (2 ^ m * b) := by
  induction m generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    exact HBall.of_integral_norm_sq_le hp hc.continuous hb (h [] le_rfl)
  | succ m ih =>
    have hmc : (m : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.le_succ m
    have hc₁ : ContDiff ℝ 1 f := hc.of_le (by exact_mod_cast Nat.succ_pos m)
    have hm := ih hp (hc.of_le hmc) (fun l hl => h l (Nat.le_succ_of_le hl))
    rw [pow_succ', mul_assoc]
    refine hm.succ hc₁ fun i => ih (hp.pd i) ?_ (fun l hl => ?_)
    · exact (hc.fderiv_right (by simp)).clm_apply contDiff_const
    · simpa only [pds_append, pds_cons, pds_nil] using h (l ++ [i]) (by simpa)

private lemma integral_sq_le_sq {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ b) :
    ∫ x, (g x) ^ 2 ∂vol ≤ b ^ 2 :=
  calc
    _ ≤ ∫ _ : X, b ^ 2 ∂vol :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
        (Eventually.of_forall fun x => pow_le_pow_left₀ (hg x) (hb x) _)
    _ = _ := by simp

lemma hBall_of_iteratedFDeriv (hp : IsPeriodic f) (hc : ContDiff ℝ m f)
    (h : ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ b) :
    HBall m f (2 ^ m * b) := by
  exact hBall_of_iteratedFDeriv_l2 hp hc ((norm_nonneg _).trans (h 0 (Nat.zero_le m) 0))
    fun k hk => integral_sq_le_sq (fun _ => norm_nonneg _) (h k hk)

lemma hBall_of_pds (hp : IsPeriodic f) (hc : ContDiff ℝ m f)
    (h : ∀ l : List (Fin 3), l.length ≤ m → ∀ x, ‖pds l f x‖ ≤ b) :
    HBall m f (2 ^ m * b) := by
  exact hBall_of_pds_l2 hp hc ((norm_nonneg _).trans (h [] (Nat.zero_le m) 0))
    fun l hl => integral_sq_le_sq (fun _ => norm_nonneg _) (h l hl)

open ContinuousLinearMap in
lemma HBall.fderiv_of_contDiff (h : HBall (m + 1) f b) (hc : ContDiff ℝ 1 f) :
    HBall m (fderiv ℝ f) (3 * b) := by
  let P (i : Fin 3) : StrongDual ℝ X := proj i
  let L i := smulRightL ℝ X E (P i)
  have hL (i) : ‖L i‖ ≤ 1 := by
    have hp : ‖P i‖ ≤ 1 := (P i).opNorm_le_bound zero_le_one fun x => by
      rw [one_mul]
      exact norm_le_pi_norm x i
    refine (L i).opNorm_le_bound zero_le_one fun y => ?_
    exact (norm_smulRight_apply (P i) y).le.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  have he : fderiv ℝ f = fun x => ∑ i, L i (pd i f x) := by
    ext x v
    rw [_root_.sum_apply]
    change _ = ∑ i, v i • fderiv ℝ f x (Pi.single i 1)
    simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single]
  rw [he, show 3 * b = ∑ _ : Fin 3, b by simp]
  exact HBall.sum fun i _ => (h.pd_of_contDiff hc i).clm_of_le_one (L i) (hL i)

/-! ### Higher regularity -/

section
variable [FiniteDimensional ℝ E]

lemma HBall.tendstoUniformly_truncate (h : HBall m f b) (hm : 2 ≤ m) :
    TendstoUniformly (fun N => truncate N f) f atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε embConst
  refine (h.eventually_truncate hδ).mono fun N hN x => ?_
  rw [dist_comm, dist_eq_norm_sub]
  exact (hN.norm_le hm x).trans_lt hδε

lemma HBall.contDiff_one (h : HBall m f b) (hm : 3 ≤ m) : ContDiff ℝ 1 f := by
  let g N := truncate N f
  have gc N : ContDiff ℝ 1 (g N) := (contDiff_truncate N f).of_le (by simp)
  have gd N := (gc N).differentiable one_ne_zero
  -- The derivatives of the truncations converge uniformly
  have hu : UniformCauchySeqOn (fun N => fderiv ℝ (g N)) atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (embConst * 3)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((h.lower hm).eventually_truncate (half_pos hδ))
    refine ⟨N, fun i hi j hj x _ => ?_⟩
    have hij : HBall 3 (g i - g j) δ := by
      simpa only [sub_sub_sub_cancel_right, add_halves] using! (hN i hi).sub (hN j hj)
    rw [dist_eq_norm_sub, ← fderiv_sub (gd i x) (gd j x)]
    exact ((hij.fderiv_of_contDiff ((gc i).sub (gc j))).norm_le le_rfl x).trans_lt
      (by rwa [← mul_assoc])
  choose G hG using fun x => cauchySeq_tendsto_of_complete (hu.cauchySeq (mem_univ x))
  have ht := tendstoUniformlyOn_univ.mp (hu.tendstoUniformlyOn_of_tendsto (fun x _ => hG x))
  have hd := hasFDerivAt_of_tendstoUniformly ht (fun N x => (gd N x).hasFDerivAt)
    (fun x => (h.tendstoUniformly_truncate (by omega)).tendsto_at x)
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = G from funext fun x => (hd x).fderiv]
  exact ht.continuous
    (Eventually.of_forall (fun N => (gc N).continuous_fderiv one_ne_zero)).frequently

lemma HBall.fderiv (h : HBall m f b) (hm : 3 ≤ m) (hk : k + 1 ≤ m) :
    HBall k (fderiv ℝ f) (3 * b) :=
  (h.lower hk).fderiv_of_contDiff (h.contDiff_one hm)

lemma HBall.contDiff (h : HBall m f b) (hk : k + 2 ≤ m) :
    ContDiff ℝ k f := by
  induction k generalizing E m b with
  | zero =>
    rw [Nat.cast_zero]
    exact contDiff_zero.mpr h.continuous
  | succ k ih =>
    have hm : 3 ≤ m := by omega
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    exact ⟨(h.contDiff_one hm).differentiable one_ne_zero, by simp,
      ih (h.fderiv hm (show (k + 2) + 1 ≤ m by omega)) le_rfl⟩

lemma HBall.norm_iteratedFDeriv_le (h : HBall m f b) (hk : k + 2 ≤ m) (x : X) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ 3 ^ k * (embConst * b) := by
  induction k generalizing E m b with
  | zero => simpa using h.norm_le hk x
  | succ k ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact (ih (h.fderiv (by omega) (show (k + 2) + 1 ≤ m by omega)) le_rfl).trans_eq (by ring)

lemma HBall.pd (h : HBall m f b) (hm : 3 ≤ m) (hk : k + 1 ≤ m) (i : Fin 3) :
    HBall k (pd i f) b := by
  exact (h.lower hk).pd_of_contDiff (h.contDiff_one hm) i

lemma HBall.pds (h : HBall m f b) (l : List (Fin 3)) (hm : l.length + 2 ≤ m)
    (hk : l.length + k ≤ m) : HBall k (pds l f) b := by
  induction l generalizing k with
  | nil => exact h.lower (by simpa using hk)
  | cons i l ih =>
    simp only [List.length_cons] at hm hk
    exact (ih (by omega) (show l.length + (m - l.length) ≤ m by omega)).pd
      (by omega) (by omega) i

lemma HBall.norm_pds_le (h : HBall m f b) {l : List (Fin 3)} (hl : l.length + 2 ≤ m) (x : X) :
    ‖SmoothBranching.pds l f x‖ ≤ embConst * b := by
  exact (h.pds l hl hl).norm_le le_rfl x

end

/-! ### Interpolation -/

private lemma interp_weight {w t : ℝ} {a : ℕ} (h : a ≤ k) (klt : k < m) (ht : 1 ≤ t)
    (hw : 1 ≤ w) :
    w ^ k ≤ (t ^ (k - a)) ^ 2 * w ^ a + t⁻¹ ^ 2 * w ^ m := by
  have : 0 < w := zero_lt_one.trans_le hw
  rcases le_total w (t ^ 2) with hle | hge
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [pow_right_comm]
    exact (show w ^ k = w ^ (k - a) * w ^ a by rw [← pow_add, Nat.sub_add_cancel h]).le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ this.le hle _) (by positivity))
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos (zero_lt_one.trans_le ht) _)]
    calc t ^ 2 * w ^ k
      _ ≤ w * w ^ k := mul_le_mul_of_nonneg_right hge (by positivity)
      _ ≤ w ^ m := by rw [← pow_succ']; exact pow_le_pow_right₀ hw klt

lemma HBall.interp {a : ℕ} {r R t : ℝ}
    (lo : HBall a f r) (hi : HBall m f R) (h : a ≤ k) (klt : k < m) (ht : 1 ≤ t) :
    HBall k f (t ^ (k - a) * r + t⁻¹ * R) := by
  have hr := lo.nonneg
  have hR := hi.nonneg
  have ht' := zero_lt_one.trans_le ht
  refine ⟨lo.periodic, lo.continuous, by positivity, fun L S => ?_⟩
  calc
    _ ≤ ∑ n ∈ S, ((t ^ (k - a)) ^ 2 * weight n ^ a + t⁻¹ ^ 2 * weight n ^ m) *
        ‖coeff (fun x => L (f x)) n‖ ^ 2 :=
      Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
        (interp_weight h klt ht (one_le_weight n)) (sq_nonneg _)
    _ ≤ (t ^ (k - a)) ^ 2 * (‖L‖ * r) ^ 2 + t⁻¹ ^ 2 * (‖L‖ * R) ^ 2 := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (lo.bound L S) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (hi.bound L S) (sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_pow, ← mul_pow, mul_add, mul_left_comm (t ^ _), mul_left_comm t⁻¹, add_sq]
      exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

lemma HBall.interp_mid {r R : ℝ} (lo : HBall m f r) (hi : HBall (m + 2) f R) :
    HBall (m + 1) f (Real.sqrt (r * R)) := by
  refine ⟨lo.periodic, lo.continuous, Real.sqrt_nonneg _, fun L S => ?_⟩
  let a (k : ℕ) n := weight n ^ k * ‖coeff (fun x => L (f x)) n‖ ^ 2
  have ha k n : 0 ≤ a k n := mul_nonneg (pow_nonneg (weight_pos n).le _) (sq_nonneg _)
  calc
    _ = ∑ n ∈ S, √(a m n) * √(a (m + 2) n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      change a _ n = _
      rw [← Real.sqrt_mul (ha _ _), show a m n * a (m + 2) n = (a (m + 1) n) ^ 2 by unfold a; ring,
        Real.sqrt_sq (ha _ _)]
    _ ≤ _ := (Real.sum_sqrt_mul_sqrt_le S (ha _) (ha _)).trans ?_
  have hr := lo.nonneg
  have hR := hi.nonneg
  calc
    _ ≤ (‖L‖ * r) * (‖L‖ * R) :=
      mul_le_mul (Real.sqrt_le_iff.mpr ⟨by positivity, lo.bound L S⟩)
        (Real.sqrt_le_iff.mpr ⟨by positivity, hi.bound L S⟩) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-! ### Compactness and convergence -/

variable [FiniteDimensional ℝ E]
variable {ι : Type*} {l : Filter ι} {F : ι → X → E}

lemma HBall.lipschitzWith (h : HBall m f b) (hm : 3 ≤ m) :
    LipschitzWith (embConst * (3 * b)).toNNReal f := by
  refine lipschitzWith_of_nnnorm_fderiv_le ((h.contDiff_one hm).differentiable one_ne_zero)
    fun x => NNReal.coe_le_coe.mp ?_
  exact ((h.fderiv hm hm).norm_le le_rfl x).trans (Real.le_coe_toNNReal _)

lemma HBall.tendsto_eval (hm : 3 ≤ m) (h : ∀ᶠ i in l, HBall m (F i) b)
    (ht : Tendsto F l (𝓝 f)) {x : ι → X} {y : X} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => F i (x i)) l (𝓝 (f y)) := by
  refine (tendsto_pi_nhds.mp ht y).congr_dist (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg)
    (h.mono fun i hi => (hi.lipschitzWith hm).dist_le_mul y (x i)) ?_)
  simpa only [dist_self, mul_zero] using (tendsto_const_nhds (x := y)).dist hx |>.const_mul
    ((embConst * (3 * b)).toNNReal : ℝ)

lemma HBall.tendstoUniformly (hm : 3 ≤ m) (h : ∀ᶠ i in l, HBall m (F i) b)
    (ht : Tendsto F l (𝓝 f)) : TendstoUniformly F f l := by
  rcases l.eq_or_neBot with rfl | _
  · simp [Metric.tendstoUniformly_iff]
  have ht' := tendsto_pi_nhds.mp ht
  have hp : IsPeriodic f := fun x n => tendsto_nhds_unique_of_eventuallyEq
    (ht' _) (ht' x) (h.mono fun i hi => hi.periodic x n)
  have lip : LipschitzWith (embConst * (3 * b)).toNNReal f :=
    LipschitzWith.of_dist_le_mul fun x y => le_of_tendsto ((ht' x).dist (ht' y))
      (h.mono fun i hi => (hi.lipschitzWith hm).dist_le_mul x y)
  have loc : TendstoLocallyUniformly F f l := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun x => ?_
    have e : Tendsto (fun p : ι × X => F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x)) :=
      HBall.tendsto_eval hm (tendsto_fst.eventually h) (ht.comp tendsto_fst) tendsto_snd
    exact (((lip.continuous.tendsto x).comp tendsto_snd).prodMk_nhds e).mono_right
      (nhds_le_uniformity _)
  have hc := tendstoLocallyUniformly_iff_forall_isCompact.mp loc cube isCompact_cube
  intro u hu
  filter_upwards [hc u hu, h] with i hi hb x
  obtain ⟨n, hn⟩ := exists_mem_cube_add x
  simpa only [hp x n, hb.periodic x n] using hi _ hn

lemma HBall.of_tendsto [l.NeBot] (hm : 3 ≤ m) (h : ∀ᶠ i in l, HBall m (F i) b)
    (ht : Tendsto F l (𝓝 f)) : HBall m f b := by
  exact HBall.of_tendstoUniformly h (HBall.tendstoUniformly hm h ht) tendsto_const_nhds

lemma isCompact_hBall (hm : 3 ≤ m) :
    IsCompact {f : X → E | HBall m f b} := by
  have hc : IsClosed {f : X → E | HBall m f b} := by
    refine isClosed_iff_frequently.mpr fun f hf => ?_
    let s := {f : X → E | HBall m f b}
    have : (𝓝[s] f).NeBot := frequently_mem_iff_neBot.mp hf
    exact HBall.of_tendsto (l := 𝓝[s] f) hm self_mem_nhdsWithin
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  refine (isCompact_pi_infinite (fun _ : X => isCompact_closedBall (0 : E) (embConst * b)))
    |>.of_isClosed_subset hc fun f hf x => ?_
  exact mem_closedBall_zero_iff.mpr (HBall.norm_le hf (by omega) x)

lemma HBall.tendsto_lower (hm : 3 ≤ m) (h : ∀ᶠ i in l, HBall m (F i) b)
    (ht : Tendsto F l (𝓝 f)) (hk : k < m) :
    ∀ ε > 0, ∀ᶠ i in l, HBall k (F i - f) ε := by
  intro ε hε
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hf := HBall.of_tendsto hm h ht
  have hsmall : Tendsto (fun t : ℝ => t⁻¹ * (b + b)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (b + b)
  obtain ⟨t, ht1, htε⟩ := ((eventually_ge_atTop 1).and
    (hsmall.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt (half_pos hε) (t ^ (k - 0))
  filter_upwards [h, Metric.tendstoUniformly_iff.mp (HBall.tendstoUniformly hm h ht) δ hδ]
    with i hi hd
  have hi' := hi.sub hf
  have lo := HBall.of_norm_le hi'.periodic hi'.continuous
    (r := δ) (fun x => by rw [← dist_eq_norm_sub, dist_comm]; exact (hd x).le)
  exact (lo.interp hi' k.zero_le hk ht1).mono ((add_le_add hδε.le htε.le).trans_eq (add_halves ε))

lemma HBall.tendstoUniformly_iteratedFDeriv (h : ∀ᶠ i in l, HBall m (F i) b)
    (ht : Tendsto F l (𝓝 f)) (hk : k + 3 ≤ m) :
    TendstoUniformly (fun i => iteratedFDeriv ℝ k (F i)) (iteratedFDeriv ℝ k f) l := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  rcases l.eq_or_neBot with rfl | _
  · simp
  have hm : 3 ≤ m := by omega
  have hk' : k + 2 < m := hk
  have hf := HBall.of_tendsto hm h ht
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (3 ^ k * embConst)
  filter_upwards [h, HBall.tendsto_lower hm h ht hk' δ hδ] with i hi hd x
  rw [dist_comm, dist_eq_norm_sub, ← Pi.sub_apply,
      ← iteratedFDeriv_sub (hi.contDiff hk'.le) (hf.contDiff hk'.le)]
  exact (hd.norm_iteratedFDeriv_le le_rfl x).trans_lt (by rwa [← mul_assoc])

lemma HBall.tendsto_pd (hm : 4 ≤ m) (h : ∀ᶠ i in l, HBall m (F i) b)
    (ht : Tendsto F l (𝓝 f)) (i : Fin 3) :
    Tendsto (fun j => SmoothBranching.pd i (F j)) l (𝓝 (SmoothBranching.pd i f)) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  have hx := (HBall.tendstoUniformly_iteratedFDeriv h ht (k := 1) hm).tendsto_at x
  let v : Fin 1 → X := fun _ => Pi.single i 1
  simpa only [iteratedFDeriv_one_apply] using! hx.eval_const v

lemma continuousOn_pd (hm : 4 ≤ m) (i : Fin 3) :
    ContinuousOn (SmoothBranching.pd i) {f : X → E | HBall m f b} := by
  intro f _
  exact HBall.tendsto_pd hm self_mem_nhdsWithin
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) i

lemma HBall.tendstoUniformly_pds (h : ∀ᶠ i in l, HBall m (F i) b)
    (ht : Tendsto F l (𝓝 f)) {L : List (Fin 3)} (hk : L.length + 3 ≤ m) :
    TendstoUniformly (fun i => SmoothBranching.pds L (F i)) (SmoothBranching.pds L f) l := by
  induction L using List.reverseRecOn generalizing f F m with
  | nil => exact HBall.tendstoUniformly hk h ht
  | append_singleton L i ih =>
    simp only [List.length_append, List.length_singleton] at hk
    simp only [pds_append, pds_cons, pds_nil]
    exact ih (m := m - 1) (h.mono fun j hj => hj.pd (by omega) (by omega) i)
      (HBall.tendsto_pd (by omega) h ht i) (by omega)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
