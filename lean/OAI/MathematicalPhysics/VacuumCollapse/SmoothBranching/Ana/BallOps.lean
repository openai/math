module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Ball
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Holo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import Mathlib.Analysis.Complex.Schwarz

/-!
# Gaussian ball calculus

Real derivative estimates for compositions and Taylor remainder on Gaussian
`C^k` balls, and holomorphic tube ball calculus including Cauchy estimates.

For compositions we use unweighted bounds on both arguments and a weighted
bound on their difference. By factoring differences smoothly on compacta,
the output differences admit weighted derivative bounds with linear dependence
on the input difference, and the remainder after linearization has a quadratic
bound. We also give an abstract Picard lemma in intersections of a tube ball
and a derivative ball.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

public section

noncomputable section

open SmoothBranching.Extensions

open scoped FastInstances FastInstances.Normed FastC

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ} {p q r a b : ℝ}

private theorem nat_le_inf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

/-! ## Pointwise jet norms -/

namespace CBall

variable {f : V 3 → E}

theorem jbound (hf : CBall q k f a) (x) : wt q x * jnorm k f x ≤ a := by
  rw [← le_div_iff₀' (wt_pos _ _), jnorm_le_iff]
  exact fun i hi => (le_div_iff₀' (wt_pos _ _)).mpr (hf.bound i hi x)

theorem jbound₀ (hf : CBall 0 k f a) (x) : jnorm k f x ≤ a := by
  simpa only [wt_zero, one_mul] using hf.jbound x

theorem value₀ (hf : CBall 0 k f a) (x) : ‖f x‖ ≤ a := by
  simpa only [wt_zero, one_mul] using hf.value x

theorem of_jbound (hs : ContDiff ℝ ∞ f) (hb : ∀ x, wt q x * jnorm k f x ≤ a) :
    CBall q k f a :=
  ⟨hs, fun _ hi x =>
    (mul_le_mul_of_nonneg_left (iteratedFDeriv_le_jnorm hi) (wt_nonneg _ _)).trans (hb x)⟩

theorem of_jbound₀ (hs : ContDiff ℝ ∞ f) (hb : ∀ x, jnorm k f x ≤ a) :
    CBall 0 k f a :=
  of_jbound hs (by simpa only [wt_zero, one_mul])

theorem contDiff (hf : CBall q k f a) : ContDiff ℝ k f := hf.smooth.of_le (nat_le_inf k)

theorem const (e : E) : CBall 0 k (fun _ => e) ‖e‖ :=
  of_jbound₀ contDiff_const fun _ => (jnorm_const ..).le

theorem fderiv (hf : CBall q (k+1) f a) : CBall q k (fderiv ℝ f) a :=
  of_jbound (hf.smooth.fderiv_right (by simp)) fun _ =>
    (mul_le_mul_of_nonneg_left jnorm_fderiv_le (wt_nonneg _ _)).trans (hf.jbound _)

theorem pd (hf : CBall q (k+1) f a) (i) : CBall q k (pd i f) a := by
  refine of_jbound (hf.fderiv.smooth.clm_apply contDiff_const) fun _ =>
    (mul_le_mul_of_nonneg_left ?_ (wt_nonneg _ _)).trans (hf.jbound _)
  exact jnorm_pd (by simpa only [Nat.cast_add, Nat.cast_one] using hf.contDiff.contDiffAt) _

theorem pds (l : List (Fin 3)) (hf : CBall q (k+l.length) f a) :
    CBall q k (pds l f) a := by
  induction l generalizing k with
  | nil => exact hf
  | cons i l ih =>
    rw [pds_cons]
    rw [List.length_cons, ← add_assoc, add_right_comm] at hf
    exact (ih hf).pd i

theorem of_compactSupport (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (q k) :
    ∃ a, CBall q k f a := by
  obtain ⟨a, ha⟩ := hc.exists_bound_of_continuousOn
    ((continuous_wt q).mul (hs.of_le (nat_le_inf k)).continuous_jnorm).continuousOn
  refine ⟨max 0 a, of_jbound hs fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (le_abs_self _).trans ((ha x hx).trans (le_max_right ..))
  · rw [jnorm_congr (notMem_tsupport_iff_eventuallyEq.mp hx), jnorm_zero_fun, mul_zero]
    exact le_max_left ..

/-! ### Products -/

private theorem pairAux {g : V 3 → F} (hf : CBall p k f a) (hg : CBall p k g a) :
    CBall p k (fun x => (f x, g x)) a := by
  apply of_jbound (hf.smooth.prodMk hg.smooth)
  intro x
  rw [jnorm_prodMk hf.contDiff.contDiffAt hg.contDiff.contDiffAt,
    mul_max_of_nonneg _ _ (wt_nonneg _ _)]
  exact max_le (hf.jbound _) (hg.jbound _)

theorem bilinear {g : V 3 → F} (hf : CBall p k f a) (hg : CBall q k g b)
    (B : E →L[ℝ] F →L[ℝ] G) :
    CBall (p+q) k (fun x => B (f x) (g x)) (‖B‖ * (2^k * a * b)) := by
  apply of_jbound ((B.contDiff.comp hf.smooth).clm_apply hg.smooth)
  intro x
  refine (mul_le_mul_of_nonneg_left
    (jnorm_bilinear B hf.contDiff.contDiffAt hg.contDiff.contDiffAt)
    (wt_nonneg _ _)).trans ?_
  calc
    _ = ‖B‖ * (2^k * (wt p x * jnorm k f x) * (wt q x * jnorm k g x)) := by
      rw [wt_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf.jbound _) (by positivity)) (hg.jbound _)
        (mul_nonneg (wt_nonneg _ _) (jnorm_nonneg ..))
        (mul_nonneg (by positivity) hf.nonneg)) (norm_nonneg B)

theorem bilinear₁ {g : V 3 → F} (hf : CBall p k f a) (hg : CBall q k g b)
    (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1) :
    CBall (p+q) k (fun x => B (f x) (g x)) (2^k * a * b) :=
  (hf.bilinear hg B).mono (mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (by positivity) hf.nonneg) hg.nonneg) hB)

theorem clm_apply {L : V 3 → E →L[ℝ] F} (hL : CBall p k L a) (hf : CBall q k f b) :
    CBall (p+q) k (fun x => L x (f x)) (2^k * a * b) :=
  hL.bilinear₁ hf (ContinuousLinearMap.id ℝ _) ContinuousLinearMap.norm_id_le

theorem smul_apply {g : V 3 → ℝ} (hg : CBall p k g a) (hf : CBall q k f b) :
    CBall (p+q) k (fun x => g x • f x) (2^k * a * b) :=
  hg.bilinear₁ hf (ContinuousLinearMap.lsmul ℝ ℝ) ContinuousLinearMap.opNorm_lsmul_le

theorem mul {f g : V 3 → ℝ} (hf : CBall p k f a) (hg : CBall q k g b) :
    CBall (p+q) k (fun x => f x * g x) (2^k * a * b) :=
  hf.smul_apply hg

end CBall

/-! ## Composition -/

section Composition

variable {K U : Set E} {g : E → F}

/-- Smooth composition preserves unweighted balls up to constants. -/
theorem exists_comp_bound (hK : IsCompact K) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x)
    (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {u : V 3 → E}, (∀ x, u x ∈ K) → CBall 0 k u M → CBall 0 k (g ∘ u) C := by
  have hg' (x) (hx : x ∈ K) := (hg x hx).of_le (nat_le_inf k)
  have hc : ContinuousOn (jnorm k g) K :=
    fun x hx => (hg' x hx).continuousAt_jnorm.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max 1 (↑k.factorial * B * max 1 M ^ k), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro u hu h
  apply CBall.of_jbound₀ (contDiff_iff_contDiffAt.mpr fun x =>
    (hg _ (hu x)).comp _ h.smooth.contDiffAt)
  intro x
  have hBx : jnorm k g (u x) ≤ B := (le_abs_self _).trans (hB _ (hu x))
  have hfac : 0 ≤ (k.factorial : ℝ) := by positivity
  refine (jnorm_comp (hg' _ (hu x)) h.contDiff.contDiffAt).trans (le_max_of_le_right ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hBx hfac)
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl (h.jbound₀ x)) _)
    (by positivity) (mul_nonneg hfac ((jnorm_nonneg ..).trans hBx))

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- The weighted difference estimate for smooth composition. On bounded unweighted
balls with range in a fixed compact, the constant is uniform even in the weight. -/
theorem comp_sub_estimate (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {u v : V 3 → E} {q a : ℝ}, (∀ x, u x ∈ K) → (∀ x, v x ∈ K) →
      CBall 0 k u M → CBall 0 k v M → CBall q k (u - v) a →
      CBall q k (g ∘ u - g ∘ v) (C * a) := by
  obtain ⟨s, hs', heq, -⟩ := PDE.exists_smooth_secant hK hU hs hg
  obtain ⟨C, hC0, hC⟩ := exists_comp_bound (hK.prod hK) (fun _ _ => hs'.contDiffAt) k M
  refine ⟨2^k * C, by positivity, ?_⟩
  intro u v q a hu hv hu' hv' huv
  have h := (hC (fun x => ⟨hu x, hv x⟩) (CBall.pairAux hu' hv')).clm_apply huv
  rw [zero_add] at h
  rw [show g ∘ u - g ∘ v = fun x => s (u x, v x) ((u - v) x) from
    funext fun x => heq _ (hu x) _ (hv x)]
  exact h

/-- Weighted estimate for differences of linearization remainders, allowing
different weights on the two factors. -/
theorem comp_rem_estimate (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hg : ContDiffOn ℝ ∞ g U) (k : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {u v z : V 3 → E} {p q a b : ℝ},
      (∀ x, u x ∈ K) → (∀ x, v x ∈ K) → (∀ x, z x ∈ K) →
      CBall 0 k u M → CBall 0 k v M → CBall 0 k z M →
      CBall p k (u - z) a → CBall p k (v - z) a → CBall q k (u - v) b →
      CBall (p+q) k (fun x => g (u x) - g (v x) - fderiv ℝ g (z x) (u x - v x))
        (C * a * b) := by
  obtain ⟨s, hs', heq, hd⟩ := PDE.exists_smooth_secant hK hU hs hg
  obtain ⟨C, hC0, hC⟩ := comp_sub_estimate (hK.prod hK) isOpen_univ (subset_univ _)
    hs'.contDiffOn k M
  refine ⟨2^k * C, by positivity, ?_⟩
  intro u v z p q a b hu hv hz hu' hv' hz' huz hvz hb
  have h := hC (fun x => ⟨hu x, hv x⟩) (fun x => ⟨hz x, hz x⟩)
    (CBall.pairAux hu' hv') (CBall.pairAux hz' hz') (CBall.pairAux huz hvz)
  rw [mul_assoc ((2:ℝ)^k) C,
    show (fun x => g (u x) - g (v x) - fderiv ℝ g (z x) (u x - v x)) =
      fun x => (s (u x, v x) - s (z x, z x)) (u x - v x) from
      funext fun x => by rw [heq _ (hu x) _ (hv x), hd _ (hz x)]; rfl]
  exact h.clm_apply hb

end Composition

/-! ## Comparing weights -/

/-- Completing the square. -/
theorem wt_shift (hp : p < q) (x y) :
    wt p x ≤ wt (p*q / (q-p)) (x-y) * wt q y := by
  unfold wt rSq
  rw [← Real.exp_add, Real.exp_le_exp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply, ← sub_le_iff_le_add, div_mul_eq_mul_div,
    le_div_iff₀ (sub_pos.mpr hp)]
  nlinarith only [sq_nonneg (p * x i - q * y i)]

theorem exists_wt_shift (hp : p < q) (R : ℝ) :
    ∃ C > 0, ∀ x y, dist x y ≤ R → wt p x ≤ C * wt q y := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V 3) R).exists_bound_of_continuousOn
    (continuous_wt (p*q / (q-p))).continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro x y hxy
  rw [dist_eq_norm] at hxy
  have hb := hB (x-y) (by simpa only [Metric.mem_closedBall, dist_zero_right])
  exact (wt_shift hp x y).trans (mul_le_mul_of_nonneg_right
    (le_max_of_le_right ((le_abs_self _).trans hb)) (wt_nonneg _ _))

open Metric

theorem real_lipschitz (z w) : dist (real z) (real w) ≤ dist z w := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact embV.norm_re_le _

theorem imag_lipschitz (z w) : dist (imag z) (imag w) ≤ dist z w := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact norm_imag_le _

theorem ball_subset_tube {z : Vc} {d : ℝ} (h : ‖imag z‖ + d ≤ r) :
    ball z d ⊆ tube r := by
  intro w hw
  have : dist (imag w) (imag z) < d := (imag_lipschitz w z).trans_lt hw
  change ‖imag w‖ < r
  have ht := dist_triangle (imag w) (imag z) 0
  rw [dist_zero_right, dist_zero_right] at ht
  exact ht.trans_lt ((add_lt_add_left this _).trans_le ((add_comm _ _).le.trans h))

theorem ball_cpx_subset_tube (x : V 3) : ball (cpx x) r ⊆ tube r :=
  ball_subset_tube (by simp)

theorem convex_tube (r) : Convex ℝ (tube r) := by
  have : tube r = imag.toLinearMap ⁻¹' ball 0 r := by
    ext x
    simp [tube, mem_ball]
  rw [this]
  exact (convex_ball _ _).linear_preimage _

/-! ## Restricting holomorphic extensions -/

namespace Emb

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [NormedSpace ℂ F] (i : Emb A B) (e : Emb E F)
  {f : A → E} {g : B → F} {x : A}

theorem analyticAt_of_ext (hg : AnalyticAt ℂ g (i.coe x))
    (he : ∀ᶠ y in 𝓝 x, g (i.coe y) = e.coe (f y)) :
    AnalyticAt ℝ f x := by
  refine ((e.re.analyticAt _).comp (hg.restrictScalars.comp (i.coe.analyticAt _))).congr ?_
  filter_upwards [he] with y hy using by simp only [Function.comp_apply, hy, re_coe]

theorem fderiv_ext (hg : DifferentiableAt ℂ g (i.coe x))
    (hf : DifferentiableAt ℝ f x)
    (he : ∀ᶠ y in 𝓝 x, g (i.coe y) = e.coe (f y)) (v : A) :
    fderiv ℂ g (i.coe x) (i.coe v) = e.coe (fderiv ℝ f x v) := by
  have h := (hg.hasFDerivAt.restrictScalars ℝ).comp x i.coe.hasFDerivAt
  have h' := e.coe.hasFDerivAt.comp x hf.hasFDerivAt
  have he' : g ∘ i.coe =ᶠ[𝓝 x] e.coe ∘ f := he
  exact DFunLike.congr_fun (h.unique (h'.congr_of_eventuallyEq he')) v

variable [CompleteSpace E] [CompleteSpace F]

theorem iterated_ext (hg : AnalyticAt ℂ g (i.coe x))
    (he : ∀ᶠ y in 𝓝 x, g (i.coe y) = e.coe (f y))
    (n : ℕ) (v : Fin n → A) :
    iteratedFDeriv ℂ n g (i.coe x) (fun j => i.coe (v j)) =
      e.coe (iteratedFDeriv ℝ n f x v) := by
  induction n generalizing x with
  | zero =>
    rw [iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
    exact he.self_of_nhds
  | succ n ih =>
    have hf := analyticAt_of_ext i e hg he
    have hn : (n : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    have dg := hg.contDiffAt.differentiableAt_iteratedFDeriv hn
    have df := hf.contDiffAt.differentiableAt_iteratedFDeriv hn
    rw [dg.iteratedFDeriv_succ_apply_left', df.iteratedFDeriv_succ_apply_left']
    refine fderiv_ext i e (dg.continuousMultilinear_apply_const _)
      (df.continuousMultilinear_apply_const _) ?_ _
    filter_upwards [i.coe.continuous.continuousAt.eventually hg.eventually_analyticAt,
      he.eventually_nhds] with y hgy hey
    exact ih hgy hey (Fin.tail v)

theorem norm_iterated_le (hg : AnalyticAt ℂ g (i.coe x))
    (he : ∀ᶠ y in 𝓝 x, g (i.coe y) = e.coe (f y))
    (n : ℕ) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ‖iteratedFDeriv ℂ n g (i.coe x)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  simpa only [iterated_ext i e hg he n, norm_coe] using
    (iteratedFDeriv ℂ n g (i.coe x)).le_opNorm (fun j => i.coe (v j))

end Emb

/-! ## Products on tubes -/

section

variable {E' F' G' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedSpace ℂ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace ℂ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedSpace ℂ G']
  {e : Emb E E'} {d : Emb F F'} {g : Emb G G'}
  {u : V 3 → E} {v : V 3 → F}

theorem TBall.bilinear (hu : TBall e p r u a) (hv : TBall d q r v b)
    (A : E → F → G) (B : E' →L[ℂ] F' →L[ℂ] G')
    (hAB : ∀ x y, B (e.coe x) (d.coe y) = g.coe (A x y)) :
    TBall g (p+q) r (fun x => A (u x) (v x)) (‖B‖ * a * b) := by
  obtain ⟨u', heu, hbu⟩ := hu.ext
  obtain ⟨v', hev, hbv⟩ := hv.ext
  refine ⟨hu.pos, fun z => B (u' z) (v' z), ⟨?_, ?_⟩, ?_⟩
  · intro; rw [heu.eq, hev.eq, hAB]
  · exact (B.differentiable.comp_differentiableOn heu.diff).clm_apply hev.diff
  · intro z hz
    refine (mul_le_mul_of_nonneg_left (B.le_opNorm₂ _ _) (wt_nonneg _ _)).trans ?_
    calc
      _ = ‖B‖ * (wt p (real z) * ‖u' z‖) * (wt q (real z) * ‖v' z‖) := by
        rw [wt_add]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hbu _ hz) (norm_nonneg B))
        (hbv _ hz) (mul_nonneg (wt_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg B) hu.nonneg)

theorem TBound.bilinear (hu : TBound e p u) (hv : TBound d q v)
    (A : E → F → G) (B : E' →L[ℂ] F' →L[ℂ] G')
    (hAB : ∀ x y, B (e.coe x) (d.coe y) = g.coe (A x y)) :
    TBound g (p+q) (fun x => A (u x) (v x)) := by
  obtain ⟨_, ⟨_, hu⟩, _, hv⟩ := (hu.eventually_ball.and hv.eventually_ball).exists
  exact (hu.bilinear hv A B hAB).toTBound

theorem TBound.smul_apply {u : V 3 → ℝ} (hu : TBound embR p u) (hv : TBound d q v) :
    TBound d (p+q) (fun x => u x • v x) := by
  apply hu.bilinear hv (· • ·) (ContinuousLinearMap.lsmul ℂ ℂ)
  intro x y
  rw [map_smul]
  exact IsScalarTower.algebraMap_smul ℂ x (d.coe y)

theorem TBound.mul {u v : V 3 → ℝ} (hu : TBound embR p u) (hv : TBound embR q v) :
    TBound embR (p+q) (fun x => u x * v x) :=
  hu.smul_apply hv

end

/-! ## Change of scale -/

theorem rSq_smul (c : ℝ) (x) : rSq (c • x) = c^2 * rSq x := by
  simp only [rSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem wt_smul (q c : ℝ) (x) : wt q (c • x) = wt (q*c^2) x := by
  unfold wt; rw [rSq_smul, mul_assoc]

theorem CBall.scale {f : V 3 → E} (h : CBall q k f a) (c : ℝ) :
    CBall (q*c^2) k (fun x => f (c • x)) (max 1 |c| ^ k * a) := by
  let L := c • ContinuousLinearMap.id ℝ (V 3)
  have hL : ‖L‖ = |c| := by simp [L, norm_smul]
  apply CBall.of_jbound (h.smooth.comp L.contDiff)
  intro x
  rw [← wt_smul]
  refine (mul_le_mul_of_nonneg_left (jnorm_comp_clm L h.contDiff.contDiffAt)
    (wt_nonneg _ _)).trans ?_
  rw [mul_left_comm, hL]
  exact mul_le_mul_of_nonneg_left (h.jbound _) (by positivity)

section

variable [NormedSpace ℂ F] {e : Emb E F} {f : V 3 → E}

theorem TBall.scale (h : TBall e q r f a) (c : ℝ) :
    TBall e (q*c^2) (r / max 1 |c|) (fun x => f (c • x)) a := by
  have hmap : MapsTo (fun z => c • z) (tube (r / max 1 |c|)) (tube r) := by
    intro z hz
    change ‖imag (c • z)‖ < r
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < max 1 |c|)).mp hz)
  obtain ⟨g, hg, hb⟩ := h.ext
  refine ⟨div_pos h.pos (by positivity), fun z => g (c • z), ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [← map_smul, hg.eq]
  · have h₀ : DifferentiableOn ℂ (id : Vc → Vc) (tube (r / max 1 |c|)) := differentiableOn_id
    exact hg.diff.comp (h₀.const_smul c) hmap
  · intro z hz
    rw [← wt_smul, ← map_smul]
    exact hb _ (hmap hz)

theorem TBound.scale (h : TBound e q f) (c : ℝ) :
    TBound e (q*c^2) (fun x => f (c • x)) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.scale c).toTBound

end

/-! ## Cauchy estimates -/

variable [NormedSpace ℂ F] {e : Emb E F} {f : V 3 → E} {g : Vc → F}

section

variable [CompleteSpace F]

/-- Real analyticity of a restriction. -/
theorem ExtendsTube.analyticAt (h : ExtendsTube e r f g) (hr : 0 < r) (x) :
    AnalyticAt ℝ f x :=
  Emb.analyticAt_of_ext embV e
    (Holo.analyticOnNhd (isOpen_tube _) h.diff _ (cpx_mem_tube hr x)) (Eventually.of_forall h.eq)

theorem TBound.analyticAt (h : TBound e q f) (x) : AnalyticAt ℝ f x := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, he, -⟩ := h.ext
  exact he.analyticAt h.pos x

theorem TBall.analyticAt (h : TBall e q r f a) (x) : AnalyticAt ℝ f x :=
  h.toTBound.analyticAt x

variable [CompleteSpace E]

theorem TBound.smooth (h : TBound e q f) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x => (h.analyticAt x).contDiffAt

theorem TBall.smooth (h : TBall e q r f a) : ContDiff ℝ ∞ f :=
  h.toTBound.smooth

/-- Cauchy estimate on real slice from a local extension. -/
theorem norm_iteratedFDeriv_le_of_extension (e : Emb E F) (x) (hr : 0 < r)
    (he : ∀ᶠ y in 𝓝 x, g (cpx y) = e.coe (f y))
    (hd : DifferentiableOn ℂ g (ball (cpx x) r)) (hb : ∀ z ∈ ball (cpx x) r, ‖g z‖ ≤ a) (n) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (2 * n / r) ^ n * a :=
  (Emb.norm_iterated_le embV e (Holo.analyticOnNhd isOpen_ball hd _ (mem_ball_self hr))
    he n).trans (Holo.norm_iteratedFDeriv_le hr hd hb n)

/-- Cauchy estimate in an unweighted tube ball. -/
theorem TBall.cauchy₀ (h : TBall e 0 r f a) (n x) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (2 * n / r) ^ n * a := by
  obtain ⟨_, he, hb⟩ := h.ext
  refine norm_iteratedFDeriv_le_of_extension e x h.pos (Eventually.of_forall he.eq)
    (he.diff.mono (ball_cpx_subset_tube _)) (fun z hz => ?_) n
  simpa only [wt_zero, one_mul] using hb z (ball_cpx_subset_tube _ hz)

/-- Weighted Cauchy estimates with a loss `p < q`. -/
theorem TBound.cauchy (h : TBound e q f) (hp : p < q) :
    ∃ A > 0, ∀ n x, wt p x * ‖iteratedFDeriv ℝ n f x‖ ≤ (A * n) ^ n * A := by
  obtain ⟨r, a, h⟩ := h
  obtain ⟨C, hC, hshift⟩ := exists_wt_shift hp r
  have hr := h.pos
  let A := max (2 / r) (C * a)
  have hA : 0 < A := by positivity
  refine ⟨A, hA, fun n x => ?_⟩
  obtain ⟨_, he, hb⟩ := h.ext
  rw [← le_div_iff₀' (wt_pos ..), mul_div_assoc]
  refine (norm_iteratedFDeriv_le_of_extension e x h.pos (Eventually.of_forall he.eq)
    (he.diff.mono (ball_cpx_subset_tube _)) (a := A / wt p x) ?_ n).trans ?_
  · intro z hz
    have hzx : dist (real z) x ≤ r :=
      (real_lipschitz z (cpx x)).trans (le_of_lt hz)
    rw [dist_comm] at hzx
    rw [le_div_iff₀' (wt_pos ..)]
    refine (mul_le_mul_of_nonneg_right (hshift _ _ hzx) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb z (ball_cpx_subset_tube _ hz)) hC.le).trans
      (le_max_right ..)
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg n)) _)
      (div_nonneg hA.le (wt_nonneg ..))

theorem TBound.cBall (h : TBound e q f) (hp : p < q) (k) : ∃ a, CBall p k f a := by
  obtain ⟨A, -, hA⟩ := h.cauchy hp
  refine ⟨(Finset.range (k+1)).sup' (by simp) (fun n => (A * n) ^ n * A),
    h.smooth, fun m hm x => (hA m x).trans ?_⟩
  exact Finset.le_sup' (fun n : ℕ => (A * n) ^ n * A) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

theorem TBound.cBall₀ (h : TBound e 0 f) (k) : ∃ a, CBall 0 k f a := by
  obtain ⟨r, a, h⟩ := h
  refine ⟨(Finset.range (k+1)).sup' (by simp) (fun n => (2 * n / r) ^ n * a),
    h.smooth, fun m hm x => ?_⟩
  rw [wt_zero, one_mul]
  exact (h.cauchy₀ m x).trans (Finset.le_sup' (fun n : ℕ => (2 * n / r) ^ n * a)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

omit [CompleteSpace E]

/-- Differentiation of tube extensions. -/
theorem ExtendsTube.pd (h : ExtendsTube e r f g) (hr : 0 < r) (i) :
    ExtendsTube e r (pd i f) (fun z => fderiv ℂ g z (cpx (Pi.single i 1))) :=
  ⟨fun x => Emb.fderiv_ext embV e
    (h.diff.differentiableAt ((isOpen_tube _).mem_nhds (cpx_mem_tube hr x)))
    (h.analyticAt hr x).differentiableAt (Eventually.of_forall h.eq) _,
   Holo.differentiableOn_direction (isOpen_tube _) h.diff _⟩

theorem TBall.pd (h : TBall e 0 r f a) (i) :
    TBall e 0 (r/2) (pd i f) (2*a / (r/2)) := by
  obtain ⟨g, he, hb⟩ := h.ext
  refine ⟨half_pos h.pos, _, (he.pd h.pos i).shrink (half_le_self h.pos.le), fun z hz => ?_⟩
  have hs : ball z (r/2) ⊆ tube r :=
    ball_subset_tube ((add_le_add_left (le_of_lt hz) _).trans_eq (add_halves r))
  simp only [wt_zero, one_mul] at hb ⊢
  refine ((fderiv ℂ g z).le_opNorm _).trans ?_
  simp only [cpx, Emb.norm_coe, Pi.norm_single, norm_one, mul_one]
  exact Holo.norm_fderiv_le (half_pos h.pos) (he.diff.mono hs) (fun w hw => hb _ (hs hw))

theorem TBound.pd (h : TBound e 0 f) (i) : TBound e 0 (pd i f) := by
  obtain ⟨_, _, h⟩ := h
  exact (h.pd i).toTBound

theorem TBound.pds (h : TBound e 0 f) (l) : TBound e 0 (pds l f) := by
  induction l with
  | nil => exact h
  | cons i l ih => rw [pds_cons]; exact ih.pd i

end

/-! ## Holomorphic composition -/

/-- On sufficiently thin tubes a bounded extension stays close to the values
on the real slice. -/
theorem TBound.ext_close (h : TBound e 0 f) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ g, ExtendsTube e r f g ∧
      ∀ z ∈ tube r, dist (g z) (e.coe (f (real z))) < δ := by
  obtain ⟨R, a, h⟩ := h
  obtain ⟨g, he, hb⟩ := h.ext
  simp only [wt_zero, one_mul] at hb
  have ht : Tendsto (fun r => (a+a) / R * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun x => x) (𝓝[>] (0 : ℝ)) (𝓝 0)
      from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul ((a+a) / R)
  filter_upwards [ht.eventually_lt_const hδ, Ioc_mem_nhdsGT h.pos] with r hr hrR
  refine ⟨g, he.shrink hrR.2, fun z hz => ?_⟩
  have hzx : dist z (cpx (real z)) < r := by rw [dist_cpx_real]; exact hz
  rw [← he.eq]
  apply lt_of_le_of_lt _ hr
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (he.diff.mono (ball_cpx_subset_tube _)) (R₂ := a+a) ?_ (hzx.trans_le hrR.2)).trans
      (mul_le_mul_of_nonneg_left hzx.le (div_nonneg (add_nonneg h.nonneg h.nonneg) h.pos.le))
  exact fun w hw => (dist_le_norm_add_norm ..).trans
    (add_le_add (hb _ (ball_cpx_subset_tube _ hw)) (hb _ (cpx_mem_tube h.pos _)))

theorem TBound.ext_cthickening (h : TBound e 0 f) {K : Set E} (hf : ∀ x, f x ∈ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ g, ExtendsTube e r f g ∧
      MapsTo g (tube r) (cthickening δ (e.coe '' K)) := by
  filter_upwards [h.ext_close hδ] with r hr
  obtain ⟨g, he, hb⟩ := hr
  exact ⟨g, he, fun z hz => mem_cthickening_of_dist_le _ _ _ _
    ⟨_, hf (real z), rfl⟩ (hb z hz).le⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

/-- If the outer function has an analytic extension on a neighborhood of a
compact containing the real values, the composition stays tube bounded. -/
theorem TBound.comp [FiniteDimensional ℝ F] [CompleteSpace H]
    (h : TBound e 0 f) {K : Set E} (hK : IsCompact K) (hf : ∀ x, f x ∈ K)
    {d : Emb G H} {u : E → G} {v : F → H}
    (hv : ∀ x ∈ K, v (e.coe x) = d.coe (u x) ∧ AnalyticAt ℂ v (e.coe x)) :
    TBound d 0 (u ∘ f) := by
  have hS := hK.image e.coe.continuous
  obtain ⟨δ, hδ, hs⟩ := hS.exists_cthickening_subset_open (isOpen_analyticAt ℂ v)
    (image_subset_iff.mpr fun x hx => (hv x hx).2)
  have han : AnalyticOnNhd ℂ v (cthickening δ (e.coe '' K)) := fun _ hx => hs hx
  obtain ⟨a, ha⟩ := hS.cthickening.exists_bound_of_continuousOn han.continuousOn
  obtain ⟨r, ⟨g, he, hb⟩, hr⟩ := ((h.ext_cthickening hf hδ).and self_mem_nhdsWithin).exists
  refine ⟨r, a, hr, v ∘ g, ⟨?_, han.differentiableOn.comp he.diff hb⟩, ?_⟩
  · intro x
    rw [Function.comp_apply, he.eq]
    exact (hv _ (hf x)).1
  · intro z hz
    rw [wt_zero, one_mul]
    exact ha _ (hb hz)

/-! ## Picard iteration in tube balls -/

theorem TBall.unweighted (h : TBall e q r f a) (hq : 0 ≤ q) (x) : ‖f x‖ ≤ a := by
  simpa only [wt_zero, one_mul] using (h.lower hq).value x

section

variable [CompleteSpace E] [CompleteSpace F]

/-- Completeness property: summable series with nonnegative weight exponent. -/
theorem TBall.tsum (hq : 0 ≤ q) {u : ℕ → V 3 → E} {b : ℕ → ℝ}
    (hu : ∀ n, TBall e q r (u n) (b n)) (hb : HasSum b a) :
    TBall e q r (fun x => ∑' n, u n x) a := by
  choose g he hbound using fun n => (hu n).ext
  refine ⟨(hu 0).pos, fun z => ∑' n, g n z, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [e.coe.map_tsum (hb.summable.of_norm_bounded (fun n => (hu n).unweighted hq x))]
    exact tsum_congr fun n => (he n).eq x
  · have hb' : ∀ n, ∀ z ∈ tube r, ‖g n z‖ ≤ b n := fun n z hz =>
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_wt hq _)).trans (hbound n _ hz)
    exact Holo.limit (isOpen_tube _) (tendstoUniformlyOn_tsum_nat hb.summable hb')
      (Eventually.of_forall fun _ => DifferentiableOn.fun_sum fun n _ => (he n).diff)
  · intro z hz
    rw [← le_div_iff₀' (wt_pos ..)]
    exact tsum_of_norm_bounded (hb.div_const _) fun n =>
      (le_div_iff₀' (wt_pos ..)).mpr (hbound n _ hz)

private theorem halfSeries (a : ℝ) :
    HasSum (fun n => a * (1/2) ^ n / 2) a := by
  have h := ((hasSum_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)).mul_left a).div_const 2
  rwa [show a * (1 - 1/2)⁻¹ / 2 = a by ring] at h

private theorem tBall_limit_half (hq : 0 ≤ q) {u : ℕ → V 3 → E}
    (hu : ∀ n, TBall e q r (u (n+1) - u n) (a * (1/2) ^ n / 2)) (h0 : u 0 = 0) :
    ∃ f, ∀ n, TBall e q r (f - u n) (a * (1/2) ^ n) := by
  let f := fun x => ∑' n, (u (n+1) x - u n x)
  refine ⟨f, fun n => ?_⟩
  have he : f - u n = fun x => ∑' i, (u (i+n+1) - u (i+n)) x := by
    funext x
    have h : Summable (fun i => u (i+1) x - u i x) :=
      (halfSeries a).summable.of_norm_bounded (fun i => (hu i).unweighted hq x)
    rw [Pi.sub_apply, sub_eq_iff_eq_add']
    have hadd := h.sum_add_tsum_nat_add n
    rw [Finset.sum_range_sub (fun i => u i x), h0, Pi.zero_apply, sub_zero] at hadd
    exact hadd.symm
  rw [he]
  refine TBall.tsum hq (fun i => ?_) (halfSeries _)
  rw [mul_assoc, ← pow_add, add_comm n i]
  exact hu (i+n)

/-- Bounds on the real slice pass to limits in the tube norm. -/
theorem cBall_of_tBall_limit {u : ℕ → V 3 → E} {b : ℕ → ℝ}
    (hu : ∀ n, CBall q k (u n) a) (h : ∀ n, TBall e 0 r (f - u n) (b n))
    (hb : Tendsto b atTop (𝓝 0)) : CBall q k f a := by
  have hf : ContDiff ℝ ∞ f := by
    simpa only [Pi.sub_apply, sub_add_cancel] using (h 0).smooth.add (hu 0).smooth
  refine ⟨hf, fun m hm x => ?_⟩
  have ht : Tendsto (fun n => iteratedFDeriv ℝ m (u n) x) atTop
      (𝓝 (iteratedFDeriv ℝ m f x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hl : Tendsto (fun n => (2 * m / r) ^ m * b n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hb.const_mul ((2 * m / r) ^ m)
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hl
    rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply
      (hf.of_le (nat_le_inf m)).contDiffAt
      ((hu n).smooth.of_le (nat_le_inf m)).contDiffAt]
    exact (h n).cauchy₀ m x
  exact le_of_tendsto' (ht.norm.const_mul _) (fun n => (hu n).bound _ hm x)

end

/-- Intersection of tube and real balls. -/
@[expose] def TCBall (e : Emb E F) (q r : ℝ) (k : ℕ) (a b : ℝ) (f : V 3 → E) : Prop :=
  TBall e q r f a ∧ CBall q k f b

/-- Picard iteration in an intersection of two balls. Contraction is needed
only in the tube norm; for the real ball we require only invariance. -/
structure TubePicard (e : Emb E F) (q r : ℝ) (k : ℕ) (a b : ℝ)
    (T : (V 3 → E) → V 3 → E) : Prop where
  weight : 0 ≤ q
  radius : 0 ≤ b
  small : TBall e q r (T 0) (a/2)
  contraction : ∀ {f g d}, TCBall e q r k a b f → TCBall e q r k a b g →
    TBall e q r (f - g) d → d ≤ a → TBall e q r (T f - T g) (d/2)
  invariant : ∀ {f}, TCBall e q r k a b f → CBall q k (T f) b

namespace TubePicard

variable {T : (V 3 → E) → V 3 → E} (ht : TubePicard e q r k a b T)

include ht

private theorem nonneg : 0 ≤ a := by linarith only [ht.small.nonneg]

theorem zero : TCBall e q r k a b 0 :=
  ⟨(TBall.zero ht.small.pos).mono ht.nonneg, CBall.zero.mono ht.radius⟩

theorem maps (hf : TCBall e q r k a b f) : TCBall e q r k a b (T f) := by
  refine ⟨?_, ht.invariant hf⟩
  have hd := ht.contraction hf ht.zero (by rw [sub_zero]; exact hf.1) le_rfl
  simpa only [sub_add_cancel, add_halves] using hd.add ht.small

private theorem bound_le (n : ℕ) : a * (1/2)^n ≤ a :=
  mul_le_of_le_one_right ht.nonneg (pow_le_one₀ (by norm_num) (by norm_num))

private theorem iterates (n : ℕ) : TCBall e q r k a b (T^[n] 0) := by
  induction n with
  | zero => exact ht.zero
  | succ n ih => rw [Function.iterate_succ_apply']; exact ht.maps ih

private theorem diffs (n : ℕ) :
    TBall e q r (T^[n+1] 0 - T^[n] 0) (a * (1/2)^n / 2) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one, Function.iterate_zero_apply, sub_zero]
    exact ht.small
  | succ n ih =>
    rw [Function.iterate_succ_apply' T n, Function.iterate_succ_apply' T (n+1)]
    rw [pow_succ, ← mul_assoc, mul_one_div]
    exact ht.contraction (ht.iterates (n+1)) (ht.iterates n) ih
      ((div_le_div_of_nonneg_right (ht.bound_le n) (by norm_num)).trans (half_le_self ht.nonneg))

variable [CompleteSpace E] [CompleteSpace F]

theorem fixedPoint :
    ∃ f, TCBall e q r k a b f ∧ T f = f ∧
      ∀ n, TBall e q r (f - T^[n] 0) (a * (1/2)^n) := by
  obtain ⟨f, hf⟩ := tBall_limit_half ht.weight (u := fun n => T^[n] 0) ht.diffs rfl
  have hl : Tendsto (fun n : ℕ => a * (1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul a
  have hb : TCBall e q r k a b f :=
    ⟨by simpa only [Function.iterate_zero_apply, sub_zero, pow_zero, mul_one] using hf 0,
     cBall_of_tBall_limit (fun n => (ht.iterates n).2) (fun n => (hf n).lower ht.weight) hl⟩
  refine ⟨f, hb, ?_, hf⟩
  funext x
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto' hl fun n => ?_
  have hd := (ht.contraction hb (ht.iterates n) (hf n) (ht.bound_le n)).sub (hf (n+1))
  rw [Function.iterate_succ_apply', sub_sub_sub_cancel_right,
      pow_succ, ← mul_assoc, mul_one_div, add_halves] at hd
  exact hd.unweighted ht.weight x

end TubePicard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
