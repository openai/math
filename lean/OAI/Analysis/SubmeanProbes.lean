module

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import OAI.NumberTheory.Transcendence.Shared.Laplacian
public import OAI.Analysis.Harmonic.CircleMeasure
import OAI.NumberTheory.Transcendence.Shared.TensorPoly
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Laplacian bounds from discrete submean probes

A discrete submean inequality on short probes gives a Laplacian inequality
for any smooth function touching the initial function from above. The
states may lie in a subset of a finite-dimensional normed space.
-/

namespace OAI.Analysis

open Filter Set Metric InnerProductSpace Real Laplacian MeasureTheory
open scoped Topology
open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open scoped OAI.Analysis.Harmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A discrete submean probe of duration `n * δ ^ 2`. -/
public structure SubmeanProbe (S : Set E) (x : E) (p : E → ℂ → E)
    (F : E → ℝ) (c η : ℝ) (δ : ℝ) (n : ℕ) (Y : ℕ → E → ℝ) : Prop where
  pos : 0 < δ
  nz : 0 < n
  start : ∀ y ∈ S, Y 0 y ≤ F y
  rough : ∀ j ≤ n, ∀ y ∈ S, Y j y ≤ F y + η
  last : F x - c * (n * δ ^ 2) ≤ Y n x
  submean : ∀ j < n, ∀ y ∈ S,
    let f := fun ζ : Circle ↦ Y j (p y (δ • (ζ : ℂ)))
    Integrable f circleMeasure ∧ Y (j + 1) y ≤ ∫ ζ, f ζ ∂circleMeasure

/-- The state `x` admits discrete submean probes of arbitrarily short duration. -/
@[expose] public def HasSubmeanProbes (S : Set E) (x : E) (p : E → ℂ → E)
    (F : E → ℝ) (c : ℝ) : Prop :=
  ∀ η, 0 < η → ∃ δ n Y, SubmeanProbe S x p F c η δ n Y ∧ δ ≤ η ∧ (n : ℝ) * δ ^ 2 ≤ η

section smooth

open Function

variable {U B : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma partial_D {f : E → U → B} {q : E × U} {m : WithTop ℕ∞}
    (hf : ContDiffAt ℝ (m + 1) (uncurry f) q) :
    ContDiffAt ℝ m (uncurry (fun y ↦ fderiv ℝ (f y))) q := by
  have h : ContDiffAt ℝ (m + 1)
      (uncurry (fun y : E × U ↦ f y.1)) (q, q.2) :=
    hf.comp (f := fun z ↦ (z.1.1, z.2)) (q, q.2) (by fun_prop)
  exact h.fderiv (g := Prod.snd) (by fun_prop) le_rfl

public lemma continuousAt_partial_laplacian {f : E → ℂ → B} {q : E × ℂ}
    (hf : ContDiffAt ℝ 2 (uncurry f) q) :
    ContinuousAt (fun y ↦ Δ (f y.1) y.2) q := by
  have H : ContinuousAt
      (fun y ↦ fderiv ℝ (fderiv ℝ (f y.1)) y.2) q :=
    (partial_D (m := 0) (partial_D (m := 1) hf)).continuousAt
  simp only [Lap.coord Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  apply ContinuousAt.add <;>
    exact (H.clm_apply continuousAt_const).clm_apply continuousAt_const

private lemma mean_le {r c : ℝ} (hr : 0 ≤ r) {f : ℂ → ℝ}
    (hf : ∀ z ∈ closedBall 0 r, ContDiffAt ℝ 2 f z ∧ Δ f z ≤ -4 * c) :
    let g := fun ζ : Circle ↦ f (r • (ζ : ℂ))
    Integrable g circleMeasure ∧ (∫ ζ, g ζ ∂circleMeasure) ≤ f 0 - c * r ^ 2 := by
  intro g
  have cg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun ζ ↦ ?_
    exact (hf _ (by simp [abs_of_nonneg hr])).1.continuousAt.comp
      (f := fun a : Circle ↦ r • (a : ℂ)) (by fun_prop)
  have ig : Integrable g circleMeasure :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨ig, ?_⟩
  let q := fun z : ℂ ↦ ‖z‖ ^ 2
  let a := -(f + c • q)
  have good : ∀ z ∈ closedBall 0 r, Lap.Good a z := by
    intro z hz
    obtain ⟨s, l⟩ := hf z hz
    have cq : ContDiffAt ℝ 2 q z := (contDiff_norm_sq ℝ).contDiffAt
    have h : ContDiffAt ℝ 2 (c • q) z := contDiffAt_const.smul cq
    refine ⟨(s.add h).neg, ?_⟩
    rw [laplacian_neg, Pi.neg_apply, s.laplacian_add h,
      laplacian_smul _ cq, Lap.norm_sq, Complex.finrank_real_complex, smul_eq_mul]
    push_cast
    linarith
  have l := Lap.submean hr
    (fun z hz ↦ (good z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ good z (ball_subset_closedBall hz))
  have e (ζ : Circle) : a (0 + ↑r * (ζ : ℂ)) = -(g ζ + c * r ^ 2) := by
    simp [a, q, g, Complex.real_smul, abs_of_nonneg hr]
  rw [avg_eq_integral] at l
  simp_rw [e] at l
  rw [integral_neg, integral_add ig (integrable_const _), integral_const,
    probReal_univ, one_smul, show a 0 = -f 0 by simp [a, q]] at l
  linarith

private lemma local_drift {f : E → ℂ → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 (uncurry f) (x, 0)) {c : ℝ}
    (hl : Δ (f x) 0 < -4 * c) :
    ∃ r > 0, ∀ᶠ y in 𝓝 x, ∀ d ∈ Icc 0 r,
      let g := fun ζ : Circle ↦ f y (d • (ζ : ℂ))
      Integrable g circleMeasure ∧ (∫ ζ, g ζ ∂circleMeasure) ≤ f y 0 - c * d ^ 2 := by
  have e : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ 2 (f q.1) q.2 ∧ Δ (f q.1) q.2 ≤ -4 * c := by
    filter_upwards [hf.eventually (by simp),
      (continuousAt_partial_laplacian hf).eventually (ge_mem_nhds hl)] with q h k
    exact ⟨h.comp q.2 (f := fun z ↦ (q.1, z)) (by fun_prop), k⟩
  rw [nhds_prod_eq, eventually_prod_iff] at e
  obtain ⟨P, eP, Q, eQ, h⟩ := e
  obtain ⟨r, pr, hr⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp eQ
  exact ⟨r, pr, eP.mono fun y hy d hd ↦ mean_le hd.1
    fun _ hz ↦ h hy (hr (closedBall_subset_closedBall hd.2 hz))⟩

end smooth

variable {S : Set E} {x : E} {p : E → ℂ → E} {F : E → ℝ} {c : ℝ}

/- First a strictly touching test. Reduce the domain to B near x; in a still
smaller inner region, steps stay in B, so pass the test estimate by induction;
outside, the estimate is automatic. -/
private lemma strict {V : E → ℝ}
    (H : HasSubmeanProbes S x p F c) (hx : x ∈ S)
    (hp : ContDiffAt ℝ 2 (Function.uncurry p) (x, 0))
    (hz : ∀ y, p y 0 = y)
    (hs : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), q.1 ∈ S → p q.1 q.2 ∈ S)
    (hv : ContDiffAt ℝ 2 V x) (he : F x = V x)
    {B : Set E} (hb : B ∈ 𝓝 x)
    (ht : ∀ y ∈ S ∩ B, F y ≤ V y)
    (gap : ∀ A ∈ 𝓝 x, ∃ a > 0, ∀ y ∈ S ∩ B, y ∉ A → F y + a ≤ V y) :
    -4 * c ≤ Δ (fun z ↦ V (p x z)) 0 := by
  by_contra! hn
  obtain ⟨k, ck, hk⟩ := exists_between
    (show c < -(Δ (fun z ↦ V (p x z)) 0) / 4 by linarith)
  have sf : ContDiffAt ℝ 2 (Function.uncurry (fun y z ↦ V (p y z))) (x, 0) := by
    apply ContDiffAt.comp _ _ hp
    simpa [Function.uncurry, hz]
  obtain ⟨r, pr, hdr⟩ := local_drift sf (c := k) (by linarith)
  have step : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), q.1 ∈ S → p q.1 q.2 ∈ S ∩ B := by
    have tend : Tendsto (Function.uncurry p) (𝓝 (x, 0)) (𝓝 x) := by
      simpa [ContinuousAt, Function.uncurry, hz] using hp.continuousAt
    filter_upwards [hs, tend.eventually (eventually_mem_set.mpr hb)] with q h l hy
    exact ⟨h hy, l⟩
  rw [nhds_prod_eq, eventually_prod_iff] at step
  obtain ⟨P, eP, Q, eQ, hstep⟩ := step
  obtain ⟨s, ps, hsQ⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp eQ
  obtain ⟨A, hA, hAA⟩ := eventually_iff_exists_mem.mp (eP.and hdr)
  obtain ⟨a, pa, ha⟩ := gap A hA
  let η := min (min r s) (a / (1 + |k|))
  obtain ⟨d, n, Y, hY, hd, htime⟩ := H η (by unfold η; positivity)
  have dsmall := le_min_iff.mp (hd.trans (min_le_left _ _))
  have est (j : ℕ) (hj : j ≤ n) : ∀ y ∈ S ∩ B,
      Y j y + k * (j * d ^ 2) ≤ V y := by
    induction j with
    | zero => intro y hy; simpa using (hY.start y hy.1).trans (ht y hy)
    | succ j ih =>
      intro y hy
      by_cases hnear : y ∈ A
      · obtain ⟨hP, hr⟩ := hAA y hnear
        obtain ⟨iV, dV⟩ := hr d ⟨hY.pos.le, dsmall.1⟩
        obtain ⟨iY, dY⟩ := hY.submean j hj y hy.1
        let l := k * (j * d ^ 2)
        have bound := integral_mono (iY.add (integrable_const l)) iV (fun ζ ↦
          ih (Nat.le_of_succ_le hj) _
            (hstep hP (hsQ (by simpa [norm_smul, abs_of_pos hY.pos] using dsmall.2)) hy.1))
        rw [integral_add' iY (integrable_const l), integral_const, probReal_univ, one_smul] at bound
        rw [hz] at dV
        rw [Nat.cast_succ]
        exact (show Y (j + 1) y + k * (((j : ℝ) + 1) * d ^ 2) =
            Y (j + 1) y + l + k * d ^ 2 by unfold l; ring).le.trans
          (le_sub_iff_add_le.mp (((add_le_add_left dY l).trans bound).trans dV))
      · have stop : (j.succ : ℝ) * d ^ 2 ≤ η := le_trans (by gcongr) htime
        have size : η * (1 + |k|) ≤ a :=
          (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
        calc
          _ ≤ (F y + η) + |k| * η := add_le_add (hY.rough _ hj y hy.1)
            (mul_le_mul (le_abs_self k) stop (by positivity) (abs_nonneg k))
          _ ≤ F y + a := by linarith only [size]
          _ ≤ V y := ha y hy hnear
  have hp := hY.pos
  have hn := hY.nz
  have l := est n le_rfl x ⟨hx, mem_of_mem_nhds hb⟩
  linarith only [l, hY.last, he, mul_lt_mul_of_pos_right ck
    (show 0 < (n : ℝ) * d ^ 2 by positivity)]

/-- A smooth upper test at the initial state satisfies the Laplacian lower bound. -/
public theorem HasSubmeanProbes.laplacian_test [FiniteDimensional ℝ E] {V : E → ℝ}
    (H : HasSubmeanProbes S x p F c) (hx : x ∈ S)
    (hp : ContDiffAt ℝ 2 (Function.uncurry p) (x, 0))
    (hz : ∀ y, p y 0 = y)
    (hs : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), q.1 ∈ S → p q.1 q.2 ∈ S)
    (hv : ContDiffAt ℝ 2 V x) (he : F x = V x)
    (ht : ∀ᶠ y in 𝓝 x, y ∈ S → F y ≤ V y) :
    -4 * c ≤ Δ (fun z ↦ V (p x z)) 0 := by
  let q (y : E) := (Euclidean.dist y x) ^ 2
  have cq : ContDiffAt ℝ 2 q x := by
    simp only [q, Euclidean.dist, dist_eq_norm]
    exact ContDiffAt.norm_sq ℝ (toEuclidean.contDiff.contDiffAt.sub contDiffAt_const)
  have cp : ContDiffAt ℝ 2 (p x) 0 :=
    hp.comp (f := fun z ↦ (x, z)) _ (by fun_prop)
  have cv : ContDiffAt ℝ 2 (V ∘ p x) 0 :=
    .comp _ (by simpa [hz]) cp
  have cqp : ContDiffAt ℝ 2 (q ∘ p x) 0 :=
    .comp _ (by simpa [hz]) cp
  have lim : Tendsto (fun ε : ℝ ↦ Δ (V ∘ p x) 0 + ε • Δ (q ∘ p x) 0) (𝓝[>] 0)
      (𝓝 (Δ (V ∘ p x) 0)) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds (x := Δ (V ∘ p x) 0) |>.add
      ((show Tendsto (fun z : ℝ ↦ z) (𝓝[>] 0) (𝓝 0) from
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) |>.smul
        (tendsto_const_nhds (x := Δ (q ∘ p x) 0)))
  apply ge_of_tendsto lim
  obtain ⟨B, hB, b⟩ := eventually_iff_exists_mem.mp ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have m : ContDiffAt ℝ 2 (ε • (q ∘ p x)) 0 := contDiffAt_const.smul cqp
  rw [← laplacian_smul ε cqp, ← cv.laplacian_add m]
  apply strict (V := V + ε • q) H hx hp hz hs
    (hv.add (contDiffAt_const.smul cq)) (by simp [he, q, Euclidean.dist]) hB
  · exact fun y hy ↦ (b y hy.2 hy.1).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (sq_nonneg _)))
  intro A hA
  obtain ⟨r, pr, hr⟩ := Euclidean.nhds_basis_ball.mem_iff.mp hA
  refine ⟨ε * r ^ 2, by positivity, fun y hy hn ↦ ?_⟩
  exact add_le_add (b y hy.2 hy.1) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ pr.le (le_of_not_gt fun h ↦ hn (hr h)) _) hε.le)

end OAI.Analysis
