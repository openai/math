module

public import OAI.Analysis.Calculus.JointSpatial.Calculus
public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.VectorCalculus.Matrix
import OAI.Analysis.MaximumPrinciple.Scalar
import OAI.Analysis.VectorCalculus.Identities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Maximum principle in a moving frame

In lieu of a Brownian representation plus stopping estimates (Paper I,
section "Transport estimates in physical space"), we can also use
pointwise barriers. Here we give the basic comparison for systems transported
by an advection-diffusion, after applying a matrix-valued multiplier. This
will detect the same one-form and two-form growth rates from the derivative
of the motion. Scalar multipliers detect exponential decay after crossing
a buffer.

The multiplier need not be everywhere invertible, and we need its good
properties (a damping inequality and smallness of a diffusion commutator)
only where the field is significant, so it may use an interior chart.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.MaximumPrinciple
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
open Set
open scoped RealInnerProductSpace ContDiff FastVector

namespace VorticityPreparation.Parabolic

local notation "D " => fderiv ℝ
variable {a b A K M Bν : ℝ} {ν : ℝ → ℝ}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Value of the transport-diffusion operator at a point (right time
derivative). `v` is the actual velocity there. -/
@[expose] public def TransportAt (ν : ℝ) (v : R3) (t : ℝ) (x : R3)
    (u : ℝ → R3 → E) (q : E) : Prop :=
  HasDerivWithinAt (u · x) (ν • coordLaplacian (u t) x - D (u t) x v + q) (Ici t) t

/-- Whole-space maximum principle with a pointwise test at large field values. -/
public theorem transport_max {f : ℝ → R3 → F}
    (hν : ∀ t ∈ Ico a b, ν t ∈ Icc 0 Bν)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hf : SpatialContDiffOn 2 f (Icc a b ×ˢ univ))
    (hb : ∃ L, ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ L)
    (h0 : ∀ x, ‖f a x‖ ≤ M)
    (hp : ∀ t ∈ Ico a b, ∀ x, M < ‖f t x‖ →
      ∃ v g, ‖v‖ ≤ K ∧ TransportAt (ν t) v t x f g ∧
        ⟪f t x, g⟫ ≤
          (∑ i, ‖D (f t) x (Real.sqrt (ν t) • unitVec i)‖ ^ 2) + A * ‖f t x‖ ^ 2) :
    ∀ t ∈ Icc a b, ∀ x, ‖f t x‖ ≤ Real.exp ((A + 1) * (t - a)) * M := by
  refine Parabolic.whole (B := max K (Real.sqrt Bν)) (by positivity) hf hb h0 ?_
  intro t ht x h d e
  obtain ⟨v, g, hv, hg, hg'⟩ := hp t ht x h
  refine ⟨_, hg, ?_⟩
  have dd := d (-v) (by rw [norm_neg]; exact hv.trans (le_max_left ..))
  have ee := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    e (Real.sqrt (ν t) • unitVec i) (by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_unitVec, mul_one]
      exact (Real.sqrt_le_sqrt (hν t ht).2).trans (le_max_right ..))
  have hx := hf.smooth (t := t) (x := x) ⟨Ico_subset_Icc_self ht, trivial⟩
  have hl : ν t • coordLaplacian (f t) x =
      ∑ i, D (D (f t)) x (Real.sqrt (ν t) • unitVec i) (Real.sqrt (ν t) • unitVec i) := by
    rw [coordLaplacian, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialDeriv_partialDeriv_eq_fderiv i i hx, map_smul, map_smul, smul_apply,
      smul_smul, Real.mul_self_sqrt (hν t ht).1]
  rw [hl, inner_add_right, inner_sub_right, inner_sum]
  rw [Parabolic.driftTest, map_neg, inner_neg_right] at dd
  simp only [Parabolic.heatTest, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at ee
  linarith only [dd, ee, hg', pow_pos (hM.trans_lt h) 2]

end

/-! ## A moving frame -/

private theorem lap_apply {B : R3 → Mat 3 3} {u : R3 → R3}
    (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u) (x : R3) :
    coordLaplacian (fun y => B y (u y)) x =
      coordLaplacian B x (u x) + B x (coordLaplacian u x) +
        (2 : ℝ) • ∑ i, partialDeriv i B x (partialDeriv i u x) := by
  rw [coordLaplacian, coordLaplacian, coordLaplacian, sum_apply, map_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have b := hB.differentiable (by decide)
  have e := hu.differentiable (by decide)
  have bi := (contDiff_partialDeriv hB (m := 1) i (by decide)).differentiable (by decide) x
  have ei := (contDiff_partialDeriv hu (m := 1) i (by decide)).differentiable (by decide) x
  rw [show partialDeriv i (fun y => B y (u y)) =
    _ from funext fun y => partialDeriv_clm_eval i (b y) (e y),
    partialDeriv_add _ (bi.clm_apply (e x)) ((b x).clm_apply ei), partialDeriv_clm_eval _ bi (e x),
    partialDeriv_clm_eval _ (b x) ei, two_smul ℝ]
  abel

private theorem cross_term {B : R3 → Mat 3 3} {u : R3 → R3} {x : R3} {d : ℝ}
    (hB : DifferentiableAt ℝ B x) (hu : DifferentiableAt ℝ u x)
    (hrel : ∀ i z, ‖d • partialDeriv i B x z‖ ≤ ‖B x z‖) (i : Fin 3) :
    let f y := B y (u y)
    ⟪f x, -(d ^ 2) • (2 : ℝ) • partialDeriv i B x (partialDeriv i u x)⟫ ≤
      ‖D f x (d • unitVec i)‖ ^ 2 + 3 * ‖f x‖ ^ 2 := by
  intro f
  let z := D f x (d • unitVec i)
  refine (real_inner_le_norm _ _).trans ?_
  rw [show -(d ^ 2) • (2 : ℝ) • partialDeriv i B x (partialDeriv i u x) =
      - (2 : ℝ) • d • partialDeriv i B x (d • partialDeriv i u x) by
    rw [map_smul]
    simp only [smul_smul]
    congr 1
    ring,
    norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have he : B x (d • partialDeriv i u x) = z - d • partialDeriv i B x (u x) := by
    rw [map_smul, eq_sub_iff_add_eq, ← smul_add, add_comm, ← partialDeriv_clm_eval i hB hu]
    exact (map_smul (D f x) d _).symm
  have hn := (norm_sub_le z (d • partialDeriv i B x (u x))).trans (add_le_add le_rfl (hrel i _))
  rw [← he] at hn
  set a := ‖f x‖
  set b := ‖D f x (d • unitVec i)‖
  refine le_trans (b := a * (2 * (b + a))) ?_ ?_
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hrel i _).trans hn)
      (by norm_num)) (norm_nonneg _)
  · linarith only [sq_nonneg (a - b)]

private theorem transport_mul {B : ℝ → R3 → Mat 3 3} {u : ℝ → R3 → R3}
    {t : ℝ} {ν : ℝ} {x v : R3} {Q : Mat 3 3} {q : R3}
    (hB : ContDiff ℝ 2 (B t)) (hu : ContDiff ℝ 2 (u t))
    (hB' : TransportAt ν v t x B Q) (hu' : TransportAt ν v t x u q) :
    TransportAt ν v t x (fun s y => B s y (u s y))
      (Q (u t x) + B t x q + ∑ i, -ν • (2 : ℝ) • partialDeriv i
        (B t) x (partialDeriv i (u t) x)) := by
  unfold TransportAt at *
  convert hB'.clm_apply hu' using 1
  rw [lap_apply hB hu, fderiv_clm_apply (hB.differentiable (by decide) x)
    (hu.differentiable (by decide) x), ← Finset.smul_sum, ← Finset.smul_sum]
  simp only [smul_add, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    neg_smul, sub_apply, smul_apply, map_add, map_sub, map_smul]
  abel

/-- If `‖B u‖ > M`, suppose the frame matrix varies slowly on
the diffusion scale and the pointwise damping/growth test holds.
Then initial bounds by `M` propagate with a cost depending just
on the growth rate `A`. The common drift may be large. -/
public theorem frame_max
    {B : ℝ → R3 → Mat 3 3} {u : ℝ → R3 → R3}
    (hν : ∀ t ∈ Ico a b, ν t ∈ Icc 0 Bν)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hB : SpatialContDiffOn 2 B (Icc a b ×ˢ univ))
    (hu : SpatialContDiffOn 2 u (Icc a b ×ˢ univ))
    (hb : ∃ L, ∀ t ∈ Icc a b, ∀ x, ‖B t x (u t x)‖ ≤ L)
    (h0 : ∀ x, ‖B a x (u a x)‖ ≤ M)
    (hp : ∀ t ∈ Ico a b, ∀ x, M < ‖B t x (u t x)‖ →
      (∀ i z, ‖Real.sqrt (ν t) • partialDeriv i (B t) x z‖ ≤ ‖B t x z‖) ∧
      ∃ v Q q, ‖v‖ ≤ K ∧
        TransportAt (ν t) v t x B Q ∧ TransportAt (ν t) v t x u q ∧
        ⟪B t x (u t x), Q (u t x) + B t x q⟫ ≤ A * ‖B t x (u t x)‖ ^ 2) :
    ∀ t ∈ Icc a b, ∀ x, ‖B t x (u t x)‖ ≤ Real.exp ((A + 10) * (t - a)) * M := by
  rw [show A + 10 = A + 9 + 1 by ring]
  refine transport_max (K := K) hν (by positivity) hM (hB.clm_apply hu) hb h0 ?_
  intro t ht x h
  obtain ⟨hrel, v, Q, q, hv, hQ, hq, hr⟩ := hp t ht x h
  have bt := hB.contDiff (Ico_subset_Icc_self ht)
  have ut := hu.contDiff (Ico_subset_Icc_self ht)
  refine ⟨v, _, hv, transport_mul bt ut hQ hq, ?_⟩
  rw [inner_add_right, inner_sum]
  have hc := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    cross_term (bt.differentiable (by decide) x) (ut.differentiable (by decide) x) hrel i
  simp only [Real.sq_sqrt (hν t ht).1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hc
  refine (add_le_add hr hc).trans (le_of_eq ?_)
  ring

/-! ## Exponential weights (scalar matrices) -/

private theorem transport_clm {u : ℝ → R3 → ℝ}
    {ν t : ℝ} {v x : R3} {q : ℝ} (h : TransportAt ν v t x u q)
    (hu : ContDiff ℝ 2 (u t)) (L : ℝ →L[ℝ] Mat 3 3) :
    TransportAt ν v t x (fun s y => L (u s y)) (L q) := by
  unfold TransportAt at *
  convert L.hasFDerivAt.comp_hasDerivWithinAt t h using 1
  · rfl
  have hd := hu.differentiable (by decide)
  have hf : D (fun y => L (u t y)) x = L.comp (D (u t) x) :=
    (L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  rw [coordLaplacian_clm L hu.contDiffAt, hf, map_add, map_sub, map_smul]
  rfl

private theorem pd_exp {φ : R3 → ℝ} {x : R3} (h : DifferentiableAt ℝ φ x)
    (i : Fin 3) :
    partialDeriv i (fun y => Real.exp (φ y)) x = Real.exp (φ x) * partialDeriv i φ x :=
  partialDeriv_eq_of_hasFDerivAt (h.hasFDerivAt.exp) i

variable {φ : ℝ → R3 → ℝ}

private theorem transport_exp {ν t p : ℝ} {v x : R3}
    (h : TransportAt ν v t x φ p) (hf : ContDiff ℝ 2 (φ t)) :
    TransportAt ν v t x (fun s y => Real.exp (φ s y))
      ((p - ν * ∑ i, partialDeriv i (φ t) x ^ 2) * Real.exp (φ t x)) := by
  unfold TransportAt at *
  convert h.exp using 1; try rfl
  have hd := hf.differentiable (by decide)
  have hl : coordLaplacian (fun y => Real.exp (φ t y)) x =
      Real.exp (φ t x) * ((∑ i, partialDeriv i (φ t) x ^ 2) + coordLaplacian (φ t) x) := by
    rw [coordLaplacian, coordLaplacian, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := (contDiff_partialDeriv hf (m := 1) i (by decide)).differentiable (by decide)
    rw [funext fun y => pd_exp (hd y) i, partialDeriv_mul _ (hd x).exp (hi x),
      pd_exp (hd x)]
    ring
  rw [hl, (hd x).hasFDerivAt.exp.fderiv]
  simp only [smul_apply, smul_eq_mul]
  ring

local notation "scale" => ContinuousLinearMap.lsmul ℝ (E := R3) ℝ

private theorem scale_energy {u q : R3} {p E : ℝ} (hp : p ≤ A)
    (hq : ‖q‖ ≤ A * ‖u‖) :
    ⟪E • u, (p * E) • u + E • q⟫ ≤ (2 * A) * ‖E • u‖ ^ 2 := by
  have hEq : ‖E • q‖ ≤ A * ‖E • u‖ := by
    simp only [norm_smul, mul_left_comm A]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  rw [inner_add_right, ← smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 := mul_le_mul_of_nonneg_right hp (sq_nonneg ‖E • u‖)
  have h2 := (real_inner_le_norm (E • u) _).trans
    (mul_le_mul_of_nonneg_left hEq (norm_nonneg _))
  exact (add_le_add h1 h2).trans (by apply le_of_eq; ring)

/-- Scalar exponential barrier for crossing a buffer.
`φ` should have small spatial variation on the diffusion scale;
`A` bounds the growth rate from the transported field's source and
from the motion and diffusion of the buffer. -/
public theorem exp_max {f : ℝ → R3 → R3}
    (hν : ∀ t ∈ Ico a b, ν t ∈ Icc 0 Bν) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hφ : SpatialContDiffOn 2 φ (Icc a b ×ˢ univ))
    (hf : SpatialContDiffOn 2 f (Icc a b ×ˢ univ))
    (hb : ∃ L, ∀ t ∈ Icc a b, ∀ x, Real.exp (φ t x) * ‖f t x‖ ≤ L)
    (h0 : ∀ x, Real.exp (φ a x) * ‖f a x‖ ≤ M)
    (hp : ∀ t ∈ Ico a b, ∀ x, M < Real.exp (φ t x) * ‖f t x‖ →
      (∀ i, ‖Real.sqrt (ν t) * partialDeriv i (φ t) x‖ ≤ 1) ∧
      ∃ v p q, ‖v‖ ≤ K ∧
        TransportAt (ν t) v t x φ p ∧ TransportAt (ν t) v t x f q ∧
        p ≤ A ∧ ‖q‖ ≤ A * ‖f t x‖) :
    ∀ t ∈ Icc a b, ∀ x,
      Real.exp (φ t x) * ‖f t x‖ ≤ Real.exp ((2 * A + 10) * (t - a)) * M := by
  let B t x : Mat 3 3 := scale (Real.exp (φ t x))
  have hB := (hφ.postcomp Real.exp contDiff_id.exp).postcomp
    scale (scale).contDiff
  have he t x : Real.exp (φ t x) * ‖f t x‖ = ‖B t x (f t x)‖ := by
    simp [B, ContinuousLinearMap.lsmul_apply, norm_smul]
  simp only [he] at hb h0 hp ⊢
  refine frame_max (K := K) hν (by positivity) hM hB hf hb h0 ?_
  intro t ht x hm
  obtain ⟨hi, v, p, q, hv, hφ', hf', hpa, hqa⟩ := hp t ht x hm
  have hφt := hφ.contDiff (Ico_subset_Icc_self ht)
  constructor
  · intro i z
    have hd := hφt.differentiable (by decide) x
    unfold B
    rw [partialDeriv_clm i scale hd.exp, pd_exp hd, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.lsmul_apply, smul_smul,
      mul_comm (Real.exp (φ t x)), ← mul_assoc]
    simp only [norm_smul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hi i)
  · refine ⟨v, _, q, hv, transport_clm (transport_exp hφ' hφt) hφt.exp scale,
      hf', scale_energy ?_ hqa⟩
    have := (hν t ht).1
    exact (sub_le_self _ (by positivity)).trans hpa

end VorticityPreparation.Parabolic

end

end OAI.MathematicalPhysics.NavierStokes
