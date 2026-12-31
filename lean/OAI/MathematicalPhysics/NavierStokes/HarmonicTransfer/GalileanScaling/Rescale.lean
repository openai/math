module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Statement
import OAI.Analysis.ODE.CompleteFlow.Basic
import OAI.Analysis.VectorCalculus.Identities

/-!
# Galilean transformation together with scaling of time

Take a solution on [0,T] whose velocity has constant part `U` and
remainder decaying quadratically. Travel at that velocity and change units to
obtain a classical solution of finite energy on [0,1].
We also track the material layer, the flow maps, and derivative bounds.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.GalileanScaling.Rescale

open Set Function
open scoped ContDiff FastVector FastNormed

variable (T : ℝ) (U : R3)

@[expose] public section

def back (t : ℝ) (x : R3) := x + t • T • U

def vel (b : ℝ → R3 → R3) (t : ℝ) (x : R3) :=
  T • (b (T * t) (back T U t x) - U)

def rhs {E : Type*} [SMul ℝ E] (f : ℝ → R3 → E) (t : ℝ) (x : R3) :=
  T ^ 2 • f (T * t) (back T U t x)

def region (S : ℝ → Set R3) (t : ℝ) := back T U t ⁻¹' S (T * t)

end

/-! Auxiliary derivative bounds -/

private def transform : (ℝ × R3) →L[ℝ] (ℝ × R3) :=
  let t := ContinuousLinearMap.fst ℝ ℝ R3
  (T • t).prod (ContinuousLinearMap.snd ℝ ℝ R3 + t.smulRight (T • U))

private theorem transform_apply (z) :
    transform T U z = (T * z.1, back T U z.1 z.2) := rfl

/-- A convenient bound on the change of coordinates. -/
@[expose] public def stretch := ‖T‖ + (1 + ‖T • U‖)

public theorem stretch_nonneg : 0 ≤ stretch T U := by unfold stretch; positivity

private theorem norm_transform : ‖transform T U‖ ≤ stretch T U := by
  apply ContinuousLinearMap.opNorm_le_bound _ (stretch_nonneg ..)
  intro z
  rw [transform_apply, Prod.norm_mk, norm_mul, stretch]
  apply max_le
  · gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact norm_fst_le _
  · calc
      _ ≤ ‖z.2‖ + _ := norm_add_le _ _
      _ ≤ ‖z‖ + ‖T • U‖ * ‖z‖ := by
        rw [norm_smul, mul_comm]
        exact add_le_add (norm_snd_le _) (by gcongr; exact norm_fst_le _)
      _ ≤ _ := by rw [add_mul, add_mul, one_mul]; exact le_add_of_nonneg_left (by positivity)

private theorem norm_iter (k : ℕ) (z : ℝ × R3) (a : ℝ) {g : ℝ × R3 → R3}
    (h : ContDiffAt ℝ ∞ g (T * z.1, back T U z.1 z.2)) :
    ‖iteratedFDeriv ℝ k (fun y => a • g (T * y.1, back T U y.1 y.2)) z‖ ≤
      ‖a‖ * stretch T U ^ k * ‖iteratedFDeriv ℝ k g (T * z.1, back T U z.1 z.2)‖ := by
  simp only [← transform_apply] at h ⊢
  have hk := h.of_le (nat_le_infty k)
  have cd : ContDiffAt ℝ k (fun y => g (transform T U y)) z :=
    hk.comp z (transform T U).contDiff.contDiffAt
  rw [iteratedFDeriv_const_smul_apply' cd, norm_smul, iter_precomp _ hk, mul_assoc,
    mul_comm (stretch T U ^ k)]
  gcongr
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  exact norm_transform ..

public theorem norm_rhs (k : ℕ) (t x) {f : ℝ → R3 → R3}
    (h : ContDiffAt ℝ ∞ (uncurry f) (T * t, back T U t x)) :
    ‖iteratedFDeriv ℝ k (uncurry (rhs T U f)) (t, x)‖ ≤
      ‖T‖ ^ 2 * stretch T U ^ k *
        ‖iteratedFDeriv ℝ k (uncurry f) (T * t, back T U t x)‖ := by
  rw [← norm_pow]
  exact norm_iter T U k (t, x) (T ^ 2) (g := uncurry f) h

private theorem norm_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → R3} {x} (c : R3) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun x => g x - c) x‖ ≤ ‖iteratedFDeriv ℝ k g x‖ + ‖c‖ := by
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using norm_sub_le (g x) c
  | succ k =>
    simp only [iteratedFDeriv_succ_eq_comp_right, fderiv_sub_const]
    exact le_add_of_nonneg_right (norm_nonneg _)

public theorem norm_vel (k : ℕ) (t x) {b : ℝ → R3 → R3}
    (h : ContDiffAt ℝ ∞ (uncurry b) (T * t, back T U t x)) :
    ‖iteratedFDeriv ℝ k (uncurry (vel T U b)) (t, x)‖ ≤
      ‖T‖ * stretch T U ^ k *
        (‖iteratedFDeriv ℝ k (uncurry b) (T * t, back T U t x)‖ + ‖U‖) := by
  refine (norm_iter T U k (t, x) T
    (g := fun z => uncurry b z - U) (h.sub contDiffAt_const)).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_shift (g := uncurry b) U k)
    (mul_nonneg (norm_nonneg _) (pow_nonneg (stretch_nonneg ..) _))

/-! Smooth Euler equations -/

variable {T}

local notation "𝕀" => Icc (0 : ℝ) 1

private theorem scale (hT : 0 ≤ T) {t} (ht : t ∈ 𝕀) :
    T * t ∈ Icc 0 T :=
  ⟨mul_nonneg hT ht.1, mul_le_of_le_one_right hT ht.2⟩

private theorem smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → R3 → E} {t x} (h : ContDiffAt ℝ ∞ (uncurry g) (T * t, back T U t x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × R3 => g (T * z.1) (back T U z.1 z.2)) (t, x) := by
  refine h.comp (t, x) (f := fun z => (T * z.1, back T U z.1 z.2)) ?_
  simp only [← transform_apply]
  exact (transform T U).contDiff.contDiffAt

variable {b f : ℝ → R3 → R3} {p : ℝ → R3 → ℝ}

private theorem vel_smooth {t x}
    (h : ContDiffAt ℝ ∞ (uncurry b) (T * t, back T U t x)) :
    ContDiffAt ℝ ∞ (uncurry (vel T U b)) (t, x) :=
  ((smooth U h).sub (g := fun _ => U) contDiffAt_const).const_smul T

private theorem vel_space {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : (R3 → R3) → R3 → E} {A : Fin 3 → R3 →L[ℝ] E}
    (h : IsDiffOp D A) (t x) :
    D (vel T U b t) x = T • D (b (T * t)) (back T U t x) := by
  unfold vel back
  rw [h.const_smul, ← h.comp_add_right]
  simp only [h.apply, partialDeriv, fderiv_sub_const]

private theorem rhs_grad (t x) :
    grad (rhs T U p t) x = T ^ 2 • grad (p (T * t)) (back T U t x) := by
  unfold rhs back
  rw [grad_op.const_smul, grad_op.comp_add_right]

private theorem material {t x} (h : ContDiffAt ℝ ∞ (uncurry b) (t, x)) :
    deriv (b · x) t + advect (b t) (b t) x = fderiv ℝ (uncurry b) (t, x) (1, b t x) := by
  rw [advect_eq_fderiv, deriv, fderiv_uncurry_add (h.differentiableAt (by simp))]

private theorem material_vel {t x} (h : ContDiffAt ℝ ∞ (uncurry b) (T * t, back T U t x)) :
    deriv (vel T U b · x) t + advect (vel T U b t) (vel T U b t) x =
      T ^ 2 • (deriv (b · (back T U t x)) (T * t) +
        advect (b (T * t)) (b (T * t)) (back T U t x)) := by
  rw [material (vel_smooth U h), material h]
  have eq : uncurry (vel T U b) =
      T • (fun z => (uncurry b ∘ transform T U) z - U) := by
    funext z
    rw [Pi.smul_apply, comp_apply, transform_apply]
    rfl
  have tangent : transform T U (1, vel T U b t x) =
      T • ((1 : ℝ), b (T * t) (back T U t x)) := by
    simp [transform_apply, back, vel, smul_sub]
  have d : DifferentiableAt ℝ (uncurry b) (transform T U (t, x)) := by
    rw [transform_apply]
    exact h.differentiableAt (by simp)
  rw [eq, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    fderiv_sub_const, fderiv_comp _ d (transform T U).differentiableAt,
    (transform T U).fderiv, ContinuousLinearMap.comp_apply, tangent, map_smul, smul_smul,
    transform_apply, sq]

public theorem solution (hT : 0 ≤ T) (h : SmoothFlow b p f (Icc 0 T)) :
    SmoothFlow (vel T U b) (rhs T U p) (rhs T U f) 𝕀 where
  u_smooth t ht x := vel_smooth U (h.u_smooth _ (scale hT ht) _)
  p_smooth t ht x :=
    (smooth U (h.p_smooth _ (scale hT ht) (back T U t x))).const_smul (T ^ 2)
  f_smooth t ht x :=
    (smooth U (h.f_smooth _ (scale hT ht) (back T U t x))).const_smul (T ^ 2)
  div t ht x := by rw [vel_space U coordDivergence_op, h.div _ (scale hT ht), smul_zero]
  momentum t ht x := by
    rw [material_vel U (h.u_smooth _ (scale hT ht) _), rhs_grad, ← smul_add,
      h.momentum _ (scale hT ht)]
    rfl

/-! Decay -/

public theorem norm_drift {t} (ht : t ∈ 𝕀) : ‖t • T • U‖ ≤ ‖T • U‖ := by
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

public theorem norm_recover {t} (ht : t ∈ 𝕀) (x) :
    ‖x‖ ≤ ‖back T U t x‖ + ‖T • U‖ := by
  have h := norm_sub_le (back T U t x) (t • T • U)
  rw [back, add_sub_cancel_right] at h
  exact h.trans (add_le_add le_rfl (norm_drift U ht))

public theorem decay (hT : 0 ≤ T) (h : SmoothFlow b p f (Icc 0 T))
    (hd : Decays (fun t x => b t x - U) (Icc 0 T)) :
    Decays (vel T U b) 𝕀 := by
  intro k
  obtain ⟨C, hC⟩ := hd k
  let M := ‖T‖ * stretch T U ^ k
  let R := 1 + ‖T • U‖
  have hm : 0 ≤ M := mul_nonneg (norm_nonneg _) (pow_nonneg (stretch_nonneg ..) _)
  refine ⟨M * C * R ^ 2, fun t ht x => ?_⟩
  have hx : 1 + ‖x‖ ≤ (1 + ‖back T U t x‖) * R := by
    unfold R
    rw [mul_add, mul_one, add_mul, one_mul, ← add_assoc]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [add_assoc]
    exact add_le_add le_rfl (norm_recover U ht _)
  let d := iteratedFDeriv ℝ k (uncurry (fun t x => b t x - U)) (T * t, back T U t x)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (M * ‖d‖) * ((1 + ‖back T U t x‖) * R) ^ 2 := by
      gcongr
      exact norm_iter T U k (t, x) T
        (g := fun z => uncurry b z - U)
        ((h.u_smooth _ (scale hT ht) (back T U t x)).sub contDiffAt_const)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc, mul_assoc M]
      gcongr
      exact (le_div_iff₀ (by positivity)).mp (hC _ (scale hT ht) _)

public theorem energy {I : Set ℝ} (hd : Decays b I) : FiniteEnergy b I := by
  obtain ⟨C, hC⟩ := hd 0
  refine FiniteEnergy.of_decay (s := 2) (C := C) (by norm_num) (fun t ht x => ?_)
  simpa only [norm_iteratedFDeriv_zero, uncurry_apply_pair, Real.rpow_two] using hC t ht x

/-! Particle maps -/

public theorem complete (h : SmoothFlow b p f (Icc 0 T))
    (hd : Decays (fun t x => b t x - U) (Icc 0 T)) : CompleteVelocity ∞ b (Icc 0 T) := by
  obtain ⟨C, hC⟩ := hd 0
  refine CompleteVelocity.of_bounded (by simp) le_rfl ordConnected_Icc
    (cxOn_of_contDiffAt (fun _ hz => h.u_smooth _ hz.1 _))
    (C := ‖U‖ + C) (fun t ht x => ?_)
  apply (norm_le_insert' _ U).trans
  gcongr
  calc
    _ ≤ ‖b t x - U‖ * (1 + ‖x‖) ^ 2 :=
      le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by simp))
    _ ≤ C := by
      have e := hC t ht x
      rw [norm_iteratedFDeriv_zero, le_div_iff₀ (by positivity)] at e
      exact e

public theorem complete_decay (h : SmoothFlow b p f (Icc 0 T)) (hd : Decays b (Icc 0 T)) :
    CompleteVelocity ∞ b (Icc 0 T) :=
  complete 0 h (by simpa)

private theorem back_sub (t x) : back T U t (x - t • T • U) = x := sub_add_cancel _ _

public theorem readout (t x) :
    vel T U b t (x - t • T • U) + T • U = T • b (T * t) x := by
  rw [vel, back_sub, smul_sub, sub_add_cancel]

public theorem flow_vel (hT : 0 ≤ T)
    (h : CompleteVelocity ∞ b (Icc 0 T)) (h' : CompleteVelocity ∞ (vel T U b) 𝕀)
    {s t} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀) :
    flow (vel T U b) s t =
      fun x => flow b (T * s) (T * t) (back T U s x) - t • T • U := by
  funext x
  let y r := flow b (T * s) (T * r) (back T U s x)
  refine h'.flow_eq' hs ht (γ := fun r => y r - r • T • U) ?_ (by simp [y, back])
  intro r hr
  have d : HasDerivWithinAt (fun r => r) 1 𝕀 r := (hasDerivAt_id' r).hasDerivWithinAt
  have m : HasDerivWithinAt (fun r => T * r) T 𝕀 r := by simpa using d.const_mul T
  have a : HasDerivWithinAt y (T • b (T * r) (y r)) 𝕀 r :=
    HasDerivWithinAt.scomp r (h.flow_deriv (scale hT hs) (scale hT hr) _) m
      (fun _ hx => scale hT hx)
  have c : HasDerivWithinAt (fun r => r • T • U) (T • U) 𝕀 r := by
    simpa using d.smul_const (T • U)
  rw [vel, back_sub, smul_sub]
  exact a.sub c

public theorem norm_flow_vel (hT : 0 ≤ T)
    (h : CompleteVelocity ∞ b (Icc 0 T)) (h' : CompleteVelocity ∞ (vel T U b) 𝕀)
    (k : ℕ) {s t} (hs : s ∈ 𝕀) (ht : t ∈ 𝕀) (x) :
    ‖iteratedFDeriv ℝ k (flow (vel T U b) s t) x‖ ≤
      ‖iteratedFDeriv ℝ k (flow b (T * s) (T * t)) (back T U s x)‖ + ‖T • U‖ := by
  rw [flow_vel U hT h h' hs ht]
  apply (norm_shift ..).trans
  unfold back
  rw [iteratedFDeriv_comp_add_right]
  exact add_le_add le_rfl (norm_drift U ht)

/-! Material layer and localization -/

variable {S : ℝ → Set R3}

private theorem region_eq (t) :
    region T U S t = (fun x => x - t • T • U) '' S (T * t) := by
  ext x
  exact ⟨fun h => ⟨_, h, add_sub_cancel_right ..⟩, by
    rintro ⟨y, hy, rfl⟩; simpa only [region, mem_preimage, back_sub]⟩

private theorem shifted {s : Set R3} (hs : IsToroidal s) (y : R3) :
    IsToroidal ((fun x => x - y) '' s) := by
  obtain ⟨Ω, F, o, sub, rfl, cd, inj, imm⟩ := hs
  rw [← image_comp]
  refine ⟨Ω, fun x => F x - y, o, sub, rfl, cd.sub contDiffOn_const,
    fun x hx z hz h => inj hx hz (sub_left_inj.mp h), fun x hx => ?_⟩
  rw [fderiv_sub_const]
  exact imm x hx

private theorem region_interior {t x} (h : back T U t x ∈ interior (S (T * t))) :
    x ∈ interior (region T U S t) := by
  have c : Continuous (back T U t) := continuous_id'.add continuous_const
  exact preimage_interior_subset_interior_preimage c h

public theorem layer (hT : 0 ≤ T)
    (h : CompleteVelocity ∞ b (Icc 0 T)) (h' : CompleteVelocity ∞ (vel T U b) 𝕀)
    (L : Layer (Icc 0 T) b f S) :
    Layer 𝕀 (vel T U b) (rhs T U f) (region T U S) where
  compact t ht := by
    rw [region_eq]
    exact (L.compact _ (scale hT ht)).image (by fun_prop)
  shape t ht := by
    rw [region_eq]
    exact shifted (L.shape _ (scale hT ht)) _
  motion s hs t ht := by
    rw [flow_vel U hT h h' hs ht, region_eq, region_eq,
      ← L.motion _ (scale hT hs) _ (scale hT ht), ← image_comp, ← image_comp]
    simp only [comp_def, back_sub]
  vort t ht x hx := by
    apply region_interior U
    refine L.vort _ (scale hT ht) (fun hz => hx ?_)
    rw [vel_space U curl_op, hz, smul_zero]
  force t ht x hx := by
    apply region_interior U
    refine L.force _ (scale hT ht) (fun hz => hx ?_)
    rw [rhs, hz, smul_zero]

public theorem clearance (t) (h : ∀ x ∈ S (T * t), 1 / 2 < ‖x‖) :
    Disjoint (region T U S t) (Metric.closedBall (-(t • T • U)) (1 / 2)) := by
  refine disjoint_left.mpr (fun x hx hball => (h (back T U t x) hx).not_ge ?_)
  rwa [Metric.mem_closedBall, dist_eq_norm_sub, sub_neg_eq_add] at hball

end HarmonicTransfer.GalileanScaling.Rescale

end

end OAI.MathematicalPhysics.NavierStokes
