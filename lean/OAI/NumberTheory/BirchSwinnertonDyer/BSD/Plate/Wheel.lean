module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Direction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.StageIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageUnity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The truncated Cauchy transform in one complex direction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace BSD.Plate

variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem Stage.PathAt.cdv_integral {f : ℝ × E → F} {a b : ℝ} {x : E}
    (h : (Room E).PathAt (Room F) f a b x) (u : CVec E) :
    (Room E).cdv (fun y => ∫ t in a..b, f (t, y)) x u =
    ∫ t in a..b, (Room E).cdv (fun y => f (t, y)) x u := by
  let L : (E →L[ℝ] F) →ₗ[ℝ] F :=
    (((CVec.extend.flip u).restrictScalars ℝ).comp
      (LinearMap.toContinuousLinearMap.symm.toLinearMap))
  change L (fderiv ℝ (fun y => ∫ t in a..b, f (t, y)) x) = _
  rw [h.hasFDerivAt_integral.fderiv]
  exact (L.toContinuousLinearMap.intervalIntegral_comp_comm
    h.partial_fderiv.intervalIntegrable).symm

namespace Wheel
open Stage

omit [FiniteDimensional ℂ E] in
theorem minus_smul (z : ℂ) (v : E) :
    (Turn.std E).minus (z • v) = conj z • (Turn.std E).minus v := by
  rw [← Turn.act_std, Turn.minus_act]

def phase (t : ℝ) := Complex.exp (t • ((2 * Real.pi) • Complex.I))

theorem smooth_phase : (Room ℝ).Smooth (Room ℂ) phase :=
  smooth_room_iff.mpr ((contDiff_id.smul contDiff_const).cexp)

theorem deriv_phase (t : ℝ) : deriv phase t = (2 * Real.pi) • (Complex.I * phase t) := by
  have h := ((hasDerivAt_id' t).smul_const ((2 * Real.pi) • Complex.I)).cexp.deriv
  rw [one_smul, mul_smul_comm, mul_comm _ Complex.I] at h
  exact h

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by simp [phase, Complex.norm_exp]

theorem phase_one : phase 1 = phase 0 := by simp [phase, Complex.real_smul, Complex.exp_two_pi_mul_I]

variable (v : E)

def loc (x : E) (r t : ℝ) := x + r • (phase t • v)

def halo (f : E → F) (x : E) (r : ℝ) :=
  ∫ t in (0:ℝ)..1, f (loc v x r t)

def weight (t : ℝ) := 2 * conj (phase t)

def ring (f : E → F) (x : E) (r : ℝ) :=
  ∫ t in (0:ℝ)..1, weight t • f (loc v x r t)

/-- Minus twice the first Fourier coefficient, integrated in radius. -/
def cauchy (R : ℝ) (f : E → F) (x : E) :=
  -∫ r in (0:ℝ)..R, ring v f x r

theorem smooth_weight : (Room ℝ).Smooth (Room ℂ) weight :=
  ((Room ℝ).smooth_const _).mul (smooth_phase.linear Complex.conjAe.toLinearEquiv.toLinearMap)

theorem smooth_loc {X : Type} [TopologicalSpace X] {M : Stage X}
    {x : X → E} {r t : X → ℝ}
    (hx : M.Smooth (Room E) x) (hr : M.Smooth (Room ℝ) r)
    (ht : M.Smooth (Room ℝ) t) :
    M.Smooth (Room E) (fun y => loc v (x y) (r y) (t y)) :=
  hx.add (hr.smul ((ht.trans smooth_phase).smul (M.smooth_const _)))

theorem smooth_angle (x : E) (r : ℝ) :
    (Room ℝ).Smooth (Room E) (loc v x r) :=
  smooth_loc v ((Room ℝ).smooth_const _) ((Room ℝ).smooth_const _) (Room ℝ).smooth_id

theorem angle (x : E) (r t : ℝ) :
    (Room ℝ).dv (loc v x r) t (1:ℝ) =
      (r * (2 * Real.pi)) • (Complex.I • phase t • v) := by
  have h := ((((smooth_phase t).differentiableAt.hasDerivAt.smul_const v).const_smul r).const_add x).deriv
  rw [deriv_phase, smul_assoc, mul_smul Complex.I, smul_smul] at h
  exact h

theorem radius (x : E) (r t : ℝ) :
    (Room ℝ).dv (fun s => loc v x s t) r (1:ℝ) = phase t • v := by
  have h := (((hasDerivAt_id' r).smul_const (phase t • v)).const_add x).deriv
  rw [one_smul] at h
  exact h

theorem shift (x : E) (r t : ℝ) :
    (Room E).dv (fun y => loc v y r t) x = LinearMap.id := by
  simp only [loc]
  rw [(Room E).smoothAt_id.dv_add ((Room E).smoothAt_const _), dv_const, add_zero]
  exact (Room E).D_id x

variable {f : E → F} (hf : (Room E).Smooth (Room F) f)
include hf

theorem family_halo (x : E) :
    ((Room ℝ).prod (Room ℝ)).Smooth (Room F) (fun p => f (loc v x p.2 p.1)) := by
  let M := Room ℝ
  exact (smooth_loc v ((M.prod M).smooth_const _) (M.smooth_snd M) (M.smooth_fst M)).trans hf

theorem smooth_halo (x : E) :
    (Room ℝ).Smooth (Room F) (halo v f x) :=
  (family_halo v hf x).integral 0 1

theorem family_ring {X : Type} [TopologicalSpace X] {M : Stage X}
    {x : X → E} {r : X → ℝ}
    (hx : M.Smooth (Room E) x) (hr : M.Smooth (Room ℝ) r) :
    ((Room ℝ).prod M).Smooth (Room F)
      (fun p => weight p.1 • f (loc v (x p.2) (r p.2) p.1)) := by
  let a := (Room ℝ).smooth_fst M
  let b := (Room ℝ).smooth_snd M
  exact (a.trans smooth_weight).smul ((smooth_loc v (b.trans hx) (b.trans hr) a).trans hf)

theorem smooth_ring :
    ((Room ℝ).prod (Room E)).Smooth (Room F) (fun p => ring v f p.2 p.1) :=
  (family_ring v hf ((Room ℝ).smooth_snd (Room E)) ((Room ℝ).smooth_fst (Room E))).integral _ _

theorem smooth_cauchy (R : ℝ) : (Room E).Smooth (Room F) (cauchy v R f) :=
  ((smooth_ring v hf).integral 0 R).neg

theorem cdv_ring (x : E) (r : ℝ) (u : CVec E) :
    (Room E).cdv (fun y => ring v f y r) x u =
    ring v (fun y => (Room E).cdv f y u) x r := by
  let M := Room E
  refine (((family_ring v hf M.smooth_id (M.smooth_const _ (c := r))).pathAt
    0 1 x).cdv_integral u).trans (intervalIntegral.integral_congr fun t _ => ?_)
  have s : M.Smooth M (fun y => loc v y r t) :=
    smooth_loc v M.smooth_id (M.smooth_const _) (M.smooth_const _)
  rw [((s.trans hf) x).cdv_const_smul (weight t), LinearMap.smul_apply, cdv,
    (s x).dv_trans (hf _), D_eq_dv, shift]
  rfl

theorem cdv_cauchy (x : E) (R : ℝ) (u : CVec E) :
    (Room E).cdv (cauchy v R f) x u = cauchy v R (fun y => (Room E).cdv f y u) x := by
  have h := (smooth_ring v hf).pathAt 0 R x
  unfold cauchy
  rw [h.integral.cdv_neg, LinearMap.neg_apply, h.cdv_integral]
  exact congrArg _ (intervalIntegral.integral_congr fun r _ => cdv_ring v hf x r u)

theorem polar (x : E) (r t : ℝ) (hr : r ≠ 0) :
    weight t • (Room E).cdv f (loc v x r t) ((Turn.std E).minus v) =
      (Room ℝ).dv (fun s => f (loc v x s t)) r (1:ℝ) +
      Complex.I • (r * (2 * Real.pi))⁻¹ •
        (Room ℝ).dv (fun s => f (loc v x r s)) t (1:ℝ) := by
  let M := Room ℝ
  have h : M.Smooth (Room E) (fun s => loc v x s t) :=
    smooth_loc v (M.smooth_const _) M.smooth_id (M.smooth_const _)
  rw [(h r).dv_trans (hf _), (smooth_angle v x r t).dv_trans (hf _),
    LinearMap.comp_apply, LinearMap.comp_apply, D_eq_dv, D_eq_dv]
  erw [radius v x r t, angle v x r t]
  rw [map_smul _ (r * (2 * Real.pi)), inv_smul_smul₀ (mul_ne_zero hr (by positivity)),
    weight, mul_smul, ← map_smul, ← minus_smul, cdv]
  erw [CVec.extend_minus]
  rw [smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  rfl

theorem ring_minus (x : E) (r : ℝ) (hr : r ≠ 0) :
    ring v (fun y => (Room E).cdv f y ((Turn.std E).minus v)) x r =
    deriv (halo v f x) r := by
  have h := (family_halo v hf x).pathAt 0 1 r
  let q (t : ℝ) := deriv (fun s => f (loc v x r s)) t
  let p (t : ℝ) := (Room ℝ).dv (fun z => f (loc v x z t)) r (1:ℝ)
  let c := (r * (2 * Real.pi))⁻¹
  have hp : IntervalIntegrable p volume 0 1 := h.intervalIntegrable_dv (1:ℝ)
  have hq : IntervalIntegrable q volume 0 1 := h.dt.intervalIntegrable
  have hz : ∫ t in (0:ℝ)..1, q t = 0 :=
    h.integral_dt.trans (sub_eq_zero.mpr (by simp [loc, phase_one]))
  calc
    _ = ∫ t in (0:ℝ)..1, p t + Complex.I • c • q t :=
      intervalIntegral.integral_congr (fun t _ => polar v hf x r t hr)
    _ = ∫ t in (0:ℝ)..1, p t := by
      rw [intervalIntegral.integral_add hp, intervalIntegral.integral_smul,
        intervalIntegral.integral_smul, hz, smul_zero, smul_zero, add_zero]
      exact (hq.smul c).smul _
    _ = _ := (h.dv_integral (1:ℝ)).symm

/-- Solves the antiholomorphic-direction derivative up to a circle mean error. -/
theorem cauchy_minus (x : E) (R : ℝ) :
    (Room E).cdv (cauchy v R f) x ((Turn.std E).minus v) =
    f x - halo v f x R := by
  have h := (((Room ℝ).smooth_fst (Room ℝ)).trans (smooth_halo v hf x)).pathAt 0 R 0
  have k : ∫ r in (0:ℝ)..R, deriv (halo v f x) r = halo v f x R - f x := by
    have h0 : halo v f x 0 = f x := by simp [halo, loc]
    rw [← h0]
    exact h.integral_dt
  rw [cdv_cauchy v hf, cauchy, neg_eq_iff_eq_neg, neg_sub, ← k]
  exact intervalIntegral.integral_congr_uIoo fun r hr => ring_minus v hf x r
    (by rintro rfl; exact left_notMem_uIoo hr)

omit hf

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem cauchy_zero (R : ℝ) (x : E)
    (h : ∀ r ∈ uIcc 0 R, ∀ t, f (loc v x r t) = 0) :
    cauchy v R f x = 0 := by
  have z (r) (hr : r ∈ uIcc 0 R) : ring v f x r = 0 := by simp [ring, h r hr]
  rw [cauchy, intervalIntegral.integral_congr z]
  simp

include hf

theorem map_cauchy {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    (L : F →ₗ[ℂ] G) (R : ℝ) (x : E) :
    L (cauchy v R f x) = cauchy v R (fun y => L (f y)) x := by
  let H := L.toContinuousLinearMap
  rw [cauchy, cauchy, map_neg]
  congr 1
  refine (H.intervalIntegral_comp_comm
    ((smooth_ring v hf).pathAt 0 R x).intervalIntegrable).symm.trans
      (intervalIntegral.integral_congr fun r _ => ?_)
  have k := (family_ring v hf (Room E).smooth_id
    ((Room E).smooth_const _ (c := r))).pathAt 0 1 x
  exact (H.intervalIntegral_comp_comm k.intervalIntegrable).symm.trans
    (intervalIntegral.integral_congr fun _ _ => H.map_smul _ _)

end Wheel

/-! ### Local solver -/

open Wheel

namespace Stage

variable (v : E) (l : E →ₗ[ℂ] ℂ) {x : E} {R : ℝ}

omit [FiniteDimensional ℂ E] in
private theorem small_radius {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 x, ∀ r ∈ uIcc 0 R, ∀ t, loc v y r t ∈ U := by
  have h : ContinuousAt (fun p : E × ℂ => p.1 + p.2 • v) (x, 0) :=
    continuousAt_fst.add (continuousAt_snd.smul continuousAt_const)
  obtain ⟨S, hS, T, hT, k⟩ := mem_nhds_prod_iff.mp (h.preimage_mem_nhds (by simpa using hU))
  obtain ⟨R, hR, rT⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  refine ⟨R, hR, ?_⟩
  filter_upwards [hS] with y hy r hr t
  rw [uIcc_of_le hR.le] at hr
  rw [loc, ← smul_assoc]
  apply k (mk_mem_prod hy (rT _))
  simpa [Metric.mem_closedBall, norm_smul, norm_phase, abs_of_nonneg hr.1] using hr.2

private theorem cutoff_wheel (hl : l v = 1) (hR : 0 < R) (x : E) :
    ∃ χ : E → ℂ, (Room E).Smooth (Room ℂ) χ ∧
      (∀ᶠ y in 𝓝 x, χ y = 1 ∧ ∀ t, χ (loc v y R t) = 0) ∧
      ∀ u, l u = 0 → ∀ y, (Room E).cdv χ y ((Turn.std E).minus u) = 0 := by
  let H := Metric.ball (l x) (R/2)
  have hH : H ∈ 𝓝 (l x) := Metric.ball_mem_nhds _ (half_pos hR)
  obtain ⟨ρ, hρ, -, -, hs, hx⟩ := (Room ℂ).bump hH
  have k := hρ.linear Complex.ofRealCLM.toLinearMap
  let L := l.restrictScalars ℝ
  refine ⟨_, (smooth_linear L).trans k, ?_, ?_⟩
  · filter_upwards [l.continuous_of_finiteDimensional.continuousAt.eventually
        (hx.and (show ∀ᶠ z in 𝓝 (l x), z ∈ H from hH))] with y hy
    change (ρ (l y) : ℂ) = 1 ∧ _
    refine ⟨by rw [hy.1, Complex.ofReal_one], fun t => ?_⟩
    have d : dist (l (loc v y R t)) (l y) = R := by
      rw [loc, ← smul_assoc, map_add, map_smul, hl, smul_eq_mul, mul_one,
        add_comm, dist_add_self_left, norm_smul, norm_phase, mul_one, Real.norm_eq_abs, abs_of_pos hR]
    have e : ρ (l (loc v y R t)) = 0 := by
      by_contra e
      have z := Metric.mem_ball.mp (hs (subset_tsupport ρ e))
      linarith [dist_triangle_right (l (loc v y R t)) (l y) (l x), Metric.mem_ball.mp hy.2]
    change ((ρ _ : ℝ) : ℂ) = 0
    exact congrArg Complex.ofReal e |>.trans Complex.ofReal_zero
  · intro u hu y
    rw [cdv]
    erw [CVec.extend_minus]
    rw [((smooth_linear L) y).dv_trans (k _), D_linear,
      LinearMap.comp_apply, LinearMap.comp_apply]
    have q : L ((Turn.std E).i u) = 0 := by rw [Turn.i_std]; change l _ = _; rw [map_smul, hu, smul_zero]
    erw [q, show L u = 0 from hu]
    rw [map_zero, smul_zero, add_zero, smul_zero]

/-- Local solver for one antiholomorphic partial. It preserves existing equations
of vanishing of other such partials (in complementary directions), and linear
value constraints. Use `U` to specify where input equations hold simultaneously. -/
theorem SmoothAt.solve_minus {f : E → F} (hf : (Room E).SmoothAt (Room F) f x)
    {v : E} {l : E →ₗ[ℂ] ℂ} (hl : l v = 1) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ g, (Room E).SmoothAt (Room F) g x ∧ ∀ᶠ y in 𝓝 x,
      (Room E).cdv g y ((Turn.std E).minus v) = f y ∧
      (∀ u, l u = 0 → (∀ z ∈ U, (Room E).cdv f z ((Turn.std E).minus u) = 0) →
        (Room E).cdv g y ((Turn.std E).minus u) = 0) ∧
      ∀ L : F →ₗ[ℂ] F, (∀ z ∈ U, L (f z) = 0) → L (g y) = 0 := by
  obtain ⟨k, hk, -, he⟩ := hf.exists_smooth univ_mem
  obtain ⟨R, hR, h⟩ := small_radius v (U := U ∩ {z | f =ᶠ[𝓝 z] k})
    (inter_mem hU he.eventuallyEq_nhds)
  obtain ⟨χ, hχ, hx, hu⟩ := cutoff_wheel v l hl hR x
  have hp := hχ.smul hk
  refine ⟨_, smooth_cauchy v hp R x, ?_⟩
  filter_upwards [hx, h, he] with y hx hy he
  refine ⟨?_, ?_, ?_⟩
  · rw [cauchy_minus v hp, he]
    simp [halo, hx]
  · intro u h0 hD
    rw [cdv_cauchy v hp]
    apply cauchy_zero
    intro r hr t
    rw [(hk _).cdv_smul (hχ _), ← cdv_congr (Room E) (hy r hr t).2,
      hD _ (hy r hr t).1, hu u h0, zero_smul, smul_zero, add_zero]
  · intro L hL
    rw [map_cauchy v hp]
    apply cauchy_zero
    intro r hr t
    rw [map_smul, ← (show f =ᶠ[𝓝 _] k from (hy r hr t).2).self_of_nhds,
      hL _ (hy r hr t).1, smul_zero]

end Stage

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
