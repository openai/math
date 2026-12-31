module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Equation
import OAI.MathematicalPhysics.NavierStokes.BoundedMild.InitialRegularity

/-!
# Viscosity scaling and translation of bounded mild solutions

In particular, each spatial period of the continuous datum is a
pointwise period of the classical velocity throughout its lifespan.
-/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open KernelOperators
open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp


local notation "X" => Leb ⊤ R3

variable {ν : ℝ}

/-! ## Change of viscosity -/

section
variable {f : X} {r : ℝ}

theorem solves_scale (hν : 0 < ν) (hr : 0 < r) {T : ℝ} {u : ℝ → X}
    (h : Solves ν f (r * T) u) :
    Solves (ν * r) (r • f) T (fun t => r • u (r * t)) := by
  have start := ((solves_iff hν).mp h).scale hr
  have send := start.map (r • ContinuousLinearMap.id ℝ X)
  refine (solves_iff (mul_pos hν hr)).mpr (send.congr ?_ ?_)
  · intro t _
    simp only [smul_apply, ContinuousLinearMap.id_apply, free, map_smul, mul_assoc]
  · intro t _ s _
    simp only [smul_apply, ContinuousLinearMap.id_apply, kernel, flux, map_smul,
      mul_assoc, mul_sub]

public lemma scale_max (hν : 0 < ν) (hr : 0 < r) {T : ℝ} (ht : ↑(r * T : ℝ) < lifespan ν f) :
    T < lifespan (ν * r) (r • f) ∧ EqOn (fun t => r • solution ν f (r * t))
      (solution (ν * r) (r • f)) (Icc 0 T) :=
  maximal (mul_pos hν hr) (solves_scale hν hr (solves hν ht))

theorem life_scale (hν : 0 < ν) (hr : 0 < r) (f : X) (T : ℝ) :
    T < lifespan (ν * r) (r • f) ↔ ↑(r * T : ℝ) < lifespan ν f := by
  refine ⟨fun h => ?_, fun h => (scale_max hν hr h).1⟩
  have lt := (scale_max (mul_pos hν hr) (inv_pos.mpr hr) (f := r • f) (T := r * T)
    (by rwa [inv_mul_cancel_left₀ hr.ne'])).1
  rwa [inv_smul_smul₀ hr.ne', mul_assoc, mul_inv_cancel₀ hr.ne', mul_one] at lt

end

/-! ## Translation -/

variable {T t : ℝ} {f : X}

lemma translate_ae_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : R3 → E} {g : Leb ⊤ E} (h : g =ᵐ[volume] a) (y : R3) :
    translateLp ℝ y g =ᵐ[volume] fun x => a (x + y) :=
  (translateLp_ae ℝ _ _).trans
    ((measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp h)

theorem flux_translate (y : R3) (t : ℝ) (f : X) :
    flux t (translateLp ℝ y f) = translateLp ℝ y (flux t f) :=
  Lp.ext <| (tensor_ae (translateLp_ae ℝ y f).symm t).trans
    (translate_ae_comp (tensor_ae (f := f) EventuallyEq.rfl t) y).symm

theorem solves_translate (hν : 0 < ν) {u : ℝ → X} (h : Solves ν f T u) (y : R3) :
    Solves ν (translateLp ℝ y f) T (fun t => translateLp ℝ y (u t)) := by
  have send := ((solves_iff hν).mp h).map (translateLp ℝ y).toContinuousLinearMap
  refine (solves_iff hν).mpr (send.congr ?_ ?_)
  · intro t ht
    change translateLp ℝ y (free ν f t) = free ν (translateLp ℝ y f) t
    rcases ht.1.eq_or_lt with rfl | pos
    · rw [free_zero, free_zero]
    exact ((evolutionOperator_heat.conv (𝕜 := ℝ) (mul_pos hν pos)).translate le_rfl y f).symm
  · intro t _ s hs
    simp only [kernel, neg_apply, map_neg, LinearIsometry.coe_toContinuousLinearMap,
      flux_translate, stokesLp_translate (p := ⊤) le_rfl (z := ν * (t - s)) (mul_pos hν (sub_pos.mpr hs.2))]

theorem periodic_velocity (hν : 0 < ν) {a : R3 → R3} (ae : a =ᵐ[volume] f) (hc : Continuous a)
    {y : R3} (per : Function.Periodic a y) (ht : 0 ≤ t) (hl : t < lifespan ν f) :
    Function.Periodic (velocity ν f t) y := by
  have same : translateLp ℝ y f = f :=
    Lp.ext <| (translate_ae_comp ae.symm y).trans (ae.mono fun x h => (per x).trans h)
  have send := solves_translate hν (solves hν hl) y
  rw [same] at send
  have eq : translateLp ℝ y (solution ν f t) = solution ν f t :=
    (maximal hν send).2 ⟨ht, le_rfl⟩
  have h := translate_ae_comp (velocity_ae_nonneg hν ae hc ht hl).symm y
  rw [eq] at h
  have smooth := continuous_velocity ν f t
  exact congrFun (coe_contRep_eq h (smooth.comp (continuous_id.add continuous_const))).symm

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
