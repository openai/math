module

public import OAI.MathematicalPhysics.NewtonianGravity.Superpose
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth integration

Integration of continuous paths as a bounded operator.
Smoothness (including analyticity) of interval integrals over parameters.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff unitInterval

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "π" => projIcc (0 : ℝ) 1 zero_le_one

private def integralPath (u : C(I, E)) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, u (π s)

private theorem hasDerivAt_path (u : C(I, E)) (t : ℝ) :
    HasDerivAt (integralPath u) (u (π t)) t :=
  ((u.continuous.comp continuous_projIcc).integral_hasStrictDerivAt 0 t).hasDerivAt

private def pathLinear : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun u := ⟨fun t => integralPath u t, (continuous_iff_continuousAt.mpr
    fun t => (hasDerivAt_path u t).continuousAt).comp continuous_subtype_val⟩
  map_add' u v := by
    ext t
    exact intervalIntegral.integral_add
      ((u.continuous.comp continuous_projIcc).intervalIntegrable _ _)
      ((v.continuous.comp continuous_projIcc).intervalIntegrable _ _)
  map_smul' r u := by
    ext t
    exact intervalIntegral.integral_smul r (fun s => u (π s))

private theorem bound (u : C(I, E)) : ‖pathLinear u‖ ≤ ‖u‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun t => ?_
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t.val) (f := fun s => u (π s)) (fun _ _ => u.norm_coe_le_norm _)).trans
    (mul_le_of_le_one_right (norm_nonneg u) (by rw [sub_zero, abs_of_nonneg t.prop.1]; exact t.prop.2))

/-- Primitive on the unit interval, with zero initial value. -/
def primitiveL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    C(I, E) →L[ℝ] C(I, E) :=
  pathLinear.mkContinuous 1 fun u => (bound u).trans_eq (one_mul _).symm

theorem norm_primitiveL_le : ‖primitiveL E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (bound u).trans_eq (one_mul _).symm

theorem primitiveL_apply (u : C(I, E)) (t : I) :
    primitiveL E u t = ∫ s in (0 : ℝ)..t, u (π s) := by
  unfold primitiveL
  exact Eq.refl _

@[simp]
theorem primitiveL_zero (u : C(I, E)) : primitiveL E u 0 = 0 := by
  simp [primitiveL_apply]

theorem primitiveL_congr {u : C(I, E)} {f : ℝ → E} (h : ∀ t : I, u t = f t) (t : I) :
    primitiveL E u t = ∫ s in (0 : ℝ)..t, f s := by
  rw [primitiveL_apply]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : s ∈ I := (ordConnected_Icc.uIcc_subset ⟨le_rfl, zero_le_one⟩ t.prop) hs
  rw [projIcc_of_mem _ hs']
  exact h ⟨s, hs'⟩

theorem primitiveL_deriv (u : C(I, E)) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => primitiveL E u (π s)) (u (π t)) I t := by
  refine (hasDerivAt_path u t).hasDerivWithinAt.congr_of_mem (fun s hs => ?_) ht
  rw [projIcc_of_mem _ hs, primitiveL_apply]
  rfl

private theorem unit {f : F × ℝ → E} {x : F} {n : ℕ∞ω}
    (hf : ∀ t ∈ I, ContDiffAt ℝ n f (x, t)) :
    ContDiffAt ℝ n (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x := by
  let u : C(I, ℝ) := ⟨_, continuous_subtype_val⟩
  obtain ⟨g, hg, h⟩ := Superpose.exists_param (f := f) (u := u) fun t => hf t t.prop
  let L := (ContinuousMap.evalCLM ℝ (1 : I)).comp (primitiveL E)
  refine (L.contDiff.contDiffAt.comp x hg).congr_of_eventuallyEq ?_
  filter_upwards [h] with y hy
  exact (primitiveL_congr (f := fun t => f (y, t)) hy 1).symm

/-- Smoothness of an interval integral with variable endpoints. -/
theorem contDiffAt_intervalIntegral_param {f : F → ℝ → E} {x : F} {n : ℕ∞ω} {a b : F → ℝ}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (hf : ∀ t ∈ uIcc (a x) (b x), ContDiffAt ℝ n (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ n (fun y => ∫ t in a y..b y, f y t) x := by
  let g (p : F × ℝ) := (b p.1 - a p.1) * p.2 + a p.1
  have hg (t : ℝ) : ContDiffAt ℝ n g (x, t) :=
    ((((hb.sub ha).comp (x, t) contDiffAt_fst).mul contDiffAt_snd).add
      (ha.comp (x, t) contDiffAt_fst))

  have hm {t : ℝ} (ht : t ∈ I) : g (x, t) ∈ uIcc (a x) (b x) := by
    dsimp [g]
    rw [show (b x - a x) * t + a x = (1-t) • a x + t • b x by simp only [smul_eq_mul]; ring]
    exact convex_Icc _ _ left_mem_uIcc right_mem_uIcc (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have h := unit (f := fun p => f p.1 (g p)) (x := x) fun t ht =>
    (hf _ (hm ht)).comp (x, t) (contDiffAt_fst.prodMk (hg t))
  refine ((hb.sub ha).smul h).congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp [g]

theorem contDiffAt_intervalIntegral {f : F → ℝ → E} {x : F} {n : ℕ∞ω} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ n (Function.uncurry f) (x, t)) :
    ContDiffAt ℝ n (fun y => ∫ t in a..b, f y t) x :=
  contDiffAt_intervalIntegral_param contDiffAt_const contDiffAt_const hf

end OAI.MathematicalPhysics.NewtonianGravity
