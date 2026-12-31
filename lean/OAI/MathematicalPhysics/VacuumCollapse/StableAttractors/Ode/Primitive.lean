module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Primitive on continuous functions over a compact interval

We use an extension of the integrand by its endpoint values to avoid
boundary issues in differentiating (`prim_deriv`). Then restrict
again to the interval to obtain the operator `prim`.
-/

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ}

theorem compact_uIcc : CompactSpace (uIcc a b) :=
  isCompact_iff_compactSpace.mp isCompact_uIcc

attribute [local instance] compact_uIcc

def clamp (a b : ℝ) : ℝ → uIcc a b := projIcc _ _ inf_le_sup

theorem clamp_mem {x : ℝ} (hx : x ∈ uIcc a b) : (clamp a b x : ℝ) = x :=
  congrArg Subtype.val (projIcc_of_mem inf_le_sup hx)

theorem continuous_clamp : Continuous (clamp a b) := continuous_projIcc

variable [CompleteSpace E]

theorem prim_deriv (f : C(uIcc a b, E)) (t : ℝ) :
    HasDerivAt (fun x => ∫ r in a..x, f (clamp a b r)) (f (clamp a b t)) t :=
  ((f.continuous.comp continuous_clamp).integral_hasStrictDerivAt a t).hasDerivAt

/-- Primitive from the first endpoint. -/
def prim (a b : ℝ) : C(uIcc a b, E) →L[ℝ] C(uIcc a b, E) :=
  let L : C(uIcc a b, E) →ₗ[ℝ] C(uIcc a b, E) :=
    { toFun := fun f =>
        ⟨fun x => ∫ r in a..(x : ℝ), f (clamp a b r),
          (continuous_iff_continuousAt.mpr fun x => (prim_deriv f x).continuousAt).comp
            continuous_subtype_val⟩
      map_add' := fun f g => ContinuousMap.ext fun _ => intervalIntegral.integral_add
        ((f.continuous.comp continuous_clamp).intervalIntegrable ..)
        ((g.continuous.comp continuous_clamp).intervalIntegrable ..)
      map_smul' := fun c f => ContinuousMap.ext fun _ =>
        intervalIntegral.integral_smul c (f ∘ clamp a b) }
  L.mkContinuous (E := C(uIcc a b, E)) (F := C(uIcc a b, E))
    (σ := RingHom.id ℝ) |b - a| fun f => by
      rw [mul_comm, ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (abs_nonneg _))]
      intro x
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun _ _ => f.norm_coe_le_norm _)).trans ?_
      exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc x.property) (norm_nonneg f)

theorem prim_apply (f : C(uIcc a b, E)) (x : uIcc a b) :
    prim a b f x = ∫ r in a..(x : ℝ), f (clamp a b r) := rfl

theorem prim_eq (f : C(uIcc a b, E)) {g : ℝ → E} (h : ∀ r, f r = g r)
    (x : uIcc a b) :
    prim a b f x = ∫ r in a..(x : ℝ), g r := by
  rw [prim_apply]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp
  rw [h, clamp_mem (uIcc_subset_uIcc_left x.property hr)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
