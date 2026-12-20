module
public import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Defs
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Density and translation
-/

@[expose] public noncomputable section
open Set Function MeasureTheory Filter Topology
namespace OAI.NumberTheory.BSD.RADCOM.Profile
variable {G : QGroup}

variable {X : Type*} [TopologicalSpace X]

/-- Continuous profiles are dense in the pseudometric. -/
theorem dense_continuous : Dense {P : Profile G | Continuous P} := by
  rw [Metric.dense_iff]
  intro P ε hε
  obtain ⟨f, hf, hPf, hc, hi⟩ :=
    P.integrable.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let Q : Profile G :=
    ⟨fun z => |f z|, fun _ => abs_nonneg _, hc.abs.measurable,
      hc.abs.bddAbove_range_of_hasCompactSupport hf.abs, hf.abs⟩
  refine ⟨Q, ?_, hc.abs⟩
  rw [Metric.mem_ball, dist_comm, dist_eq]
  refine lt_of_le_of_lt (le_trans ?_ hPf) (half_lt_self hε)
  refine integral_mono (P.integrable.sub Q.integrable).abs (P.integrable.sub hi).norm (fun z => ?_)
  simpa only [abs_of_nonneg (P.nonneg z), Real.norm_eq_abs] using
    abs_abs_sub_abs_le_abs_sub (P z) (f z)

theorem isometry_toL1 : Isometry (toL1 (G := G)) := fun _ _ => rfl

theorem toL1_pull (P : Profile G) (e : Z G ≃ₜ Z G)
    (he : MeasurePreserving e (kappa G) (kappa G)) :
    (P.pull e).toL1 = Lp.compMeasurePreserving e he P.toL1 :=
  Lp.ext <| (P.pull e).coeFn_toL1.trans <| EventuallyEq.symm <|
    (Lp.coeFn_compMeasurePreserving P.toL1 he).trans <|
      P.coeFn_toL1.comp_tendsto he.quasiMeasurePreserving.tendsto_ae

theorem continuous_pull {P : X → Profile G} (hP : Continuous P) (e : X → (Z G ≃ₜ Z G))
    (hc : Continuous fun x : X × Z G => e x.1 x.2)
    (he : ∀ x, MeasurePreserving (e x) (kappa G) (kappa G)) :
    Continuous fun x => (P x).pull (e x) := by
  have hc' : Continuous fun x => (⟨e x, (e x).continuous⟩ : C(Z G, Z G)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ hc
  apply isometry_toL1.isUniformInducing.isInducing.continuous_iff.mpr
  exact ((isometry_toL1.continuous.comp hP).compMeasurePreservingLp hc' he
    ENNReal.one_ne_top).congr fun x => ((P x).toL1_pull (e x) (he x)).symm

@[fun_prop]
theorem continuous_rt {P : X → Profile G} {y : X → Z G}
    (hP : Continuous P) (hy : Continuous y) :
    Continuous fun x => (P x).rt (y x) :=
  continuous_pull hP (fun x => Homeomorph.mulRight (y x)⁻¹)
    (continuous_snd.mul (hy.inv.comp continuous_fst))
    (fun _ => measurePreserving_mul_right _ _)

@[fun_prop]
theorem continuous_ltv {P : X → Profile G} {y : X → Z G}
    (hP : Continuous P) (hy : Continuous y) :
    Continuous fun x => (P x).ltv (y x) :=
  continuous_pull hP (fun x => Homeomorph.mulLeft (y x)⁻¹)
    ((hy.inv.comp continuous_fst).mul continuous_snd)
    (fun _ => measurePreserving_mul_left _ _)

end OAI.NumberTheory.BSD.RADCOM.Profile
