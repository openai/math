module

public import OAI.DifferentialTopology.Handles.PairedCoordinates

/-! Transverse squares at the seam of two attaching collars. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Coordinates on the transverse square at a paired collar. -/
def crossingParam (r η : ℝ) (z : unitCircle×ℝ) : twoTorus × ℂ := ((1, z.1), crossingArc r η z.2)
def crossingCoordinatesLift (r η : ℝ) (z : coordinatePlane) : twoTorus × ℂ :=
    crossingParam r η (circleParam z.1, z.2)

def localCoordinates (p : twoTorus × ℂ) : coordinatePlane := (argumentLift (-(1/2)) p.1.2, p.2.im)

variable {r η u : ℝ} {p : twoTorus × ℂ}

@[fun_prop] lemma smoothAt_crossingParam r η z : SmoothAt (crossingParam r η) z := by
 unfold crossingParam; fun_prop
@[fun_prop] lemma smoothAt_crossingCoordinatesLift r η z : SmoothAt (crossingCoordinatesLift r η) z := by
 unfold crossingCoordinatesLift; fun_prop

lemma argumentLift_num (v) : argumentLift (-(1/2)) v = 0 ↔ v = 1 := by
 constructor
 · intro h; exact (circleParam_argumentLift ..).symm.trans ((congr_arg circleParam h).trans circleParam_zero)
 rintro rfl
 exact show argumentLift _ 1 = 0 from by
    conv_lhs => arg 2; rw[←circleParam_zero]
    exact argumentLift_circleParam ⟨by norm_num, by norm_num⟩

lemma localCoordinates_iff :
    localCoordinates p = 0 ↔ p.1.2 = 1 ∧ p.2.im = 0 := by simp[localCoordinates, ←argumentLift_num _]

@[simp] lemma crossingChart_mid : crossingCoordinatesLift r η 0 = ((1, 1), ((r+η : ℝ) : ℂ)) := by simp[crossingCoordinatesLift, crossingParam]

lemma smoothAt_localCoordinates (e : p.1.2 = 1) : SmoothAt localCoordinates p := by
 have j : p.1.2 ≠ circleParam (-(1/2)) := by
    rw[e]; intro h; exact (ne_of_lt <| show -((1 : ℝ)/2)< 0 by norm_num)
      ((circleParam_eq_of_close (by norm_num)).mp (h.symm.trans circleParam_zero.symm))
 unfold localCoordinates; fun_prop

lemma localDiffeoAt_localCoordinates (e : 0<η) : LocalDiffeoAt
    (localCoordinates ∘ crossingCoordinatesLift r η) 0 := by
 let f := localCoordinates ∘ crossingCoordinatesLift r η
 have b : LeftInverseGerm f (fun z => (z.1, z.2/(η*2))) 0 :=
   ⟨(smoothAt_crossingCoordinatesLift ..).thenComp (smoothAt_localCoordinates <| by simp), by fun_prop (disch := positivity), by
      filter_upwards[continuousAt_fst.eventually
       (show ∀ᶠx in 𝓝 (0:ℝ),x∈Ico (-(1/2)) (-(1/2)+1) from
         Ico_mem_nhds (by norm_num) (by norm_num))] with z m
      simp [f, localCoordinates, crossingCoordinatesLift, crossingParam, crossingArc]
      field_simp; rw[argumentLift_circleParam m]⟩
 exact b.immersionAt.localDiffeoAt_of_dim_eq ((localDim_eq_finrank _).trans (localDim_eq_finrank _).symm)

lemma TransverseSquare.transverseSquare_at_offset
 {χ : twoTorus × ℂ → complexTwoSpace} {W : Set complexTwoSpace}
 (a : 0<η)
 (S : LocalDiffeoAt χ (crossingCoordinatesLift r η 0))
 (c : ContinuousOn (χ ∘ crossingCoordinatesLift r η) centeredSquare)
 (e : MapsTo (χ ∘ crossingCoordinatesLift r η) (punctureOrigin centeredSquare) Wᶜ)
 (v:∀ᶠy in 𝓝 (crossingCoordinatesLift r η 0), χ y∈W↔ y.1.2=1∧y.2.im=0):
 TransverseSquare W (χ (crossingCoordinatesLift r η 0)) (χ ∘ crossingCoordinatesLift r η) :=
   ⟨c, rfl, e, (smoothAt_crossingCoordinatesLift ..).thenComp S.smoothAt,
    TransverseSquare.exists_composition_chart S (by simp_rw [localCoordinates_iff]; exact v) (smoothAt_crossingCoordinatesLift ..)
      (smoothAt_localCoordinates (by simp)) (localCoordinates_iff.mpr (by simp)) (localDiffeoAt_localCoordinates a)⟩

lemma crossingParam_inj (e : 0<η) : Injective (crossingParam r η) := fun _ _ h => Prod.ext
  (Prod.mk.inj (Prod.mk.inj h).1).2 (crossingArc_inj e (Prod.mk.inj h).2)

lemma crossingParam_sq : MapsTo (crossingCoordinatesLift r η) centeredSquare
      (crossingParam r η '' cylinderOver (Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint)) := fun _ i => ⟨_, ⟨trivial, i.2⟩, rfl⟩

lemma parameter_eq_zero {z : coordinatePlane} (m : z ∈ centeredSquare)
    (w : circleParam z.1 = 1) : z.1 = 0 := by
  have a : z.1 ∈ Icc halfInterval.lowerEndpoint halfInterval.upperEndpoint := m.1
  simp only[halfInterval, mem_Icc] at a
  exact (circleParam_eq_of_close (show |z.1-0|<1 by rw[abs_lt]; constructor <;>linarith)).mp (w.trans circleParam_zero.symm)

end DifferentialTopology.Handles

end

end

end OAI
