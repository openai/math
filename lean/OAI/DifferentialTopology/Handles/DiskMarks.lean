module

public import OAI.DifferentialTopology.Handles.CurveComplement
public import OAI.DifferentialTopology.Handles.TrivialTransport

namespace OAI

@[expose] public section

/-! Marks in disks and squares. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace ScaledDisk
variable (p : ScaledDisk) {z x o : ℂ}

def attachingEdge := p.parametrize '' unitCircleSet
lemma isCompact_attachingEdge : IsCompact p.attachingEdge :=
    isCompact_unitCircleSet.image p.continuous_parametrize

lemma openDisk_open : IsOpen p.openDisk := (p.diffeoOn _).image isOpen_ball
lemma not_mem_openDisk_iff :
    x ∉ p.openDisk ↔ 1 ≤‖p.inverse.parametrize x‖ := by rw [openDisk, ScaledDisk.mem_image_iff, mem_ball_zero_iff, not_lt]

lemma attachingEdge_avoids_openDisk : o ∈ p.attachingEdge → o ∉ p.openDisk := by
 rw[attachingEdge, ScaledDisk.mem_image_iff, mem_unitCircleSet, not_mem_openDisk_iff]
 exact Eq.ge

lemma center_mem_openDisk : p.center ∈ p.openDisk := ⟨0, by simp, parametrize_zero p⟩

/-- Radial displacement supported in a scaled disk. -/
def projectOut (p : ScaledDisk) (x : ℂ) : ℂ :=
     p.parametrize (max 1 (‖p.inverse.parametrize x‖⁻¹) • p.inverse.parametrize x)

lemma projectOut_eq_self (h : z ∉ p.openDisk) : p.projectOut z = z := by
 rw[projectOut, max_eq_left (inv_le_one_of_one_le₀ <| p.not_mem_openDisk_iff.mp h), one_smul, parametrize_op]

lemma projectOut_mem_attachingEdge (h : z ∈ p.closedDisk) (n : z ≠ p.center) :
    p.projectOut z ∈ p.attachingEdge := by
 have d : 0<‖p.inverse.parametrize z‖ := norm_pos_iff.mpr fun i => n <| by
   rw[←parametrize_zero,←i, parametrize_op]
 have g : ‖p.inverse.parametrize z‖ ≤ 1 := mem_closedUnitDisk_iff.mp (ScaledDisk.mem_image_iff.mp h)
 rw [projectOut, max_eq_right ((one_le_inv₀ d).mpr g)]
 exact mem_image_of_mem _ (mem_unitCircleSet.mpr (by rw[norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr d.le),
         inv_mul_cancel₀ d.ne']))

lemma projectOut_mem {D : Set ℂ} (a : p.attachingEdge ⊆ D) (w : x ∈ D) (n : x ≠ p.center) :
    p.projectOut x ∈ D\p.openDisk := by
 by_cases h : x ∈ p.openDisk
 · have r := p.projectOut_mem_attachingEdge (p.openDisk_subset_closedDisk h) n
   exact ⟨a r, p.attachingEdge_avoids_openDisk r⟩
 rw [p.projectOut_eq_self h]; exact ⟨w, h⟩

@[fun_prop] lemma cont_projectOut (n : z ≠ p.center) : ContinuousAt p.projectOut z := by
 unfold projectOut
 have :‖p.inverse.parametrize z‖ ≠ 0 := norm_ne_zero_iff.mpr fun i => n <| by rw[←parametrize_zero,←i, parametrize_op]
 fun_prop (disch := assumption)
end ScaledDisk

def halfInterval : Interval := ⟨-(1/2), 1/2, by norm_num⟩
def fromCenteredCoords : coordinatePlane → ℂ := fun s => squareCenter+Complex.equivRealProdCLM.symm s
def centeredCoords : ℂ → coordinatePlane := fun x => Complex.equivRealProdCLM (x-squareCenter)

@[fun_prop] lemma continuous_fromCenteredCoords : Continuous fromCenteredCoords := by unfold fromCenteredCoords; fun_prop
@[fun_prop] lemma continuous_centeredCoords : Continuous centeredCoords := by unfold centeredCoords; fun_prop
@[simp] lemma fromCenteredCoords_centeredCoords (x) : fromCenteredCoords (centeredCoords x) = x := by rw[fromCenteredCoords, centeredCoords, ContinuousLinearEquiv.symm_apply_apply]; abel
@[simp] lemma centeredCoords_fromCenteredCoords (s) : centeredCoords (fromCenteredCoords s) = s := by simp[centeredCoords, fromCenteredCoords]
@[simp] lemma centeredCoords_zero {x} : centeredCoords x = 0 ↔ x = squareCenter := by rw[centeredCoords, map_eq_zero_iff _ Complex.equivRealProdCLM.injective, sub_eq_zero]
@[simp] lemma fromCenteredCoords_re (s) : (fromCenteredCoords s).re = 1/2+s.1 := by
 rw[fromCenteredCoords, Complex.add_re, squareCenter_re]; rfl
@[simp] lemma fromCenteredCoords_im (s) : (fromCenteredCoords s).im = 1/2+s.2 := by
 rw[fromCenteredCoords, Complex.add_im, squareCenter_im]; rfl

lemma mem_square_iff_norm_le {s} : fromCenteredCoords s ∈ square ↔ ‖s‖ ≤ 1/2 := by
 rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_le]
 simp only [square, mem_ofPred_eq, fromCenteredCoords_re, fromCenteredCoords_im, timeInterval, mem_Icc]
 constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma mem_openSquare_iff_norm_lt {s} : fromCenteredCoords s ∈ openUnitSquare ↔ ‖s‖<1/2 := by
 rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt, Real.norm_eq_abs, abs_lt]
 simp only [openUnitSquare, mem_ofPred_eq, fromCenteredCoords_re, fromCenteredCoords_im, mem_Ioo]
 constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E]
def clampRadius (r : ℝ) (x : E) : E := (r/max r ‖x‖) • x
variable {r : ℝ} {x : E}
@[fun_prop] lemma continuous_clampRadius (d : 0<r) : Continuous (clampRadius (E := E) r) := by
  have : ∀ x : E, max r ‖x‖ ≠ 0 := fun _ => ne_of_gt (d.trans_le <| le_max_left ..)
  unfold clampRadius; fun_prop (disch := apply this)
lemma clampRadius_of_norm_le (d : 0<r) (i :‖x‖ ≤ r) : clampRadius r x = x := by
 rw[clampRadius, max_eq_left i, div_self d.ne', one_smul]
lemma norm_clampRadius_of_ge (d : 0<r) (i : r ≤‖x‖) :‖clampRadius r x‖= r := by
 rw[clampRadius, max_eq_right i, norm_smul, Real.norm_of_nonneg (by positivity),
     div_mul_cancel₀ _ (ne_of_gt (d.trans_le i))]
lemma clampRadius_bound (d : 0<r) (x : E) :‖clampRadius r x‖ ≤ r := by
 rcases le_total ‖x‖ r with i|i
 · rwa[clampRadius_of_norm_le d i]
 exact (norm_clampRadius_of_ge d i).le

def puncturedSquare : Set ℂ := square \ punctureDisk.openDisk
def retractToPuncturedSquare : coordinatePlane → ℂ :=
    punctureDisk.projectOut ∘ fromCenteredCoords ∘ clampRadius (1/2)
variable {s : coordinatePlane} {z : ℂ}

lemma clampRadius_ne_center (n : s ≠ 0) : fromCenteredCoords
    (clampRadius (1/2) s) ≠ squareCenter := by
 intro v
 have u : clampRadius (1/2) s = 0 := by rw [←centeredCoords_fromCenteredCoords (clampRadius ..), centeredCoords_zero, v]
 rcases le_total (1/2) ‖s‖ with h|h
 · have := norm_clampRadius_of_ge (half_pos (one_pos : (0 : ℝ) < 1)) h
   rw[u, norm_zero] at this; norm_num at this
 exact n (by rwa[clampRadius_of_norm_le (half_pos (one_pos : (0 : ℝ) < 1)) h] at u)

lemma retractToPuncturedSquare_eq_of_mem (i : fromCenteredCoords s ∈ puncturedSquare) :
    retractToPuncturedSquare s = fromCenteredCoords s := by
 dsimp only[retractToPuncturedSquare, comp_apply]
 rw[clampRadius_of_norm_le (half_pos (one_pos : (0 : ℝ) < 1)) (mem_square_iff_norm_le.mp i.1), punctureDisk.projectOut_eq_self i.2]
lemma boundary_mem_puncturedSquare {z} (i : z ∈ square) (a : z ∉ openUnitSquare) :
    z ∈ puncturedSquare :=
 ⟨i, fun ⟨_, g, h⟩ => a (h ▸ punctureDisk_mem_openUnitSquare ((mem_ball_zero_iff.mp g).le.trans one_le_two))⟩

lemma puncturedSquare_center (w : z ∈ puncturedSquare) : z ≠ squareCenter := fun e => w.2 (e ▸ punctureDisk.center_mem_openDisk)
lemma retractToPuncturedSquare_mem (n : s ≠ 0) : retractToPuncturedSquare s ∈ puncturedSquare :=
    punctureDisk.projectOut_mem (seam_subset_openSquare.trans openUnitSquare_subset)
  (mem_square_iff_norm_le.mpr (clampRadius_bound (half_pos (one_pos : (0 : ℝ) < 1)) _)) (clampRadius_ne_center n)
lemma retractToPuncturedSquare_cont : ContinuousOn retractToPuncturedSquare (punctureOrigin univ) :=
 (show ContinuousOn punctureDisk.projectOut (({squareCenter}ᶜ : Set ℂ)) from fun _ n =>
      (punctureDisk.cont_projectOut n).continuousWithinAt).comp
        (continuous_fromCenteredCoords.comp (continuous_clampRadius (half_pos (one_pos : (0 : ℝ) < 1)))).continuousOn (fun _ v => clampRadius_ne_center v.2)

lemma retractToPuncturedSquare_eq (i : z ∈ puncturedSquare) : retractToPuncturedSquare
    (centeredCoords z) = z := by
 rw [retractToPuncturedSquare_eq_of_mem, fromCenteredCoords_centeredCoords]
 rwa [fromCenteredCoords_centeredCoords]

lemma halfInterval_retractToPuncturedSquare (i : s ∈ rectangleBoundary halfInterval halfInterval) :
   torusParam (retractToPuncturedSquare s) = (circleParam (1/2+s.1), circleParam (1/2+s.2)) := by
 have a : fromCenteredCoords s ∈ square := by
   simp only [square, mem_ofPred_eq, fromCenteredCoords_re, fromCenteredCoords_im]
   obtain ⟨⟨a, b⟩, c, d⟩ := i.1
   simp only [halfInterval] at *
   exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
 have b : fromCenteredCoords s ∉ openUnitSquare := by
   intro h; obtain ⟨⟨p, q⟩, u, v⟩ := h
   rw [fromCenteredCoords_re] at p q; rw[fromCenteredCoords_im] at u v
   exact i.2 (by simp only [openRectangle, mem_prod, halfInterval, Interval.interior, mem_Ioo]
                 exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
 rw[retractToPuncturedSquare_eq_of_mem (boundary_mem_puncturedSquare a b), torusParam, fromCenteredCoords_re, fromCenteredCoords_im]

variable {X : Type} {G : Type} [Group G] {H : (timeParameter → X) → G} {f : twoTorus → X}
lemma halfInterval_comm (h : Commute (H (circlePath (f ∘ TorusFactor.first.coordinateCircle))) (H (circlePath (f ∘ TorusFactor.second.coordinateCircle)))) :
 boundaryTransport (fun p => H ((f ∘ torusParam ∘ retractToPuncturedSquare) ∘ p)) halfInterval halfInterval = 1 := by
 let b := admissibleBoundary_rectangleBoundary halfInterval halfInterval
 have e :∀ t : timeParameter, 1/2+halfInterval.parametrize t = t.val := fun _ => by unfold halfInterval Interval.parametrize; ring
 have d : 1/2+halfInterval.lowerEndpoint = 0 ∧ 1/2+halfInterval.upperEndpoint = 1 := by norm_num [halfInterval]

 have h := h.eq
 simp only [circlePath, comp_def, parametrizeCircle, TorusFactor.coordinateCircle_a, TorusFactor.coordinateCircle_b] at h
 simp only [boundaryTransport, comp_def,
    halfInterval_retractToPuncturedSquare (b.bottom.mapsInto _), halfInterval_retractToPuncturedSquare (b.top.mapsInto _),
    halfInterval_retractToPuncturedSquare (b.left.mapsInto _), halfInterval_retractToPuncturedSquare (b.right.mapsInto _)]
 simp only [horizontalPath, verticalPath, d, e, circleParam_zero, circleParam_one]
 rw[h]; group

lemma trivialHolonomy_puncturedSquare {H : (timeParameter → twoTorus) → G}
    (a : IsPathTransport puncturedTorus H)
    (h : Commute (H (circlePath TorusFactor.first.coordinateCircle)) (H (circlePath TorusFactor.second.coordinateCircle))) :
    TrivialHolonomyOn (fun p => H (torusParam ∘ p)) puncturedSquare := by
  have w : PuncturedRectangle (punctureOrigin univ) {0} halfInterval halfInterval :=
     ⟨by norm_num [halfInterval, openRectangle, Interval.interior], fun _ i => ⟨trivial, by simpa using i.2⟩⟩
  have j := a.pullback (continuous_torusParam.comp_continuousOn retractToPuncturedSquare_cont)
     (fun _ i => puncturedTorus_square ▸ mem_image_of_mem _ (retractToPuncturedSquare_mem i.2))
  have m : TrivialHolonomyOn _ _ := Pin.trivialHolonomy isOpen_univ trivial convex_univ j (Eventually.frequently <| by
    filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds (half_pos (one_pos : (0 : ℝ) < 1))).filter_mono nhdsWithin_le_nhds]
       with r (r': 0<r) b
    obtain ⟨_, _, d⟩ := contour_transportValue j w r r' <| by
      intro z i; apply closedBall_subset_closedBall b at i
      rw[mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_le] at i
      exact i
    exact MulEquiv.injective _ (d.symm.trans ((halfInterval_comm (f := id) h).trans (map_one _).symm)))
  intro p i e
  have t := m (i.comp continuous_centeredCoords.continuousOn (fun _ w => ⟨trivial, mt centeredCoords_zero.mp (puncturedSquare_center w)⟩))
    (congr_arg centeredCoords e)
  simpa only[comp_def, retractToPuncturedSquare_eq (i.mapsInto _)] using t

end DifferentialTopology.Handles

end

end

end OAI
