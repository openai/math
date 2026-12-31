module

public import OAI.Analysis.AsymptoticField.Flow.Chart
public import OAI.Analysis.AsymptoticField.Taylor
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Flow.Linear
import OAI.Analysis.AsymptoticField.MatrixCD
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Flow chart derivative estimates

* Chain rule for paths that touch.
* Jacobian determinant conservation under incompressibility.
* Explicit linear stability bounds via fundamental matrices.

## A chain rule when paths meet

Used when we have spatial jets of a flow chart and joint NI, but no more
than that in time. Pull a difference of paths through a time-dependent
map; where the paths meet, pull the derivative of the difference through
its spatial differential.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public noncomputable section
namespace Flow
open scoped FastCol FastMatrix

open Function Filter Set Metric
open scoped Topology

variable [Scale] {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]

theorem ballStep [IsUltrametricDist X] {x z v : X} {s : 𝓡} {d : ℝ}
    (hz : z ∈ closedBall x d) (hv : v ∈ closedBall 0 d) (hs : ‖s‖ ≤ 1) :
    z + s • v ∈ closedBall x d :=
  step_closedBall' hz (mem_closedBall_zero_iff.mp hv) hs

theorem JetThick.cball [IsUltrametricDist X] (x : X) {r d : ℝ} (h : r ≤ d) :
    JetThick (Metric.closedBall x d) (Metric.closedBall 0 r) :=
  fun _ hz _ hv _ hs => ballStep hz (closedBall_subset_closedBall h hv) hs.le

namespace CNIDiff

variable {X₀ : ℕ → Type} [Model X X₀] [ModelVectorSpace X X₀]
variable {F : 𝓡 → X → X} {I : Set 𝓡} {U : Set X}

theorem of_cjet {P : Set X} {A : ℝ}
    (ni : NearlyInternalOn (uncurry F) (I ×ˢ U)) (r : ∀ t ∈ I, RegularOn (F t) U)
    (hp : P ∈ 𝓝 0) (hx : JetThick U P)
    (h : ∀ t ∈ I, ∀ x ∈ U, JetBound P (F t) x A) : CNIDiff F I U where
  ni := ni
  diff t ht x hy := (h t ht x hy).reg.diff
  ni_d d := by
    have n := NearlyInternalOn.cds_cjet (g := fun x t => F t x)
      (ni.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (fun _ hp => ⟨hp.2, hp.1⟩))
      r (hx.isOpen hp) hp hx h [d]
    refine (n.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst)
      (fun _ hp => ⟨hp.2, hp.1⟩)).congr ?_
    intro p _
    simp [cds, dirDerivWithin]

open scoped Matrix.Norms.Elementwise in
theorem ni_jacobian {d : ℕ} {G : 𝓡 → AsymptoticVector d → AsymptoticVector d}
    {S : Set (AsymptoticVector d)}
    (h : CNIDiff G I S) : NearlyInternalOn (fun p => jacobianWithin univ (G p.1) p.2) (I ×ˢ S) := by
  refine NearlyInternalOn.of_entry fun i j => ?_
  simp only [jacobianWithin_apply, dirDerivWithin, fderivWithin_univ]
  exact (h.ni_d _).apply i

/-- Average spatial derivative over a chord.
Arguments: time, basepoint, displacement, vector. -/
private def avg (F : 𝓡 → X → X) (p : 𝓡 × X × X × X) :=
  intervalIntegral 0 1 fun s => fderiv 𝓡 (F p.1) (p.2.1 + s • p.2.2.1) p.2.2.2

private theorem cont [FiniteDimensional 𝓡 X] (h : CNIDiff F I U) {B C : Set X}
    (seg : ∀ x ∈ B, ∀ v ∈ C, ∀ s ∈ uIcc (0 : 𝓡) 1, x + s • v ∈ U) :
    ContinuousOn (avg F) (I ×ˢ B ×ˢ C ×ˢ univ) :=
  NearlyInternalOn.continuousOn (NearlyInternalOn.intervalIntegral_const (h.ni_deriv.comp
    ((NearlyInternalOn.id.fst.fst.prod (NearlyInternalOn.id.fst.snd.fst.add
      (NearlyInternalOn.id.snd.smul NearlyInternalOn.id.fst.snd.snd.fst))).prod
        NearlyInternalOn.id.fst.snd.snd.snd)
    (fun _ hp => ⟨⟨hp.1.1, seg _ hp.1.2.1 _ hp.1.2.2.1 _ hp.2⟩, trivial⟩)))

private theorem eval (h : CNIDiff F I U) {t} (ht : t ∈ I) {x v : X}
    (seg : ∀ s ∈ uIcc (0 : 𝓡) 1, x + s • v ∈ U) (a : 𝓡) :
    avg F (t, x, v, a • v) = a • (F t (x + v) - F t x) :=
  intervalIntegral_chord
    (h.ni.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id) (fun _ hy => ⟨ht, hy⟩))
    (fun _ hy => (h.diff _ ht _ hy).hasFDerivAt.hasFDerivWithinAt) (fun _ => seg _) a

variable [FiniteDimensional 𝓡 X] [IsUltrametricDist X]

/-- Chain rule for differences; no need for a time partial. -/
theorem deriv_touch (h : CNIDiff F I U)
    {I' : Set 𝓡} {t : 𝓡} (ht : t ∈ I') (hi : I' ⊆ I)
    {x z : 𝓡 → X} (hx : U ∈ 𝓝 (x t)) (hz : ContinuousWithinAt z I' t)
    (eq : z t = x t) {u} (d : HasDerivWithinAt (fun s => x s - z s) u I' t) :
    HasDerivWithinAt (fun s => F s (x s) - F s (z s)) (dirDerivWithin univ u (F t) (x t)) I' t := by
  -- For near times, take the average derivative on the chord z s ↝ x s.
  obtain ⟨r, hr, sub⟩ := nhds_basis_closedBall.mem_iff.mp hx
  let B := closedBall (x t) r
  let C := closedBall (0 : X) r
  have seg : ∀ y ∈ B, ∀ v ∈ C, ∀ s ∈ uIcc (0 : 𝓡) 1, y + s • v ∈ U := by
    intro y hy v hv s hs
    exact sub (ballStep hy hv ((dc_norm_step hs).trans_eq norm_one))
  let l := 𝓝[I' \ {t}] t
  have s₀ := nhdsWithin_mono t (sdiff_subset (s := I') (t := {t}))
  have z₀ : Tendsto z l (𝓝 (x t)) := eq ▸ hz.tendsto.mono_left s₀
  have v₀ : Tendsto (fun s => x s - z s) l (𝓝 0) := by
    simpa [eq] using d.continuousWithinAt.tendsto.mono_left s₀
  have e₁ := z₀.eventually (closedBall_mem_nhds _ hr)
  have e₂ := v₀.eventually (closedBall_mem_nhds _ hr)
  have T := (h.cont seg (t, x t, 0, u)
    ⟨hi ht, mem_closedBall_self hr.le, mem_closedBall_self hr.le, trivial⟩).tendsto
  rw [hasDerivWithinAt_iff_tendsto_slope] at d ⊢
  have val : avg F (t, x t, 0, u) = dirDerivWithin univ u (F t)
    (x t) := by simp [avg, intervalIntegral_const, dirDerivWithin]
  rw [val] at T
  refine (T.comp (tendsto_nhdsWithin_iff.mpr ⟨
    (tendsto_id'.mpr nhdsWithin_le_nhds).prodMk_nhds
      (z₀.prodMk_nhds (v₀.prodMk_nhds d)), ?_⟩)).congr' ?_
  · filter_upwards [self_mem_nhdsWithin, e₁, e₂] with s hs a b using ⟨hi hs.1, a, b, trivial⟩
  · filter_upwards [self_mem_nhdsWithin, e₁, e₂] with s hs a b
    simp only [id_eq, comp_apply, slope_def_module, eq, sub_self, sub_zero]
    rw [h.eval (hi hs.1) (seg _ a _ b), add_sub_cancel]

end CNIDiff
end Flow

/-! ## Conservation -/

namespace Flow
open scoped FastCol FastMatrix
open Set
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] {d : ℕ} {I : Set 𝓡} {U : Set (AsymptoticVector d)}
  {v F : 𝓡 → AsymptoticVector d → AsymptoticVector d} {x : AsymptoticVector d}

theorem CFlowChart.jacobianWithin_deriv (h : CFlowChart v F I U) (hI : I.OrdConnected)
    (hx : x ∈ U) {t : 𝓡} (ht : t ∈ I) :
    HasDerivWithinAt (fun t => jacobianWithin univ (F t) x)
      (jacobianWithin univ (v t) (F t x) * jacobianWithin univ (F t) x) I t := by
  change HasDerivWithinAt (fun s i j => dirDerivWithin univ (asymptoticUnitVec j) (F s) x i)
    (fun i j => (jacobianWithin univ (v t)
      (F t x) *ᵥ dirDerivWithin univ (asymptoticUnitVec j) (F t) x) i) I t
  simp only [hasDerivWithinAt_pi, jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
  intro i j
  exact hasDerivWithinAt_pi.mp ((h.jacobian hI hx (asymptoticUnitVec j)).deriv t ht) i

theorem det_rate {M : 𝓡 → AsymptoticMatrix d d} {t : 𝓡} {A : AsymptoticMatrix d d}
    (h : HasDerivWithinAt M (A * M t) I t) :
    HasDerivWithinAt (fun s => (M s).det) ((M t).det * A.trace) I t := by
  have dm : DifferentiableAt 𝓡 Matrix.det (M t) :=
    (RegularOn.id.det.diff _ (mem_univ (M t))).differentiableAt Filter.univ_mem
  have e := dirDerivWithin_det (F := id) (x := M t) differentiableAt_id (A * M t)
  simp only [dirDerivWithin, id_eq, fderivWithin_univ, fderiv_id, ContinuousLinearMap.id_apply,
    trace_adj_mul_right] at e
  rw [← e]
  exact dm.hasFDerivAt.comp_hasDerivWithinAt t h

theorem CFlowChart.det_eq_of (h : CFlowChart v F I U) (hI : I.OrdConnected)
    (hx : x ∈ U) (hd : ∀ t ∈ I, (jacobianWithin univ (F t) x).det ≠ 0 →
      cdiv univ (v t) (F t x) = 0)
    {a b : 𝓡} (ha : a ∈ I) (hb : b ∈ I) :
    (jacobianWithin univ (F b) x).det = (jacobianWithin univ (F a) x).det := by
  have n : NearlyInternalOn (fun t => jacobianWithin univ (F t) x) I :=
    h.base.ni_jacobian.comp (NearlyInternalOn.id.prod (.const x)) (fun _ ht => ⟨ht, hx⟩)
  have s := hI.uIcc_subset ha hb
  refine (n.det.mono s).eq_of_deriv_zero ?_
  intro t ht
  have g := det_rate ((h.jacobianWithin_deriv hI hx (s ht)).mono s)
  rw [trace_jacobianWithin] at g
  by_cases hz : (jacobianWithin univ (F t) x).det = 0
  · rwa [hz, zero_mul] at g
  · rwa [hd _ (s ht) hz, mul_zero] at g

theorem CFlowChart.det_eq (h : CFlowChart v F I U) (hI : I.OrdConnected)
    (hx : x ∈ U) (hd : ∀ t ∈ I, cdiv univ (v t) (F t x) = 0)
    {a b : 𝓡} (ha : a ∈ I) (hb : b ∈ I) :
    (jacobianWithin univ (F b) x).det = (jacobianWithin univ (F a) x).det :=
  h.det_eq_of hI hx (fun _ ht _ => hd _ ht) ha hb

end Flow

/-! ## Quantitative stability -/

namespace Flow
open scoped FastCol FastMatrix

open Set Function
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] {d : ℕ} {a b : 𝓡} {P Q : ℝ}

/-- First get qualitative stability, then use uniqueness
to read off every solution from the frame. -/
theorem linStable_of_matrix_mul {A : 𝓡 → AsymptoticVector d → AsymptoticVector d}
    (hA : NearlyInternalOn (uncurry A) (uIcc a b ×ˢ univ))
    (hl : ∀ t ∈ uIcc a b, ∃ L : AsymptoticVector d →L[𝓡] AsymptoticVector d, A t = ⇑L)
    {F G : 𝓡 → Matrix (Fin d) (Fin d) 𝓡}
    (hf : ∀ x, CTraj A (fun t => F t *ᵥ x) (uIcc a b))
    (inv : ∀ t ∈ uIcc a b, F t * G t = 1)
    (hp : ∀ t ∈ uIcc a b, ‖F t‖ ≤ P)
    (hq : ∀ t ∈ uIcc a b, ‖G t‖ ≤ Q) :
    LinStable A a b (P * Q) := by
  let D t := (Matrix.mulVecLin (F t)).toContinuousLinearMap
  have cancel t (ht : t ∈ uIcc a b) x : F t *ᵥ G t *ᵥ x = x := by
    rw [Matrix.mulVec_mulVec, inv t ht, Matrix.one_mulVec]
  have bij t (ht : t ∈ uIcc a b) : Bijective (D t) := by
    have k : RightInverse (G t *ᵥ ·) (D t) := cancel t ht
    exact ⟨(D t).toLinearMap.injective_iff_surjective.mpr k.surjective, k.surjective⟩
  obtain ⟨_, h⟩ := linStable_of_matrix hA hl (F := D) hf bij
  have bound := mul_nonneg ((norm_nonneg _).trans (hp a left_mem_uIcc))
    ((norm_nonneg _).trans (hq a left_mem_uIcc))
  refine ⟨bound, hA, hl, fun s hs t ht y hy => ?_⟩
  have ht' := uIcc_subset_uIcc_right hs ht
  rw [((h.right hs).left ht).unique hy ((hf _).mono (uIcc_subset_uIcc hs ht'))
    (cancel s hs (y s)).symm, mul_assoc]
  exact norm_mulVec_le_of_le (hp t ht') (norm_mulVec_le_of_le (hq s hs) le_rfl)

/-- The chart Jacobian supplies a fundamental matrix. -/
theorem CFlowChart.linStable {I : Set 𝓡} {U : Set (AsymptoticVector d)} {x}
    {v F : 𝓡 → AsymptoticVector d → AsymptoticVector d} (ch : CFlowChart v F I U)
    (ord : I.OrdConnected) (hx : x ∈ U) (arc : uIcc a b ⊆ I)
    (ni : NearlyInternalOn (uncurry (clin v (fun t => F t x))) (uIcc a b ×ˢ univ))
    (jac : ∀ t ∈ uIcc a b, let A := jacobianWithin univ (F t) x
      A.det ≠ 0 ∧ ‖A‖ ≤ P ∧ ‖A⁻¹‖ ≤ Q) :
    LinStable (clin v (fun t => F t x)) a b (P * Q) := by
  refine linStable_of_matrix_mul ni (fun _ _ => ⟨_, rfl⟩)
    (F := fun t => jacobianWithin univ (F t) x) (G := fun t => (jacobianWithin univ (F t) x)⁻¹)
    (fun y => ?_) (fun t h => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (jac t h).1))
    (fun t h => (jac t h).2.1) (fun t h => (jac t h).2.2)
  simp only [jacobianWithin_mulVec, dirDerivWithin, fderivWithin_univ]
  exact (ch.jacobian ord hx y).mono arc

end Flow

end

end OAI.Analysis.AsymptoticField
