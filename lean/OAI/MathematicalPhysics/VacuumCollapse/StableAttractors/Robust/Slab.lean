module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.JetCost
import Mathlib.Topology.TietzeExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

/-!
# Basic comparisons on slabs

Energy/residual quantities, restricting to a support class
(`CostAt`), transfer of energy costs to complex data.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open Wave Aug Set Filter MeasureTheory
open scoped Topology Accelerate

variable {ι : Type} [Fintype ι] {s : Stage}

theorem spaceTime_slice (hs : s.Valid) (I : Set ℝ) :
    spaceTime s.slice I = {x ∈ interior s.D | x 0 ∈ I} := by
  ext x
  simp only [spaceTime, region, hs.interior_slice, mem_ofPred_eq, mem_preimage, X.cons_tail]
  exact and_comm

theorem spaceTime_subset (s : Stage) (I : Set ℝ) :
    spaceTime s.slice I ⊆ s.slab I := by
  intro x hx
  refine ⟨?_, hx.1⟩
  rw [← X.cons_tail x]
  exact (interior_subset hx.2 : x.tail ∈ s.slice (x 0))

theorem measurable_spaceTime (hs : s.Valid) {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet (spaceTime s.slice I) := by
  rw [spaceTime_slice hs]
  exact isOpen_interior.measurableSet.inter (hI.preimage (continuous_apply 0).measurable)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞} {x : X 4} {a : LinearEq ι}

theorem residual_reg {u : X 4 → ι → E} (hu : CAt (n+2) u x)
    (ha : CAt n a x) : CAt n (residual a u) x :=
  (hu.pds (l := n) [0, 0] le_rfl).sub (ha.acc hu)

theorem residual_cts {D} (hD : IsClosed D) {u : X 4 → ι → E}
    (hu : COn 2 u D) (ha : ContinuousOn a D) :
    ContinuousOn (residual a u) D := by
  let f : C(D, Coeff ι) := ⟨_, ha.domRestrict⟩
  obtain ⟨g, hg⟩ := f.exists_restrict_eq hD
  have he (x) (hx : x ∈ D) : g x = a x := congrArg (fun z => z ⟨x, hx⟩) hg
  have hr : COn 0 (residual g u) D := fun x hx =>
    residual_reg (hu x hx) (contDiff_zero.mpr g.continuous).contDiffAt
  refine hr.continuousOn.congr fun x hx => ?_
  rw [residual, residual, he x hx]

theorem eSq_nonneg (d) (t) (u : X 4 → E) : 0 ≤ eSq d t u :=
  integral_nonneg fun _ => sq_nonneg _

theorem eSq_int (hs : s.Valid) {t} {u : X 4 → E}
    (hu : ∀ y ∈ s.slice t, CAt 2 u (X.cons t y)) :
    IntegrableOn (fun y => ‖first u (X.cons t y)‖^2) (interior (s.slice t)) := by
  have hf : ContinuousOn (fun y => first u (X.cons t y)) (s.slice t) := fun y hy =>
    ((first_reg (n := 1) (hu _ hy)).continuousAt.comp (f := X.cons t)
      (X.continuous_cons.comp (continuous_const.prodMk continuous_id)).continuousAt).continuousWithinAt
  exact ((hf.norm.pow 2).integrableOn_compact (hs.compact_slice t)).mono_set interior_subset

theorem residual_int (hs : s.Valid) {I} (hI : IsCompact I) {u : X 4 → ι → E}
    (hu : COn 2 u (s.slab I)) (ha : ContinuousOn a (s.slab I)) :
    IntegrableOn (fun x => ‖residual a u x‖^2) (spaceTime s.slice I) := by
  have hc := hs.compact_slab hI
  exact (((residual_cts hc.isClosed hu ha).norm.pow 2).integrableOn_compact hc).mono_set
    (spaceTime_subset _ _)

end

/-- Energy cost with support hypothesis on the test. -/
def CostAt (s : Stage) (a : LinearEq ι) (r t : ℝ) (S : Set (X 4)) (C : ℝ) : Prop :=
  ∀ u : X 4 → ι → ℝ, COn 2 u (s.slab (Icc r t)) →
    (∀ x ∈ s.slab (Icc r t), u x ≠ 0 → x ∈ S) →
    eSq s.slice t u ≤ C * (eSq s.slice r u +
      ∫ x in spaceTime s.slice (Icc r t), ‖residual a u x‖ ^ 2)

/-- Transfer such a cost to complex tests. -/
theorem complex_cost
    {a : LinearEq ι} {r t C : ℝ} {S} (h : CostAt s a r t S C)
    (hs : s.Valid) (ha : ContinuousOn a s.D) (hrt : r ≤ t)
    {u : X 4 → ι → ℂ} (hu : COn 2 u (s.slab (Icc r t)))
    (hsu : ∀ x ∈ s.slab (Icc r t), u x ≠ 0 → x ∈ S) :
    eSq s.slice t u ≤ 2 * |C| * (eSq s.slice r u +
      ∫ x in spaceTime s.slice (Icc r t), ‖residual a u x‖ ^ 2) := by
  let W (p : ℂ →L[ℝ] ℝ) (x : X 4) (i) := p (u x i)
  let T (p : ℂ →L[ℝ] ℝ) : (ι → ℂ) →L[ℝ] (ι → ℝ) := .pi fun i => p.comp (.proj i)
  let D := s.slab (Icc r t)
  have hw p : COn 2 (W p) D :=
    fun _ hx => (T p).contDiff.contDiffAt.comp _ (hu _ hx)
  have hf p x (hx : x ∈ D) i :
      first (W p) x i = T p (first u x i) := by
    cases i with
    | none => rfl
    | some i =>
      rw [first_some, first_some]
      exact pds_clm (T p) [i] ((hu _ hx).lower (by decide : (1 : ℕ∞) ≤ 2))
  have ha' : ContinuousOn a D := ha.mono fun _ hx => hx.1
  let D' := spaceTime s.slice (Icc r t)
  let Y := |C| * (eSq s.slice r u + ∫ x in D', ‖residual a u x‖^2)
  -- Any real projection costs at most the complex RHS: the projection
  -- commutes with the jet and the residual.
  have hY (p : ℂ →L[ℝ] ℝ) (hp : ∀ z, ‖p z‖ ≤ ‖z‖) : eSq s.slice t (W p) ≤ Y := by
    refine (h (W p) (hw p) ?_).trans ?_
    · exact fun x hx hy => hsu x hx fun he =>
        hy ((congrArg (T p) he).trans (map_zero _))
    have hp' z : ‖T p z‖ ≤ ‖z‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
        (hp _).trans (norm_le_pi_norm z i)
    refine mul_le_mul (le_abs_self _) (add_le_add ?_ ?_) (add_nonneg (eSq_nonneg ..)
      (integral_nonneg fun _ => sq_nonneg _)) (abs_nonneg _)
    · have hr := left_mem_Icc.mpr hrt
      refine setIntegral_mono_on
        (eSq_int hs fun _ hy => hw p _ ⟨hy, hr⟩)
        (eSq_int hs fun _ hy => hu _ ⟨hy, hr⟩)
        isOpen_interior.measurableSet fun _ hy => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      rw [hf p _ ⟨(interior_subset hy : _ ∈ s.slice _), hr⟩ i]
      exact (hp' _).trans (norm_le_pi_norm _ i)
    · refine setIntegral_mono_on (residual_int hs isCompact_Icc (hw p) ha')
        (residual_int hs isCompact_Icc hu ha') (measurable_spaceTime hs measurableSet_Icc)
        fun x hx => ?_
      apply pow_le_pow_left₀ (norm_nonneg _)
      have hx' := hu _ (spaceTime_subset _ _ hx)
      refine le_trans (le_of_eq <| congrArg norm ?_) (hp' _)
      exact (a x).lhs_clm p hx'

  -- Bound the complex energy by the sum, via the pointwise statement
  -- (squared sup norm is subadditive across real + imaginary parts).
  rw [mul_assoc, two_mul]
  refine le_trans ?_ (add_le_add (hY Complex.reCLM Complex.abs_re_le_norm)
    (hY Complex.imCLM Complex.abs_im_le_norm))
  have ht := right_mem_Icc.mpr hrt
  have he p := eSq_int hs (t := t) (u := W p) fun _ hy => hw p _ ⟨hy, ht⟩
  unfold eSq
  rw [← integral_add (he _) (he _)]
  refine setIntegral_mono_on (eSq_int hs fun _ hy => hu _ ⟨hy, ht⟩)
    ((he _).add (he _)) isOpen_interior.measurableSet fun y hy => ?_
  let x := X.cons t y
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), Complex.sq_norm,
    Complex.normSq_apply, ← sq, ← sq]
  have hp p : (T p (first u x i) j)^2 ≤ ‖first (W p) x‖^2 := by
    rw [← hf p x ⟨(interior_subset hy : _ ∈ s.slice _), ht⟩, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((norm_le_pi_norm (first (W p) x i) j).trans (norm_le_pi_norm (first (W p) x) i)) 2
  exact add_le_add (hp Complex.reCLM) (hp Complex.imCLM)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
