module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HasIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Packing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD

-- internal

/-!
# Momentum integrals

Conveniences for differentiation under integrals; the angular integral
with packing window; homogeneity and integration by parts.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter MeasureTheory Function
open scoped Accelerate FastAdditive

section Compact

variable {E P F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ∞} {S : Set P}

/-- The compact parameters may also enter through a measurable auxiliary map. -/
theorem intJet_compact_param {x : E} {f : E → P → F}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : α → P} (hv : AEMeasurable v μ) (hs : IsCompact S)
    (hS : ∀ᵐ p ∂μ, v p ∈ S)
    (h : ∀ p ∈ S, CAt k (uncurry f) (x, p)) :
    IntJet k μ (fun x p => f x (v p)) x := /-impl-/ by
  have ae : ∀ᵐ y ∂μ.map v, y ∈ S :=
    (ae_map_iff hv hs.measurableSet).mpr hS
  have j := intJet_compact_measure hs ae h
  have eq : (fun x => ∫ p, f x (v p) ∂μ) =ᶠ[nhds x] fun x => ∫ y, f x y ∂μ.map v := by
    filter_upwards [hs.eventually_forall_of_forall_eventually
      (P := fun y p => CAt 0 (uncurry f) (y, p))
      (fun p hp => ((h p hp).lower zero_le).ev (by decide))] with y h'
    have hi := (intJet_compact_measure hs ae h').int [] le_rfl
    exact (integral_map hv hi.aestronglyMeasurable).symm
  refine ⟨j.reg.congr eq, fun w le => (j.int w le).comp_aemeasurable hv,
    fun w le => (pds_congr w eq).trans ((j.pds w le).trans ?_)⟩
  exact integral_map hv (j.int w le).aestronglyMeasurable

end Compact

namespace First.Red.Angular
open scoped TensRing

@[expose] def belt : Set (X 3) := len ⁻¹' Set.Icc 1 2

theorem compact : IsCompact belt := /-impl-/ by
  refine (isCompact_closedBall (0 : X 3) 2).of_isClosed_subset
    (isClosed_Icc.preimage (by fun_prop)) ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((norm_le_len p).trans hp.2)

theorem ne_zero {p : X 3} (hp : p ∈ belt) : p ≠ 0 := /-impl-/
  len_pos.mp (zero_lt_one.trans_le hp.1)

theorem shell_zero {p : X 3} (hp : p ∉ belt) : shell p = 0 := /-impl-/ by
  have e : window (len p) = 0 :=
    not_ne_iff.mp fun h => hp (Set.Ioo_subset_Icc_self (window_spec.2.1 _ h))
  simp [shell, e]

theorem shell_reg (p : X 3) : CAt ⊤ shell p := /-impl-/ by
  by_cases hp : p ∈ belt
  · exact (window_spec.1.contDiffAt.comp p (contDiffAt_len (ne_zero hp))).pow _
  refine (show CAt ⊤ (fun _ => (0 : ℝ)) p from contDiffAt_const).congr ?_
  filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hp] using fun _ h => shell_zero h

theorem shell_cont : Continuous shell := /-impl-/
  continuous_iff_continuousAt.mpr fun p => (shell_reg p).continuousAt

-- begin internal

private theorem shell_cp : HasCompactSupport shell :=
  HasCompactSupport.of_support_subset_isCompact compact fun _ h =>
    not_not.mp fun e => h (shell_zero e)

-- end internal

theorem shell_int : Integrable shell := /-impl-/
  shell_cont.integrable_of_hasCompactSupport shell_cp

/-- The angular integration measure. -/
def angle : Measure (X 3) := volume.withDensity fun p => ENNReal.ofReal (shell p)

instance : IsFiniteMeasure angle := /-impl-/ by
  constructor
  rw [angle, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact shell_int.lintegral_lt_top

theorem ae_belt : ∀ᵐ p ∂angle, p ∈ belt := /-impl-/ by
  rw [angle, ae_withDensity_iff shell_cont.measurable.ennreal_ofReal]
  exact Eventually.of_forall fun p h => not_not.mp fun e => h (by simp [shell_zero e])

theorem ae_ne : ∀ᵐ p ∂angle, p ≠ 0 := /-impl-/ ae_belt.mono fun _ h => ne_zero h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_eq (f : X 3 → E) : (∫ p, f p ∂angle) = ∫ p, shell p • f p := /-impl-/ by
  rw [angle, integral_withDensity_eq_integral_toReal_smul shell_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    dsimp [shell]; rw [ENNReal.toReal_ofReal (sq_nonneg _)])

omit [NormedSpace ℝ E] in
theorem int {f : X 3 → E} (h : ∀ p, p ≠ 0 → ContinuousAt f p) :
    Integrable f angle := /-impl-/ by
  rw [← Measure.restrict_eq_self_of_ae_mem ae_belt]
  exact (show ContinuousOn f belt from
    fun p hp => (h p (ne_zero hp)).continuousWithinAt).integrableOn_compact compact

variable {p : X 3}

-- begin internal

private theorem euler {a : X 3 → ℝ} (da : DifferentiableAt ℝ a p)
    (h : ∀ t : ℝ, 0 < t → t^3 * a (t • p) = a p) :
    (∑ j, p j * pd j a p) = -(3 * a p) := by
  change (∑ j, (Axes.coord j) p • pd j a p) = _
  rw [← fderiv_eq_sum]
  have u : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const p
  have v : HasDerivAt (fun t : ℝ => a (t • p)) (fderiv ℝ a p p) 1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • p)
      1 (by simpa using da.hasFDerivAt) u
  have c := ((hasDerivAt_pow 3 (1 : ℝ)).mul v).unique
    ((hasDerivAt_const _ (a p)).congr_of_eventuallyEq
      ((eventually_gt_nhds zero_lt_one).mono h))
  norm_num at c
  exact (neg_eq_of_add_eq_zero_right c).symm

private theorem window_ibp {f : X 3 → ℝ} (hf : ∀ p, p ≠ 0 → CAt 1 f p) (i : Fin 3) :
    HasIntegral volume (pd i (fun p => shell p * f p)) 0 := by
  let u := fun p => shell p * f p
  have c (p) : CAt 1 u p := by
    by_cases hp : p ∈ belt
    · exact ((shell_reg p).lower le_top).mul (hf p (ne_zero hp))
    refine (show CAt 1 (fun _ => (0 : ℝ)) p from contDiffAt_const).congr ?_
    filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hp] with q h
    exact mul_eq_zero_of_left (shell_zero h) _
  have cp : HasCompactSupport u := shell_cp.mul_right
  exact ⟨integrable_pd_of_compact cp c i, integral_pd_zero_of_compact cp c i⟩

private theorem radial (hp : p ≠ 0) :
    ∃ k : ℝ, ∀ i, pd i shell p = k * p i := by
  let w := fun r => window r ^ 2
  have h : DifferentiableAt ℝ w (len p) :=
    (window_spec.1.contDiffAt.differentiableAt (by decide)).pow _
  refine ⟨deriv w (len p) / len p, fun i => ?_⟩
  change pd i (fun y => w (len y)) p = _
  rw [pd_scalar i h.hasDerivAt (differentiableAt_len hp), pd, fderiv_len hp]
  simp [axis_pi]
  ring

-- end internal

/-- Angular integration kills derivatives of degree −2 functions.

Take `f e_i` minus its projection `g = a p` onto the radial direction.
This vector field has divergence `pd i f`, as `a` has degree −3 so `g`
has zero divergence. Thus multiplying by our radial test function
and integrating gives zero: the derivative falling on that test
function contributes nothing by orthogonality. -/
theorem pd_integral {f : X 3 → ℝ} (hf : ∀ p, p ≠ 0 → CAt 1 f p)
    (hf' : ∀ p, p ≠ 0 → ∀ t : ℝ, 0 < t → t^2 * f (t • p) = f p)
    (i : Fin 3) : HasIntegral angle (pd i f) 0 := /-impl-/ by
  refine ⟨int (fun p hp => ((hf p hp).pd i (show 0+1 ≤ _ by decide)).continuousAt), ?_⟩
  rw [integral_eq]
  let a (p : X 3) := p i * f p / len p^2
  let g (j : Fin 3) (p : X 3) := p j * a p
  have coord (p : X 3) (j) : CAt 1 (fun x => x j) p := (contDiff_apply ..).contDiffAt
  have ar (p) (hp : p ≠ 0) : CAt 1 a p :=
    ((coord p i).mul (hf p hp)).div ((contDiffAt_len hp).pow _)
      (pow_ne_zero _ (len_ne_zero.mpr hp))
  have gr (j p) (hp : p ≠ 0) : CAt 1 (g j) p := (coord p j).mul (ar p hp)
  have h := (window_ibp hf i).sub (HasIntegral.sum (s := Finset.univ)
    (fun j _ => window_ibp (gr j) j))
  rw [Finset.sum_const_zero, sub_zero] at h
  refine (h.congr ?_).eq
  filter_upwards [show ∀ᵐ p : X 3 ∂volume, p ≠ 0 by simp [ae_iff]] with p hp
  obtain ⟨k, e⟩ := radial hp
  have era := euler (ar p hp).diff1 (fun t ht => by
    simp only [a, Pi.smul_apply, smul_eq_mul, len_smul, abs_of_pos ht, mul_pow,
      ← hf' p hp t ht]
    field_simp)
  have pd_self (j) : pd j (fun x => x j) p = 1 := by
    simpa [pd_id] using pd_apply (f := fun x => x) (x := p) j differentiableAt_id j
  simp only [pd_mul _ ((shell_reg p).diff (by decide)) (gr _ p hp).diff1,
    pd_mul _ ((shell_reg p).diff (by decide)) (hf p hp).diff1, e]
  simp only [g, pd_mul _ (coord p _).diff1 (ar p hp).diff1, pd_self]
  have ha : (∑ j, p j^2) * a p = p i * f p := by
    dsimp [a]
    rw [← len_sq, mul_div_cancel₀ _ (pow_ne_zero _ (len_ne_zero.mpr hp))]
  tens_ring [ha, era]

end First.Red.Angular

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
