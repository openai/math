module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriodize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fillet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Regularity and cutoffs via periodization

This continues `Periodize`. Compact support calculus via a single finite sum
locally; Fourier coefficients after `roll`; constructing cutoff functions that
roll to one.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff Topology

variable {d : ℕ}

section
variable {E : Type*} [NormedAddCommGroup E]
  {f : X d → E} {s : Set (X d)}

-- begin internal

private theorem roll_ev (hs : Bornology.IsBounded s) {K : Set (X d)} (hK : Bornology.IsBounded K) :
    ∃ t : Finset (Z d), ∀ {f : X d → E}, Function.support f ⊆ s → ∀ {x}, x ∈ K →
      roll f =ᶠ[𝓝 x] fun y => ∑ k ∈ t, f (y + step k) := by
  obtain ⟨t, h⟩ := roll_local_finset (E := E) hs (hK.thickening (δ := 1))
  exact ⟨t, fun {_} hf _ hx => mem_of_superset
    (nhds_le_nhdsSet hx (Metric.thickening_mem_nhdsSet K one_pos)) (fun y hy => h hf y hy)⟩

-- end internal

theorem continuous_roll (hf : HasCompactSupport f) (hc : Continuous f) :
    Continuous (roll f) := /-impl-/ by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨t, h⟩ := roll_ev (E := E) hf.isBounded (Bornology.isBounded_singleton (x := x))
  exact ContinuousAt.congr (by fun_prop) (h subset_closure rfl).symm

theorem contDiffAt_roll [NormedSpace ℝ E] {k : ℕ∞ω} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : F} {y : F → X d} {f : F → X d → E}
    (hs : Bornology.IsBounded s) (hf : ∀ᶠ z in 𝓝 x, Function.support (f z) ⊆ s)
    (hy : ContinuousAt y x) (h : ∀ i, ContDiffAt ℝ k (fun z => f z (y z + step i)) x) :
    ContDiffAt ℝ k (fun z => roll (f z) (y z)) x := /-impl-/ by
  obtain ⟨t, ht⟩ := roll_local_finset (E := E) hs (t := Metric.ball (y x) 1) Metric.isBounded_ball
  refine (ContDiffAt.sum (fun i (_ : i ∈ t) => h i)).congr_of_eventuallyEq ?_
  filter_upwards [hf, hy.eventually (Metric.ball_mem_nhds _ one_pos)] with z hz hz' using ht hz _ hz'

theorem contDiff_roll [NormedSpace ℝ E] (hf : HasCompactSupport f) {k : ℕ∞ω} (hc : ContDiff ℝ k f) :
    ContDiff ℝ k (roll f) := /-impl-/
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_roll hf.isBounded
    (.of_forall fun _ => subset_closure) (continuousAt_id' _) (by intro; fun_prop)

end

/-- Fourier coefficients of a periodization by sampling the transform. -/
theorem fc_roll {f : X d → ℂ} (hf : Integrable f) (k : Z d) :
    fc (roll f) k = cvol d • ft f (lat k) := /-impl-/ by
  have hp : Per (wave (-lat k)) := by rw [← lat_neg]; exact per_wave _
  have hi := hf.bdd_mul (continuous_wave_right (-lat k)).aestronglyMeasurable
    (show ∀ᵐ x ∂volume, ‖wave (-lat k) x‖ ≤ 1 by simp)
  simpa [hp.mul_roll, fc, ft] using integral_roll hi

theorem test_roll {f : X d → ℂ} (hf : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) :
    Test (roll f) := /-impl-/
  ⟨per_roll f, contDiff_roll hf hc⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X d → E}

theorem pd_roll (hf : HasCompactSupport f) (hc : Differentiable ℝ f) (i : Fin d) :
    pd i (roll f) = roll (pd i f) := /-impl-/ by
  funext x
  obtain ⟨t, h⟩ := roll_ev (E := E) hf.isBounded (Bornology.isBounded_singleton (x := x))
  have hs : Function.support (pd i f) ⊆ tsupport f :=
    subset_closure.trans (tsupport_fderiv_apply_subset ℝ _)
  rw [pd_congr i (h subset_closure rfl), pd_sum, (h hs rfl).self_of_nhds]
  · exact Finset.sum_congr rfl fun k _ => CBd.pds_translate [i] f x (step k)
  · intro k _; fun_prop

theorem pds_roll (hf : HasCompactSupport f) (w : List (Fin d)) (hc : ContDiff ℝ w.length f) :
    pds w (roll f) = roll (pds w f) := /-impl-/ by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hd : Differentiable ℝ (pds w f) := by
      intro x
      have hx : CAt (i :: w).length f x := hc.contDiffAt
      exact (hx.pds (l := 1) w (by simp [add_comm])).diff1
    rw [pds_cons, ih (hc.of_le (by simp)), pd_roll (CBd.compact_pds hf w) hd, pds_cons]

/-- Loss depending only on a bound on the support. -/
theorem cBd_roll (d : ℕ) {s : Set (X d)} (hs : Bornology.IsBounded s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} {f : X d → E} {r : ℝ}, Function.support f ⊆ s →
      CBd k f r → CBd k (roll f) (C*r) := /-impl-/ by
  obtain ⟨t, h⟩ := roll_ev (E := E) hs (isBounded_cube d)
  refine ⟨t.card+1, by positivity, fun {k f r} hf hb => ?_⟩
  have hc : HasCompactSupport f := (hs.subset hf).isCompact_closure
  refine ⟨contDiff_roll hc hb.reg, fun w hw x => ?_⟩
  obtain ⟨l, hl⟩ := (existsUnique_cube x).exists
  rw [← ((per_roll f).pds w) x l, pds_congr w (h hf hl)]
  refine ((CBd.sum t (fun n _ => hb.translate (step n))).bound w hw _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb.nonneg

end

/-! ### Cutoffs -/

variable {s t : Set (X d)}

-- begin internal

/-- Select a compact lift inside the prescribed region, still covering in its interior. -/
private theorem compact_lift (hs : Per (· ∈ s)) (hc : IsClosed s) (h : s ⊆ cell t) :
    ∃ K, IsCompact K ∧ K ⊆ interior t ∧ s ⊆ cell K := by
  let ι := {K // IsCompact K ∧ K ⊆ interior t}
  have hcov : s ⊆ ⋃ i : ι, cell i.val := by
    intro x hx
    obtain ⟨k, hk⟩ := h hx
    obtain ⟨K, hK, hxK, hKt⟩ := exists_compact_subset isOpen_interior hk
    exact Set.mem_iUnion.mpr ⟨⟨K, hK, hKt⟩, k, hxK⟩
  obtain ⟨p, hp⟩ := hs.finite_cover hc _ (fun _ => isOpen_cell _) (fun _ => per_cell _) hcov
  exact ⟨⋃ i ∈ p, i.val, p.isCompact_biUnion (fun i _ => i.property.1),
    Set.iUnion₂_subset (fun i _ => i.property.2),
    hp.trans (Set.iUnion₂_subset (fun i hi => cell_mono (Set.subset_biUnion_of_mem hi)))⟩

-- end internal

/-- Construct a cutoff that periodizes to one on a prescribed region.
First take a nonnegative bump whose roll is at least one there, then normalize by
that periodic sum (regularized away from the region to avoid division by zero). -/
theorem exists_roll_cutoff (hs : Per (· ∈ s)) (hc : IsClosed s) (h : s ⊆ cell t) :
    ∃ f : X d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ interior t ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x ∈ s, roll f x = 1) ∧ (∀ x, roll f x ≤ 1) := /-impl-/ by
  obtain ⟨K, hk, hkt, hl⟩ := compact_lift hs hc h
  obtain ⟨f, cf, kc, hft, he, rf⟩ := cutoff_compact hk isOpen_interior hkt
  have nn x := (rf x).1
  let B x := Fillet.ramp 1 (roll f x)
  have hb : Per B := (per_roll f).comp _
  have cb : ContDiff ℝ ∞ B := (Fillet.ramp_smooth 1).comp (contDiff_roll kc cf)
  have bp x : 0 < B x := by
    refine lt_of_le_of_ne (Fillet.ramp_nonneg one_pos _) (Ne.symm fun h => ?_)
    have hp := neg_one_lt_zero.trans_le (roll_nonneg nn x)
    exact hp.not_ge ((Fillet.ramp_eq_zero one_pos).mp h)
  let g x := f x * (B x)⁻¹
  have roll_g x : roll g x = roll f x / B x := by
    simp [g, roll, hb _, tsum_mul_right, div_eq_mul_inv]
  refine ⟨g, cf.mul (cb.inv (fun x => (bp x).ne')), kc.mul_right,
    tsupport_mul_subset_left.trans hft,
    fun x => mul_nonneg (nn x) (inv_nonneg.mpr (bp x).le), ?_, ?_⟩
  · intro x hx
    rw [roll_g, div_eq_one_iff_eq (bp x).ne']
    apply Eq.symm
    apply (Fillet.ramp_eq_self one_pos).mpr
    obtain ⟨k, hk⟩ := hl hx
    rw [← (he _ (interior_subset hk)).self_of_nhds]
    exact (summable_of_hasFiniteSupport (finite_roll kc x)).le_tsum k (fun _ _ => nn _)
  · intro x
    rw [roll_g]
    exact (div_le_one (bp x)).mpr (Fillet.le_ramp one_pos _)

theorem exists_roll_one_ball (d : ℕ) {r : ℝ} (hr : π < r) :
    ∃ f : X d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.ball 0 r ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, roll f x = 1 := /-impl-/ by
  have h : Set.univ ⊆ cell (Metric.ball (0 : X d) r) := by
    rw [cell, Metric.isOpen_ball.interior_eq, ← orbit_cube]
    exact orbit_mono ((cube_subset_ball _).trans (Metric.closedBall_subset_ball hr))
  obtain ⟨f, cf, kf, hf, nn, he, -⟩ := exists_roll_cutoff (per_const True) isClosed_univ h
  exact ⟨f, cf, kf, hf.trans interior_subset, nn, fun x => he x trivial⟩

theorem exists_per_cutoff (hs : Per (· ∈ s)) (hc : IsClosed s)
    (ht : Per (· ∈ t)) (ho : IsOpen t) (h : s ⊆ t) :
    ∃ f : X d → ℝ, Per f ∧ ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧
      tsupport f ⊆ t ∧ (∀ x ∈ s, f x = 1) := /-impl-/ by
  obtain ⟨f, cf, kf, hf, nn, he, hb⟩ := exists_roll_cutoff hs hc (t := t)
    (by rwa [ht.cell_eq ho])
  exact ⟨roll f, per_roll _, contDiff_roll kf cf, fun x => ⟨roll_nonneg nn x, hb x⟩,
    (tsupport_roll kf).trans (orbit_subset ht (hf.trans interior_subset)), he⟩

theorem exists_test_cutoff (hs : Per (· ∈ s)) (hc : IsClosed s) (h : s ⊆ cell t) :
    ∃ f, Test f ∧ tsupport f ⊆ cell t ∧ (∀ x ∈ s, f x = 1) := /-impl-/ by
  obtain ⟨f, hp, hr, _, hsup, he⟩ := exists_per_cutoff hs hc (per_cell t) (isOpen_cell t) h
  exact ⟨fun x => Complex.ofReal (f x), ⟨hp.comp _, Complex.ofRealCLM.contDiff.comp hr⟩,
    (tsupport_comp_subset Complex.ofReal_zero f).trans hsup, fun x hx => by simp [he x hx]⟩

theorem exists_test_one {x : X d} (hx : x ∈ cell s) :
    ∃ f, Test f ∧ tsupport f ⊆ cell s ∧ (∀ᶠ y in 𝓝 x, f y = 1) := /-impl-/ by
  obtain ⟨u, hc, hu, hsub⟩ := exists_compact_subset (isOpen_cell s) hx
  obtain ⟨f, hf, hs, he⟩ := exists_test_cutoff (per_orbit u) (isClosed_orbit hc)
    (orbit_subset (per_cell s) hsub)
  exact ⟨f, hf, hs, mem_of_superset (mem_interior_iff_mem_nhds.mp hu)
    (fun y hy => he y (subset_orbit _ hy))⟩

/-- Lift a torus test, preserving support constraints. -/
theorem Test.exists_roll {f : X d → ℂ} (hf : Test f) (h : tsupport f ⊆ cell s) :
    ∃ g, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ interior s ∧ roll g = f := /-impl-/ by
  obtain ⟨φ, cφ, kφ, hφ, -, he, -⟩ := exists_roll_cutoff hf.1.tsupport (isClosed_tsupport f) h
  refine ⟨fun x => f x * φ x, hf.2.mul ?_, (kφ.comp_left Complex.ofReal_zero).mul_left,
    tsupport_mul_subset_right.trans ((tsupport_comp_subset Complex.ofReal_zero φ).trans hφ), ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp cφ
  rw [hf.1.mul_roll]
  funext x
  have eq : roll (fun x => Complex.ofReal (φ x)) x = ↑(roll φ x) := by
    simp [roll, Complex.ofReal_tsum]
  rw [eq]
  by_cases hx : f x = 0
  · rw [hx, zero_mul]
  · rw [he x (subset_closure hx), Complex.ofReal_one, mul_one]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
