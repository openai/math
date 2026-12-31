module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierDist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

-- internal

/-!
# Restriction to open sets

`EqIn u v s`: the periodic distributions agree on the interior of `s`.
Here: the link with compactly supported tests, a.e. equality for L¹, and
operations respecting local equality.

See also `Sob.Int.Representation` (local L² representatives and weak derivatives)
and `Sob.Products.Mul` (locality of Sobolev products).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

variable {d : ℕ} {u u' v v' : D d} {f g : X d → ℂ} {s t : Set (X d)}

namespace EqIn

theorem refl (u : D d) (s : Set (X d)) : EqIn u u s := /-impl-/
  fun _ _ _ => rfl

theorem symm (h : EqIn u v s) : EqIn v u s := /-impl-/
  fun f hf hs => (h f hf hs).symm

theorem trans (h : EqIn u v s) (h' : EqIn v u' s) : EqIn u u' s := /-impl-/
  fun f hf hs => (h f hf hs).trans (h' f hf hs)

theorem mono_cell (h : EqIn u v t) (hst : cell s ⊆ cell t) : EqIn u v s := /-impl-/
  fun f hf hs => h f hf (hs.trans hst)

theorem mono (h : EqIn u v t) (hst : s ⊆ t) : EqIn u v s := /-impl-/
  h.mono_cell (cell_mono hst)

theorem neg (h : EqIn u v s) : EqIn (-u) (-v) s := /-impl-/ by
  intro f hf hs; rw [neg_pair, neg_pair, h f hf hs]

theorem smul {R : Type*} [NormedField R] [NormedAlgebra R ℂ] (h : EqIn u v s) (c : R) :
    EqIn (c • u) (c • v) s := /-impl-/ by
  intro f hf hs; rw [smul_pair, smul_pair, h f hf hs]

theorem add (h : EqIn u v s) (h' : EqIn u' v' s)
    (hu : Slow u) (hv : Slow v) (hu' : Slow u') (hv' : Slow v') :
    EqIn (u+u') (v+v') s := /-impl-/ by
  intro f hf hs
  rw [add_pair (hu.compat hf.fast) (hu'.compat hf.fast),
    add_pair (hv.compat hf.fast) (hv'.compat hf.fast), h f hf hs, h' f hf hs]

theorem sub (h : EqIn u v s) (h' : EqIn u' v' s)
    (hu : Slow u) (hv : Slow v) (hu' : Slow u') (hv' : Slow v') :
    EqIn (u-u') (v-v') s := /-impl-/ by
  simpa [sub_eq_add_neg] using h.add h'.neg hu hv hu'.neg hv'.neg

theorem sum {ι : Type*} (t : Finset ι) {u v : ι → D d} (h : ∀ i ∈ t, EqIn (u i) (v i) s)
    (hu : ∀ i ∈ t, Slow (u i)) (hv : ∀ i ∈ t, Slow (v i)) :
    EqIn (∑ i ∈ t, u i) (∑ i ∈ t, v i) s := /-impl-/ by
  intro f hf hs
  rw [sum_pair t (fun i hi => (hu i hi).compat hf.fast),
    sum_pair t (fun i hi => (hv i hi).compat hf.fast)]
  exact Finset.sum_congr rfl fun i hi => h i hi f hf hs

theorem dp (h : EqIn u v s) (i : Fin d) : EqIn (dp i u) (dp i v) s := /-impl-/ by
  intro f hf hs
  have hs' : tsupport (pd i f) ⊆ tsupport f := tsupport_fderiv_apply_subset ℝ _
  rw [pair_dp, pair_dp, ← hf.fc_pd, h _ (hf.pd i) (hs'.trans hs)]

theorem dps (h : EqIn u v s) (w : List (Fin d)) : EqIn (dps w u) (dps w v) s := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih.dp i

theorem conjD (h : EqIn u v s) : EqIn (conjD u) (conjD v) s := /-impl-/ by
  intro f hf hs
  have hs' : tsupport (fun x => conj (f x)) ⊆ tsupport f :=
    tsupport_comp_subset (map_zero _) f
  simpa [conj_pair, fc_conj] using congrArg (starRingEnd ℂ) (h _ hf.conjugate (hs'.trans hs))

theorem transD (h : EqIn u v s) (a : X d) :
    EqIn (transD a u) (transD a v) {x | x+a ∈ s} := /-impl-/ by
  intro f hf hs
  rw [pair_transD, pair_transD, ← fc_translate hf.per]
  refine h _ (hf.translate _) (fun x hx => ?_)
  obtain ⟨k, hk⟩ := hs (tsupport_comp_subset_preimage f (continuous_id.add continuous_const) hx)
  change x+-a+step k ∈ interior (Homeomorph.addRight a ⁻¹' _) at hk
  rw [← Homeomorph.preimage_interior] at hk
  change x+-a+step k+a ∈ interior s at hk
  exact ⟨k, by rwa [add_right_comm, neg_add_cancel_right] at hk⟩

theorem pair_fast (h : EqIn u v s) (hw : Fast u') (hs : tsupport (syn u') ⊆ cell s) :
    pair u u' = pair v u' := /-impl-/ by
  simpa [hw.fc_syn] using h _ hw.test hs

end EqIn

@[simp]
theorem eqIn_univ : EqIn u v Set.univ ↔ u = v := /-impl-/ by
  refine ⟨fun h => ?_, by rintro rfl; exact .refl _ _⟩
  funext k
  simpa [fc_wave, pair_single] using h _ (test_wave (-k)) (by simp)

@[simp]
theorem eqIn_empty (u v : D d) : EqIn u v ∅ := /-impl-/ by
  intro f _ hs
  have he : f = fun _ => 0 := by
    funext x; by_contra hx
    simpa using hs (subset_tsupport f hx)
  simp [he]

@[simp]
theorem eqIn_cell : EqIn u v (cell s) ↔ EqIn u v s := /-impl-/ by
  simp [EqIn]

@[simp]
theorem eqIn_interior : EqIn u v (interior s) ↔ EqIn u v s := /-impl-/ by
  simp [EqIn]

theorem eqIn_sub_zero (hu : Slow u) (hv : Slow v) :
    EqIn (u-v) 0 s ↔ EqIn u v s := /-impl-/ by
  unfold EqIn
  apply forall₃_congr; intro f hf _
  rw [sub_pair (hu.compat hf.fast) (hv.compat hf.fast), zero_pair, sub_eq_zero]

/-- Equivalently, test on periodizations of Euclidean tests supported in the region. -/
theorem eqIn_iff_roll : EqIn u v s ↔
    ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ interior s →
      pair u (fc (roll f)) = pair v (fc (roll f)) := /-impl-/ by
  constructor
  · exact fun h f hf hc hs => h _ (test_roll hc hf) ((tsupport_roll hc).trans (orbit_mono hs))
  · intro h f hf hs
    obtain ⟨g, hg, hc, hs', rfl⟩ := hf.exists_roll hs
    exact h g hg hc hs'

/-- Local equality gives global equality after multiplying by a cutoff. -/
theorem EqIn.cutoff (h : EqIn u v s) (hu : Slow u) (hv : Slow v)
    (hf : Test f) (hs : tsupport f ⊆ cell s) :
    mulD u (fc f) = mulD v (fc f) := /-impl-/ by
  rw [← eqIn_univ]; intro g hg _
  rw [pair_mulD_test hu hf hg, pair_mulD_test hv hf hg]
  exact h _ (hf.mul hg) (tsupport_mul_subset_left.trans hs)

theorem eqIn_iff_cutoff (hu : Slow u) (hv : Slow v) :
    EqIn u v s ↔
      ∀ f, Test f → tsupport f ⊆ cell s → mulD u (fc f) = mulD v (fc f) := /-impl-/ by
  refine ⟨fun h _ => h.cutoff hu hv, fun h f hf hs => ?_⟩
  rw [← mulD_apply_zero, ← mulD_apply_zero, h f hf hs]

-- begin internal

private lemma mul_test_local (pf : Per f) (pg : Per g) (h : Set.EqOn f g (interior s))
    {φ : X d → ℂ} (hφ : tsupport φ ⊆ cell s) :
    (fun x => f x * φ x) = fun x => g x * φ x := by
  funext x
  by_cases hx : φ x = 0
  · simp [hx]
  · obtain ⟨k, hk⟩ := hφ (subset_tsupport φ hx)
    rw [← pf x k, h hk, pg]

-- end internal

theorem eqIn_mulD_one (hu : Slow u) (hf : Test f) (h : ∀ x ∈ interior s, f x = 1) :
    EqIn (mulD u (fc f)) u s := /-impl-/ by
  intro φ hφ hs
  rw [pair_mulD_test hu hf hφ,
    mul_test_local hf.per (per_const 1) (fun x => h x) hs]; simp

theorem eqIn_mulD_zero (hu : Slow u) (hf : Test f) (h : ∀ x ∈ interior s, f x = 0) :
    EqIn (mulD u (fc f)) 0 s := /-impl-/ by
  intro φ hφ hs
  rw [pair_mulD_test hu hf hφ,
    mul_test_local hf.per (per_const 0) (fun x => h x) hs]; simp

/-! ### Link with L¹ functions -/

theorem pair_fc_roll (pf : Per f) (hf : Integrable f (μ d))
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    pair (fc f) (fc (roll g)) = cvol d • ∫ x, f x * g x := /-impl-/ by
  rw [pair_fc_test hf (test_roll hc hg), ← pf.mul_roll, integral_roll]
  exact (pf.locallyIntegrable hf).integrable_smul_right_of_hasCompactSupport hg.continuous hc

/-- For L¹ periodic functions, equality of distributions on the interior
amounts to a.e. equality there (on the Euclidean cover). -/
theorem eqIn_fc_per_iff (pf : Per f) (hf : Integrable f (μ d))
    (pg : Per g) (hg : Integrable g (μ d)) :
    EqIn (fc f) (fc g) s ↔ ∀ᵐ x ∂volume, x ∈ interior s → f x = g x := /-impl-/ by
  constructor
  · rw [← eqIn_sub_zero (slow_fc f) (slow_fc g), ← fc_sub hf hg, eqIn_iff_roll]
    intro h
    suffices ∀ᵐ x ∂volume, x ∈ interior s → f x - g x = 0 by simpa [sub_eq_zero]
    refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((pf.sub pg).locallyIntegrable (hf.sub hg)).locallyIntegrableOn _) ?_
    intro φ hφ hc hs
    have hφ' : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    have hc' := hc.comp_left Complex.ofReal_zero
    have hh := h _ hφ' hc' ((tsupport_comp_subset Complex.ofReal_zero _).trans hs)
    rw [zero_pair, pair_fc_roll (pf.sub pg) (hf.sub hg) hφ' hc', smul_eq_zero] at hh
    simpa [mul_comm] using hh.resolve_left (cvol_pos d).ne'
  · intro h
    rw [eqIn_iff_roll]
    intro φ hφ hc hs
    rw [pair_fc_roll pf hf hφ hc, pair_fc_roll pg hg hφ hc]
    congr 1; apply integral_congr_ae
    filter_upwards [h] with x hx
    by_cases h0 : φ x = 0
    · simp [h0]
    · rw [hx (hs (subset_tsupport _ h0))]

/-- If using representatives only defined meaningfully on the fundamental cube. -/
theorem eqIn_fc_iff (hf : Integrable f (μ d)) (hg : Integrable g (μ d)) :
    EqIn (fc f) (fc g) s ↔ ∀ᵐ x ∂μ d, x ∈ cell s → f x = g x := /-impl-/ by
  obtain ⟨f', pf, hef⟩ := exists_per f
  obtain ⟨g', pg, heg⟩ := exists_per g
  have hf' : f =ᵐ[μ d] f' := (ae_cube d).mono (fun _ hx => hef.symm hx)
  have hg' : g =ᵐ[μ d] g' := (ae_cube d).mono (fun _ hx => heg.symm hx)
  have hp : Per (fun x => x ∈ cell s → f' x = g' x) :=
    (per_cell s).map₂ (pf.map₂ pg Eq) (fun p q => p → q)
  rw [fc_congr hf', fc_congr hg', ← eqIn_cell,
    eqIn_fc_per_iff pf (hf.congr hf') pg (hg.congr hg'), (isOpen_cell s).interior_eq, ← hp.ae_iff]
  apply eventually_congr
  filter_upwards [hf', hg'] with x hx hx'
  rw [hx, hx']

/-- L¹ Fourier uniqueness. -/
theorem fc_eq_iff (hf : Integrable f (μ d)) (hg : Integrable g (μ d)) :
    fc f = fc g ↔ f =ᵐ[μ d] g := /-impl-/ by
  simpa [EventuallyEq] using eqIn_fc_iff (s := Set.univ) hf hg

theorem eqIn_fc_cont_iff (pf : Per f) (hf : Continuous f)
    (pg : Per g) (hg : Continuous g) :
    EqIn (fc f) (fc g) s ↔ Set.EqOn f g (interior s) := /-impl-/ by
  rw [eqIn_fc_per_iff pf (integrable_μ hf) pg (integrable_μ hg)]
  exact ⟨fun h => Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' isOpen_interior.measurableSet).mpr h) isOpen_interior
    hf.continuousOn hg.continuousOn, fun h => .of_forall fun _ hx => h hx⟩

theorem eqIn_fc_pi_iff {ι : Type*} {f g : X d → ι → ℂ}
    (pf : Per f) (hf : Continuous f) (pg : Per g) (hg : Continuous g) :
    (∀ i, EqIn (fc (fun x => f x i)) (fc (fun x => g x i)) s) ↔ Set.EqOn f g (interior s) := /-impl-/ by
  rw [forall_congr' fun i =>
    eqIn_fc_cont_iff
      (fun x k => congrFun (pf x k) i) (continuous_pi_iff.mp hf i)
      (fun x k => congrFun (pg x k) i) (continuous_pi_iff.mp hg i)]
  exact ⟨fun h _ hx => funext fun i => h i hx, fun h i _ hx => congrFun (h hx) i⟩

theorem eqIn_fcr_pi_iff {ι : Type*} {f g : X d → ι → ℝ}
    (pf : Per f) (hf : Continuous f) (pg : Per g) (hg : Continuous g) :
    (∀ i, EqIn (fcr (fun x => f x i)) (fcr (fun x => g x i)) s) ↔ Set.EqOn f g (interior s) := /-impl-/ by
  let c (v : ι → ℝ) (i) : ℂ := v i
  have hc : Continuous c := by unfold c; fun_prop
  refine (eqIn_fc_pi_iff (s := s) (pf.comp c) (hc.comp hf) (pg.comp c) (hc.comp hg)).trans ?_
  have hinj : Function.Injective c :=
    fun _ _ h => funext fun i => Complex.ofReal_injective (congrFun h i)
  exact ⟨fun h _ hx => hinj (h hx), fun h _ hx => congrArg c (h hx)⟩

theorem eqIn_syn_iff (hu : Summable u) (hv : Summable v) :
    EqIn u v s ↔ Set.EqOn (syn u) (syn v) (interior s) := /-impl-/ by
  simpa only [fc_syn hu, fc_syn hv] using (eqIn_fc_cont_iff (s := s)
    (per_syn _) (continuous_syn hu) (per_syn _) (continuous_syn hv))

/-! ### Convolution against smooth kernels -/

-- begin internal

private lemma test_pull (hf : Test f) (x : X d) : Test (fun y => f (x-y)) := by
  simp_rw [sub_eq_neg_add]
  exact (hf.translate x).reflect

-- end internal

theorem syn_mul_fc (u : D d) (hf : Per f) (x : X d) :
    syn (u * fc f) x = pair u (fc (fun y => f (x-y))) := /-impl-/ by
  simp_rw [sub_eq_neg_add]
  rw [fc_reflect (fun y => f (y+x)), fc_translate hf]
  simp [syn, pair, transD, mul_left_comm]

theorem syn_conv (hf : Integrable f (μ d)) (hg : Test g) (x : X d) :
    syn (fc f * fc g) x = ∫ y, f y * g (x-y) ∂μ d := /-impl-/ by
  rw [syn_mul_fc _ hg.per, pair_fc_test hf (test_pull hg x)]

theorem syn_conv_roll (pf : Per f) (hf : Integrable f (μ d))
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x : X d) :
    syn (fc f * fc (roll g)) x = cvol d • ∫ y, f (x-y) * g y := /-impl-/ by
  rw [mul_comm, syn_mul_fc _ pf, pair_comm]
  simp_rw [sub_eq_neg_add]
  exact pair_fc_roll (pf.translate x).reflect
    ((measurePreserving_neg_μ d).integrable_comp_of_integrable (pf.integrable_add hf x)) hg hc

theorem EqIn.conv_test (h : EqIn u v s) (hf : Test f) (x : X d)
    (hs : ∀ y ∈ tsupport f, x-y ∈ cell s) :
    syn (u * fc f) x = syn (v * fc f) x := /-impl-/ by
  rw [syn_mul_fc _ hf.per, syn_mul_fc _ hf.per]
  refine h _ (test_pull hf x) (fun y hy => ?_)
  simpa using hs (x-y) (tsupport_comp_subset_preimage f (continuous_const.sub continuous_id) hy)

theorem EqIn.conv_roll (h : EqIn u v s)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : X d)
    (hs : ∀ y ∈ tsupport f, x-y ∈ cell s) :
    syn (u * fc (roll f)) x = syn (v * fc (roll f)) x := /-impl-/ by
  refine h.conv_test (test_roll hc hf) x (fun y hy => ?_)
  obtain ⟨k, hk⟩ := tsupport_roll hc hy
  have := (per_cell s).mem (hs _ hk) k
  rwa [show x - (y + step k) + step k = x-y by abel] at this

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
