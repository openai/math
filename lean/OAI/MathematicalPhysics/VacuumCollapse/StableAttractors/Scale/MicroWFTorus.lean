module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRadTorus
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.SobFourierRegT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import Mathlib.MeasureTheory.Integral.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import Mathlib.MeasureTheory.Group.Integral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Periodic compatibility of power wavefront tests

`Spec.hit` and `Hit.spec` relate hits to non-negligible periodic Fourier
coefficients for a regular scalar field on `(-π,π]^d` with sides identified.
Take **all** spatial centers of hits; the resulting frequency set is the
thickening (frequency tolerances up to subpowers) of the non-negligible modes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Accelerate FastAdditive

open Torus

open scoped Dominance

variable {K : Scale} {d : ℕ} {N x ξ : ℋ (X d)}

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℋ (X d → V)}

theorem RegT.fieldOK (h : K.RegT u) : K.FieldOK u := /-impl-/
  fun x => ⟨h.uc x, fun w => h.modt w x⟩

theorem FieldOK.regT (h : K.FieldOK u) (hp : Ev (Per u)) : K.RegT u := /-impl-/
  ⟨hp, fun x => (h x).uc, fun w x => (h x).modt w⟩

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {f : ℋ (X d → ℂ)} {u : ℋ (X d → V)} {k : ℋ (Z d)}

-- begin internal

private theorem aperture_shift {χ : ℋ (X d → ℂ)} (h : K.Aperture N x χ)
    (c : ℋ (X d)) : K.Aperture N (x + c) (fun y => χ (y - c)) := by
  constructor
  · intro y
    exact (h.sym _).comp (.sub .id (.const c))
  · intro y hy
    simpa only [sub_add_cancel] using (h.near hy).add (.refl c)

-- end internal

-- Keep assumptions consistent across Hit APIs.

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem Hit.step (h : K.Hit N u x ξ) (r : K.Res N) (hu : K.RegT u) (l : ℋ (Z d)) :
    K.Hit N u (x + step l) ξ := /-impl-/ by
  obtain ⟨b, χ, ha, ht⟩ := h
  refine ⟨b, _, aperture_shift ha _, ?_⟩
  refine .of_norm (ht.norm.congr ?_)
  evt [hu.per] with hu
  unfold Axes.ft
  conv_rhs =>
    rw [← integral_add_right_eq_self _ (Torus.step l)]
    enter [1, 2, y]
    dsimp only
    rw [add_sub_cancel_right, hu y l, Axes.wave_add, mul_comm, mul_smul]
  rw [integral_smul, norm_smul, Axes.norm_wave, one_mul]

-- begin internal

private theorem hit_equiv {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] (r : K.Res N) (hu : K.HitTame N u x) (e : V ≃L[ℂ] W) :
    K.Hit N u x ξ ↔ K.Hit N (e ∘ u) x ξ := by
  constructor
  · intro h
    refine Hit.of_map (a := e.symm.toContinuousLinearMap) ?_ r
      (hu.post e.toContinuousLinearMap) (by dominance only)
    simpa [Function.comp_def] using h
  · intro h
    exact Hit.of_map (a := e.toContinuousLinearMap) h r hu (by dominance only)

-- end internal

theorem hit_euclidean_iff {α : Type} [Fintype α] {u : ℋ (X d → EuclideanSpace ℂ α)}
    (r : K.Res N) (hu : K.HitTame N u x) :
    K.Hit N u x ξ ↔ ∃ i, K.Hit N (fun z => u z i) x ξ := /-impl-/ by
  let e := EuclideanSpace.equiv α ℂ
  exact (hit_equiv r hu e).trans (hit_pi_iff r (hu.post e.toContinuousLinearMap))

-- begin internal

private theorem wave_pi (ξ x : X d) : Axes.wave ξ x = wave ξ x := by
  simp [Axes.wave, wave, Axes.dot_pi]

-- Averaging translated aperture tests recovers a periodic Fourier mode.

private theorem aperture_avg {χ f : X d → ℂ} (hp : Per f) (hf : Continuous f)
    (hi : Integrable χ) (k : Z d) :
    (∫ c, Axes.test (fun y => χ (y - c)) f (lat k) ∂μ d) =
      (∫ y, χ y) * fc f k := by
  let g := fun y => wave (-lat k) y * f y
  have gp : Per g := by simpa only [lat_neg] using (per_wave (-k)).mul hp
  have gc : Continuous g := (continuous_wave continuous_const continuous_id').mul hf
  obtain ⟨C, _, hC⟩ := gp.bounded gc
  have hh : Integrable (fun p => χ p.2 * g (p.1 + p.2)) ((μ d).prod volume) :=
    (hi.comp_snd _).mul_bdd ((gc.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ => hC _)
  have E (c) : Axes.test (fun y => χ (y - c)) f (lat k) = ∫ y, χ y * g (c + y) := by
    rw [Axes.test, Axes.ft, ← integral_add_left_eq_self _ c]
    congr 1; ext y
    simp [g, wave_pi, mul_left_comm]
  simp_rw [E]
  rw [integral_integral_swap hh]
  simp_rw [integral_const_mul, gp.integral_add, integral_mul_const]
  rfl

-- end internal

/-- A nonnegligible periodic Fourier mode gives, at any resolution,
a power wavefront test at some position. -/
theorem Spec.hit (h : K.Spec f k) (r : K.Res N) (hf : K.RegT f) :
    ∃ x : ℋ (X d), Ev (x ∈ cube d) ∧ K.Hit N f x (lat k) := /-impl-/ by
  -- Choose an aperture at zero with significant integral.
  have ht : K.HitTame N (fun _ : X d => (1 : ℂ)) 0 :=
    fun _ _ => .of_sym (.fixed _) r.mod (by dominance only)
  obtain ⟨ξ, hξ⟩ := hit_of_val r ht (by dominance only)
  have hz := hξ.freq r r (fun i => by dominance only) 0
    (fun _ _ => by simp only [Real.rpow_zero]; exact .fixed _)
  obtain ⟨b, χ, hχ, ht⟩ := hξ.move r (.refl _) hz
  have hi : K.Lo b (∫ y, χ y) := by simpa [Axes.ft, Axes.zero_wave] using ht
  obtain ⟨p, hp⟩ := not_negl_iff.mp h
  have ha : K.Lo (b + p) (∫ c, Axes.test (fun y => χ (y - c)) f (lat k) ∂μ d) := by
    refine (hi.mul hp).congr ?_
    evt [hf.per, hf.contDiff 0, (hχ.field r).integrable_ev (hχ.suppMod r)] with hp hf hi
    exact (aperture_avg hp hf.continuous hi k).symm
  obtain ⟨c, _, hc⟩ := ha.extract_set Set.univ (by evt []; simp)
    (fun _ _ => by evt []; trivial) (p := 0) (by dominance only)
  have hh : K.Hit N f c (lat k) :=
    ⟨_, _, by simpa only [zero_add] using aperture_shift hχ c, hc⟩
  obtain ⟨l, hl⟩ : ∃ l : ℋ (Z d), Ev (c + step l ∈ cube d) :=
    Ev.exists_iff.mp (Ev.all (existsUnique_cube _).exists)
  exact ⟨_, hl, hh.step r hf l⟩

-- begin internal
-- Insert a periodic Fourier series in the wavefront test.

private theorem test_syn {a : Z d → ℂ} {χ : X d → ℂ} (ha : Summable a)
    (hi : Integrable χ) (ξ : X d) :
    Axes.test χ (syn a) ξ =
      ∫ k, Axes.ft χ (ξ - lat k) * a k ∂Measure.count := by
  have E (x) : syn a x = (1 : ℝ) • ∫ k, Axes.wave (lat k) x • a k ∂Measure.count := by
    simp only [syn, one_smul, wave_pi, smul_eq_mul]
    rw [integral_count_eq]
    rw [integrable_count_iff]
    simpa [norm_mul, norm_wave] using ha.norm
  simpa only [one_smul] using!
    Axes.ft_product_of_synthesis (ContinuousLinearMap.mul ℂ ℂ).flip
      continuous_of_discreteTopology.aestronglyMeasurable
      (integrable_count_iff.mpr ha.norm) hi E ξ

-- end internal

/-- A wavefront test of a regular periodic field comes from
a nonnegligible Fourier mode nearby (within frequency tolerance). -/
theorem Hit.spec (h : K.Hit N f x ξ) (r : K.Res N) (hf : K.RegT f) :
    ∃ k : ℋ (Z d), K.Spec f k ∧ K.FNear N ξ (lat k) := /-impl-/ by
  obtain ⟨b, χ, ha, ht⟩ := h
  have ht : K.Lo b (∫ k, Axes.ft χ (ξ - lat k) * fc f k ∂Measure.count) := by
    refine ht.congr ?_
    evt [hf.syn_fc, (ha.field r).integrable_ev (ha.suppMod r)] with hf hi
    rw [← test_syn hf.1 hi, hf.2]
    rfl
  let s := (d : ℝ) + 1
  have hw := summable_wt (s := -s) (d := d) (by simp [s])
  obtain ⟨k, _, hl⟩ := ht.extract_density (fun k => wt k ^ (-s))
    (by evt []; exact ⟨integrable_count_iff.mpr hw.norm, fun k => Real.rpow_nonneg (wt_pos k).le _⟩)
    (p := 0) (by dominance only)
  obtain ⟨p, hp⟩ := r.extract_vol
  obtain ⟨hb, hn⟩ := ha.ft_info r hp (ξ - lat k)
  have hw : Ev (0 < wt k) := by evt []; exact wt_pos k
  refine ⟨k, fun h => ?_, ?_⟩
  · dominance only [hf.negl_wt_fc s h, hw, hb, hl]
  · have := hn (by dominance only [hf.modt_wt_fc s k, hw, hl])
    simpa only [sub_add_cancel, zero_add] using this.add (.refl (lat k))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
