module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsEnergy.RestrictEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraMixed
public import OAI.GroupTheory.Langlands.FourierSpace

/-!
# Energy bound on labelled rectangles

Paper 1 `scalar:rectangle` with general exponential slope.
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate
open scoped NNReal ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands GroupTheory.Langlands

open TimeGroup

variable {G : Type*} [TopologicalSpace G]

/-- Labelled rectangular pulse, using the real part of a complex label. -/
def rectangle (r u : ℝ) (f : C(G, ℂ)) (z : TimeGroup G) : ℝ :=
  pulse r u z.1.toAdd * (f z.2).re

lemma support_rectangle {r u : ℝ} {f : C(G, ℂ)} {z : TimeGroup G}
    (hz : z ∈ support (rectangle r u f)) :
    z.1.toAdd ∈ Set.Icc 0 u := by
  by_contra hn
  exact hz <| by simp [rectangle, pulse, hn]

lemma rectangle_nonneg (r u : ℝ) {f : C(G, ℂ)} (hf : ∀ g, 0 ≤ (f g).re) :
    0 ≤ rectangle r u f := fun _ => mul_nonneg (pulse_nonneg ..) (hf _)

variable [CompactSpace G]

private lemma isCompact_interval (u : ℝ) :
    IsCompact {z : TimeGroup G | z.1.toAdd ∈ Set.Icc 0 u} := by
  change IsCompact {z : ℝ × G | z.1 ∈ Set.Icc 0 u}
  convert (isCompact_Icc (a := 0) (b := u)).prod (isCompact_univ (X := G)) using 1
  ext; simp

variable [MeasurableSpace G] [BorelSpace G] [T2Space G]

lemma isSignal_rectangle (r u : ℝ) (f : C(G, ℂ)) : IsSignal (rectangle r u f) where
  measurable := by unfold rectangle; fun_prop
  hasCompactSupport :=
    .of_support_subset_isCompact (isCompact_interval u) (fun _ => support_rectangle)
  bdd := by
    refine ⟨Real.exp (|r| * u) * ‖f‖, fun z => ?_⟩
    rw [rectangle, norm_mul]
    exact mul_le_mul (pulse_bound r u _)
      ((Complex.abs_re_le_norm _).trans (f.norm_coe_le_norm _)) (norm_nonneg _) (by positivity)

variable [Group G] [IsTopologicalGroup G]
  {E : (TimeGroup G → ℝ) → ℝ≥0∞} {u : ℝ}

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G] [Group G]
  [IsTopologicalGroup G] in
lemma HasEnergyCap.rectangle_one (hc : HasEnergyCap E) (hu : 0 < u) :
    E (rectangle (1/2) u 1) < ∞ := by
  convert hc u hu using 2
  ext z
  simp only [rectangle, pulse, ContinuousMap.one_apply, Complex.one_re, mul_one,
    one_div_mul_eq_div]

lemma IsEnergy.bound_rectangle_space (hE : IsEnergy E) (hc : HasEnergyCap E) (r : ℝ) (hu : 0 < u)
    (W : Submodule ℂ C(G, ℂ)) (hd : FiniteDimensional ℂ W)
    (hw : ∀ (f : W) (z : G), ∃ g : W, ∀ y, g.val y = f.val (y * z))
    {S : Set C(G, ℂ)} (hS : IsCompact S)
    (hmem : ∀ f ∈ S, f ∈ W) (hp : ∀ f ∈ S, ∀ x, 0 < (f x).re) :
    ∃ M : ℝ≥0, ∀ f ∈ S, E (rectangle r u f) ≤ M := by
  let T : W →ₗ[ℝ] C(TimeGroup G, ℝ) := {
    toFun := fun f => ⟨fun z => Real.exp (r * z.1.toAdd) * (f.val z.2).re, by fun_prop⟩
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp; ring }
  have : FiniteDimensional ℝ W := Module.Finite.trans ℂ _
  have hv (p : T.range) (z : TimeGroup G) : ∃ q : T.range, ∀ x, q.val x = p.val (x * z) := by
    obtain ⟨_, f, rfl⟩ := p
    obtain ⟨g, hg⟩ := hw f z.2
    refine ⟨Real.exp (r * z.1.toAdd) • T.rangeRestrict g, fun x => ?_⟩
    change Real.exp _ * (Real.exp (r * x.1.toAdd) * (g.val x.2).re) =
      Real.exp (r * (x.1.toAdd + z.1.toAdd)) * (f.val (x.2 * z.2)).re
    rw [hg, mul_add, Real.exp_add]; ring
  let := isCompact_iff_compactSpace.mp hS
  let F : S → T.range := fun f => T.rangeRestrict ⟨f.val, hmem f.val f.property⟩
  have hF : Continuous F :=
    T.rangeRestrict.continuous_of_finiteDimensional.comp (continuous_subtype_val.subtype_mk _)
  let K := {z : TimeGroup G | z.1.toAdd ∈ Set.Icc 0 u}
  let b : Profile G := ⟨_, isSignal_rectangle (1/2) u 1, rectangle_nonneg _ _ (by simp)⟩
  have hp' : ∀ p ∈ Set.range F, ∀ x ∈ K, 0 < p.val x := by
    rintro _ ⟨f, rfl⟩ x _
    exact mul_pos (Real.exp_pos _) (hp _ f.property x.2)
  have hb : ∀ x ∈ K, 1 ≤ b x := by
    intro x hx
    change x.1.toAdd ∈ Set.Icc 0 u at hx
    simp only [b, rectangle, pulse, Set.indicator_of_mem hx, ContinuousMap.one_apply,
      Complex.one_re, mul_one]
    exact Real.one_le_exp (mul_nonneg (by norm_num) hx.1)
  obtain ⟨C, hC⟩ := hE.exists_bound_indicator T.range (by infer_instance) hv _
    (isCompact_range hF) K (isCompact_interval u) ⟨1, le_rfl, hu.le⟩ hp' b
    (hc.rectangle_one hu) hb (fun _ => support_rectangle)
  refine ⟨C, fun f hf => ?_⟩
  have eq : rectangle r u f = K.indicator (F ⟨f, hf⟩).val := by
    ext z
    simp only [rectangle, pulse, K, Set.indicator_apply, Set.mem_ofPred_eq]
    split
    · rfl
    · rw [zero_mul]
  rw [eq]
  exact hC _ (Set.mem_range_self _)

lemma IsEnergy.exists_bound_rectangle (hE : IsEnergy E) (hc : HasEnergyCap E) (r : ℝ) (hu : 0 < u)
    {s : Set (UDual G)} (hs : s.Finite) {S : Set C(G, ℂ)} (hS : IsCompact S)
    (hmem : ∀ f ∈ S, f ∈ fourierSpace s) (hp : ∀ f ∈ S, ∀ x, 0 < (f x).re) :
    ∃ M : ℝ≥0, ∀ f ∈ S, E (rectangle r u f) ≤ M := by
  refine hE.bound_rectangle_space hc r hu (fourierSpace s)
    (finiteDimensional_fourierSpace hs) ?_ hS hmem hp
  intro f z
  exact ⟨⟨_, mul_right_mem_fourierSpace f.property z⟩, fun _ => rfl⟩

lemma IsEnergy.rectangle_lt_top (hE : IsEnergy E) (hc : HasEnergyCap E)
    (r : ℝ) (hu : 0 < u) {f : C(G, ℂ)} (hf : f ∈ trig G) (hp : ∀ x, 0 < (f x).re) :
    E (rectangle r u f) < ∞ := by
  obtain ⟨s, hs, hfs⟩ := exists_fourierSpace hf
  obtain ⟨_, h⟩ := hE.exists_bound_rectangle hc r hu hs (isCompact_singleton (x := f))
    (by simpa) (by simpa)
  exact lt_of_le_of_lt (h _ rfl) ENNReal.coe_lt_top

end OAI.NumberTheory.Langlands.ArithmeticIntersections
