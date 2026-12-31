module

public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# PSD across copies by duplication

Abstract scalar laws indexed by "labels", with pair laws for any two labels
(interpreted as different slots of shared noise). Closing under averaging
in fresh slots forces every self-pairing to be positive semidefinite; its
nulls also pair trivially with every other label. Used for the Gaussian step
of LAND.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

/-- Scalar labels and pair laws with a duplication axiom. -/
structure Pool (A : Type*) where
  law : A → Measure ℝ
  prob : ∀ a, IsProbabilityMeasure (law a)
  pair : A → A → Measure (ℝ × ℝ)
  map_fst : ∀ a b, (pair a b).map Prod.fst = law a
  map_swap : ∀ a b, (pair a b).map Prod.swap = pair b a
  /-- The average of two fresh copies (after applying an L² function)
  can be made an additional label d, compatibly with every third label b. -/
  duplicate (a : A) {f : ℝ → ℝ} (hf : Measurable f) (hf₂ : MemLp f 2 (law a)) :
    ∃ d : A, ∀ b, ∃ μ : Measure (ℝ × ℝ × ℝ),
      μ.map (fun z => (z.1, z.2.1)) = pair a a ∧
      μ.map (fun z => (z.1, z.2.2)) = pair a b ∧
      μ.map (fun z => (z.2.1, z.2.2)) = pair a b ∧
      μ.map (fun z => ((f z.1 + f z.2.1) / 2, z.2.2)) = pair d b

attribute [instance] Pool.prob

namespace Pool

variable {A : Type*} (P : Pool A)

theorem law_fst (a b) : HasLaw Prod.fst (P.law a) (P.pair a b) :=
  ⟨measurable_fst.aemeasurable, P.map_fst a b⟩

theorem law_swap (a b) : HasLaw Prod.swap (P.pair b a) (P.pair a b) :=
  ⟨measurable_swap.aemeasurable, P.map_swap a b⟩

theorem law_snd (a b) : HasLaw Prod.snd (P.law b) (P.pair a b) :=
  (P.law_fst b a).comp (P.law_swap a b)

instance (a b) : IsProbabilityMeasure (P.pair a b) :=
  (P.law_fst a b).isProbabilityMeasure_iff.mpr (P.prob _)

section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → Ω'}

theorem integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h : HasLaw X μ' μ) (f : Ω' → E) (hf : Measurable f := by fun_prop) :
    ∫ z, f (X z) ∂μ = ∫ z, f z ∂μ' :=
  h.integral_comp hf.aestronglyMeasurable

theorem memLp_iff (h : HasLaw X μ' μ) {f : Ω' → ℝ} {p} (hf : Measurable f) :
    MemLp f p μ' ↔ MemLp (fun z => f (X z)) p μ := by
  rw [← h.map_eq]
  exact memLp_map_measure_iff hf.aestronglyMeasurable h.aemeasurable

theorem integrable_prod {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => f z * g z) μ :=
  hf.integrable_mul hg

theorem quadratic {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : ℝ) :
    ∫ z, (c * f z + g z) ^ 2 ∂μ = c ^ 2 * (∫ z, f z ^ 2 ∂μ) +
      (∫ z, g z ^ 2 ∂μ) + 2 * c * (∫ z, f z * g z ∂μ) := by
  rw [← integral_const_mul (c ^ 2), ← integral_add (hf.integrable_sq.const_mul _) hg.integrable_sq,
    ← integral_const_mul (2 * c), ← integral_add _ ((integrable_prod hf hg).const_mul _)]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
  · exact (hf.integrable_sq.const_mul _).add hg.integrable_sq

end

/-- Scalar L² test on a label. -/
structure Test where
  a : A
  f : ℝ → ℝ
  meas : Measurable f
  lp : MemLp f 2 (P.law a)

namespace Test

attribute [local fun_prop] meas

variable {P} (x y : P.Test)

def energy : ℝ := ∫ z, x.f z ^ 2 ∂(P.law x.a)

def cross : ℝ := ∫ z, x.f z.1 * y.f z.2 ∂(P.pair x.a y.a)

theorem cross_swap : x.cross y = y.cross x := by
  unfold cross
  rw [← integral_eq (P.law_swap x.a y.a) (fun z => y.f z.1 * x.f z.2)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (h : HasLaw X (P.law x.a) μ) : MemLp (fun z => x.f (X z)) 2 μ :=
  (memLp_iff h x.meas).mp x.lp

theorem sq_add (c : ℝ) :
    ∫ z, (c * x.f z.1 + y.f z.2) ^ 2 ∂(P.pair x.a y.a) =
      c ^ 2 * x.energy + y.energy + 2 * c * x.cross y := by
  unfold energy cross
  rw [quadratic (x.mem (P.law_fst _ _)) (y.mem (P.law_snd _ _)),
    integral_eq (P.law_fst x.a y.a) (fun z => x.f z ^ 2),
    integral_eq (P.law_snd x.a y.a) (fun z => y.f z ^ 2)]

/-- Replace x by the averaged test on two copies. All pairings preserved,
energy brought halfway to the self-pairing. -/
private theorem average : ∃ z : P.Test,
    z.energy = (x.energy + x.cross x) / 2 ∧ ∀ y, z.cross y = x.cross y := by
  obtain ⟨d, hd⟩ := P.duplicate _ x.meas x.lp
  let avg (z : ℝ × ℝ) := (x.f z.1 + x.f z.2) / 2
  have havg : HasLaw avg (P.law d) (P.pair x.a x.a) := by
    obtain ⟨μ, h12, _, _, h⟩ := hd d
    refine ⟨by unfold avg; fun_prop, ?_⟩
    rw [← h12, Measure.map_map, ← P.map_fst d d, ← h, Measure.map_map]
    all_goals first | rfl | unfold avg; fun_prop | fun_prop
  have lp : MemLp id 2 (P.law d) := by
    apply (memLp_iff havg measurable_id).mpr
    simp only [id, avg, div_eq_inv_mul]
    exact ((x.mem (P.law_fst _ _)).add (x.mem (P.law_snd _ _))).const_mul _
  refine ⟨⟨d, id, measurable_id, lp⟩, ?_, fun y => ?_⟩
  · change ∫ z, z ^ 2 ∂(P.law d) = _
    rw [← integral_eq havg (fun z => z ^ 2)]
    simp_rw [avg, div_pow, integral_div]
    have h := x.sq_add x 1
    simp only [one_mul] at h
    rw [h]
    ring
  · obtain ⟨μ, -, h13, h23, h⟩ := hd y.a
    have h13' : HasLaw (fun z => (z.1, z.2.2)) (P.pair x.a y.a) μ := ⟨by fun_prop, h13⟩
    have h23' : HasLaw (fun z => (z.2.1, z.2.2)) (P.pair x.a y.a) μ := ⟨by fun_prop, h23⟩
    have h' : HasLaw (fun z => ((x.f z.1 + x.f z.2.1) / 2, z.2.2))
        (P.pair d y.a) μ := ⟨by fun_prop, h⟩
    change ∫ z, z.1 * y.f z.2 ∂(P.pair d y.a) = _
    rw [← integral_eq h' (fun z => z.1 * y.f z.2)]
    simp only [div_mul_eq_mul_div, add_mul, integral_div]
    rw [integral_add,
      integral_eq h13' (fun z => x.f z.1 * y.f z.2),
      integral_eq h23' (fun z => x.f z.1 * y.f z.2)]
    · unfold cross; ring
    · have hh := integrable_prod (x.mem ((P.law_fst _ _).comp h13')) (y.mem ((P.law_snd _ _).comp h13'))
      exact hh
    · have hh := integrable_prod (x.mem ((P.law_fst _ _).comp h23')) (y.mem ((P.law_snd _ _).comp h23'))
      exact hh

open Filter

private theorem closure (f : ℝ → ℝ) (cf : Continuous f)
    (h : ∀ z : P.Test, (∀ y, z.cross y = x.cross y) → 0 ≤ f z.energy) :
    0 ≤ f (x.cross x) := by
  have aux (n : ℕ) : ∃ z : P.Test,
      z.energy = x.cross x + (x.energy - x.cross x) * (1 / 2) ^ n ∧
      ∀ y, z.cross y = x.cross y := by
    induction n with
    | zero => exact ⟨x, by ring, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨z, hz, hz'⟩ := ih
      obtain ⟨w, hw, hw'⟩ := z.average
      refine ⟨w, ?_, fun y => (hw' y).trans (hz' y)⟩
      rw [hw, hz, hz', x.cross_swap z, hz']
      ring
  have lim : Tendsto (fun n : ℕ => x.cross x + (x.energy - x.cross x) * (1 / 2) ^ n)
      atTop (𝓝 (x.cross x)) := by
    simpa using tendsto_const_nhds (x := x.cross x) |>.add <|
      tendsto_const_nhds (x := x.energy - x.cross x) |>.mul <|
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  apply ge_of_tendsto (cf.continuousAt.tendsto.comp lim)
  filter_upwards with n
  obtain ⟨z, hz, hz'⟩ := aux n
  simpa [hz] using h z hz'

theorem nonneg : 0 ≤ x.cross x :=
  x.closure id continuous_id (fun _ _ => integral_nonneg fun _ => sq_nonneg _)

theorem null (h : x.cross x = 0) : x.cross y = 0 := by
  by_contra hxy
  let c := -(y.energy + 1) / (2 * x.cross y)
  have hc : 0 ≤ c ^ 2 * x.cross x + y.energy + 2 * c * x.cross y := by
    refine x.closure (fun e => c ^ 2 * e + y.energy + 2 * c * x.cross y) (by fun_prop) ?_
    intro z hz
    rw [← hz y, ← z.sq_add y c]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [h, show 2 * c * x.cross y = -(y.energy + 1) by unfold c; field_simp] at hc
  linarith

end Test
end Pool
end OAI.ArithmeticGeometry.Langlands.LAND
