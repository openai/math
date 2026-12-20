module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Defs

/-!
# Pleasant functions
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

namespace Pleasant

variable {X Y Z : Type*} [PseudoMetricSpace X] [Zero X]
  [PseudoMetricSpace Y] [Zero Y] [PseudoMetricSpace Z] [Zero Z]
  {f : X → Y}

theorem comp_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω] {g : Ω → X}
    (hf : Pleasant f) (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x ↦ f (g x)) := by
  borelize X
  have h : StronglyMeasurable (fun x : Set.range g ↦ f x) := by
    change StronglyMeasurable[inferInstance] _
    rw [@BorelSpace.measurable_eq (Set.range g) _ inferInstance _]
    exact hf.sm _ hg.isSeparable_range
  exact h.comp_measurable (hg.measurable.subtype_mk (h := fun x ↦ Set.mem_range_self x))

theorem stronglyMeasurable [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (hf : Pleasant f) :
    StronglyMeasurable f :=
  hf.comp_stronglyMeasurable continuous_id.stronglyMeasurable

theorem measurable [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] [BorelSpace Y]
    (hf : Pleasant f) : Measurable f :=
  hf.stronglyMeasurable.measurable

theorem integrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace X]
    {μ : Measure X} [Nice μ] {g : X → E} (hg : Pleasant g) :
    Integrable g μ := by
  have := Nice.borel μ
  have := Nice.sc μ
  obtain ⟨C,n,_,h⟩ := hg.growth
  exact ((Nice.moments n).const_mul C).mono' hg.stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x ↦ by simpa only [dist_zero_right] using h x))

theorem of_stronglyMeasurable [MeasurableSpace X] [BorelSpace X]
    (hf : StronglyMeasurable f) (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ x, dist (f x) 0 ≤ C * (1 + dist x 0) ^ n) : Pleasant f := by
  refine ⟨?_, C,n,hC,h⟩
  intro s _
  rw [← @BorelSpace.measurable_eq s _ inferInstance _]
  exact hf.comp_measurable continuous_subtype_val.measurable

theorem of_continuous (hf : Continuous f) (C : ℝ) (n : ℕ) (hC : 0 ≤ C)
    (h : ∀ x, dist (f x) 0 ≤ C * (1 + dist x 0) ^ n) : Pleasant f := by
  refine ⟨?_, C,n,hC,h⟩
  intro s hs
  borelize X
  change StronglyMeasurable[borel s] _
  rw [← @BorelSpace.measurable_eq s _ inferInstance _]
  have := hs.separableSpace
  exact (hf.comp continuous_subtype_val).stronglyMeasurable

theorem of_lipschitz {C : ℝ≥0} (hf : LipschitzWith C f) : Pleasant f :=
  of_continuous hf.continuous (C + dist (f 0) 0) 1 (by positivity) fun x ↦ by
    rw [pow_one, mul_add, mul_one, add_mul]
    linarith [dist_triangle (f x) (f 0) 0, hf.dist_le_mul x 0,
      NNReal.coe_nonneg C, mul_nonneg (dist_nonneg (x := f 0) (y := 0))
        (dist_nonneg (x := x) (y := 0))]

@[fun_prop] theorem const (y : Y) : Pleasant (fun _ : X ↦ y) :=
  of_lipschitz (LipschitzWith.const y)

@[fun_prop] theorem id : Pleasant (fun x : X ↦ x) :=
  of_lipschitz LipschitzWith.id

@[fun_prop] theorem comp {g : Y → Z} (hg : Pleasant g) (hf : Pleasant f) :
    Pleasant (fun x ↦ g (f x)) where
  sm s hs := by
    let : MeasurableSpace s := borel s
    exact hg.comp_stronglyMeasurable (hf.sm s hs)
  growth := by
    obtain ⟨C,m,hC,h⟩ := hf.growth
    obtain ⟨D,n,hD,h'⟩ := hg.growth
    refine ⟨D * (1+C)^n,m*n,by positivity,fun x ↦ (h' (f x)).trans ?_⟩
    rw [mul_assoc, pow_mul, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hD
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ (by simp)) (h x)

@[fun_prop] theorem prodMk {g : X → Z} (hf : Pleasant f) (hg : Pleasant g) :
    Pleasant (fun x ↦ (f x, g x)) where
  sm s hs := by
    let : MeasurableSpace s := borel s
    exact (hf.sm s hs).prodMk (hg.sm s hs)
  growth := by
    obtain ⟨C,m,hC,h⟩ := hf.growth
    obtain ⟨D,n,hD,h'⟩ := hg.growth
    refine ⟨C+D,max m n,by positivity,fun x ↦ ?_⟩
    rw [Prod.dist_eq]
    refine max_le ((h x).trans ?_) ((h' x).trans ?_)
    · exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by simp) (le_max_left ..))
        (by positivity) (by positivity)
    · exact mul_le_mul (by linarith) (pow_le_pow_right₀ (by simp) (le_max_right ..))
        (by positivity) (by positivity)

@[fun_prop] theorem fst {g : X → Y × Z} (hg : Pleasant g) :
    Pleasant (fun x ↦ (g x).1) :=
  (of_lipschitz LipschitzWith.prod_fst).comp hg

@[fun_prop] theorem snd {g : X → Y × Z} (hg : Pleasant g) :
    Pleasant (fun x ↦ (g x).2) :=
  (of_lipschitz LipschitzWith.prod_snd).comp hg

@[fun_prop] protected theorem dist {g : X → Y} (hf : Pleasant f) (hg : Pleasant g) :
    Pleasant (fun x ↦ dist (f x) (g x)) :=
  (of_lipschitz LipschitzWith.dist).comp (hf.prodMk hg)

section pi
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, PseudoMetricSpace (E i)] [∀ i, Zero (E i)]

@[fun_prop] theorem apply (i : ι) : Pleasant (fun x : ∀ i, E i ↦ x i) :=
  of_lipschitz (LipschitzWith.eval i)

theorem eval {g : X → ∀ i, E i} (hg : Pleasant g) (i : ι) :
    Pleasant (fun x ↦ g x i) := (apply i).comp hg

@[fun_prop] theorem pi {g : X → ∀ i, E i}
    (hg : ∀ i, Pleasant (fun x ↦ g x i)) : Pleasant (fun x i ↦ g x i) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ f : X → ∀ i, E i, Pleasant f ∧ ∀ x i, i ∈ s → f x i = g x i by
    obtain ⟨f,hf,h⟩ := h Finset.univ
    have : f = g := funext fun x ↦ funext fun i ↦ h x i (Finset.mem_univ _)
    exact this ▸ hf
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ 0, const _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,h⟩ := ih
    let U (p : (∀ i, E i) × E i) := Function.update p.1 i p.2

    have hu : LipschitzWith 1 U := by
      refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
      intro j
      dsimp only [U]
      by_cases hj : j = i
      · subst j
        rw [Function.update_self, Function.update_self, Prod.dist_eq]
        exact le_max_right ..
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, Prod.dist_eq]
        exact (dist_le_pi_dist ..).trans (le_max_left ..)
    refine ⟨_, (of_lipschitz hu).comp (hf.prodMk (hg i)), ?_⟩
    intro x j hj
    dsimp only [U]
    by_cases he : j = i
    · subst j; rw [Function.update_self]
    · rw [Function.update_of_ne he]
      exact h _ _ ((Finset.mem_insert.mp hj).resolve_left he)

end pi

theorem mono [MeasurableSpace X] [BorelSpace X]
    {g : X → ℝ} (hg : Pleasant g) (hf : StronglyMeasurable f)
    (h : ∀ x, dist (f x) 0 ≤ g x) : Pleasant f := by
  obtain ⟨C,n,hC,hg'⟩ := hg.growth
  refine of_stronglyMeasurable hf C n hC fun x ↦ (h x).trans (le_trans ?_ (hg' x))
  simpa using le_abs_self (g x)

theorem mono_continuous {g : X → ℝ} (hg : Pleasant g)
    (hf : Continuous f) (h : ∀ x, dist (f x) 0 ≤ g x) : Pleasant f := by
  obtain ⟨C,n,hC,hg'⟩ := hg.growth
  refine of_continuous hf C n hC fun x ↦ (h x).trans (le_trans ?_ (hg' x))
  simpa using le_abs_self (g x)

@[fun_prop] protected theorem max {g h : X → ℝ} (hg : Pleasant g) (hh : Pleasant h) :
    Pleasant (fun x ↦ max (g x) (h x)) :=
  (of_lipschitz (LipschitzWith.prod_fst.max LipschitzWith.prod_snd)).comp (hg.prodMk hh)

@[fun_prop] protected theorem min {g h : X → ℝ} (hg : Pleasant g) (hh : Pleasant h) :
    Pleasant (fun x ↦ min (g x) (h x)) :=
  (of_lipschitz (LipschitzWith.prod_fst.min LipschitzWith.prod_snd)).comp (hg.prodMk hh)

section
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem ite {g : X → Y} {p : X → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (hf : Pleasant f) (hg : Pleasant g) :
    Pleasant (fun x ↦ if p x then f x else g x) := by
  refine ((hf.dist (const 0)).max (hg.dist (const 0))).mono
    (hf.stronglyMeasurable.ite hp hg.stronglyMeasurable) ?_
  intro x
  split
  · exact le_max_left ..
  · exact le_max_right ..

theorem indicator {s : Set X} (hf : Pleasant f) (hs : MeasurableSet s) :
    Pleasant (s.indicator f) := by
  classical
  exact ite hs hf (const 0)

end

section seminormed
variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {u v : X → E}

@[fun_prop] protected theorem norm (hu : Pleasant u) :
    Pleasant (fun x ↦ ‖u x‖) := by
  simpa only [dist_zero_right] using hu.dist (const 0)

@[fun_prop] protected theorem abs {v : X → ℝ} (hv : Pleasant v) :
    Pleasant (fun x ↦ |v x|) := hv.norm

@[fun_prop] theorem add (hu : Pleasant u) (hv : Pleasant v) :
    Pleasant (fun x ↦ u x + v x) :=
  (of_lipschitz (LipschitzWith.prod_fst.add LipschitzWith.prod_snd)).comp (hu.prodMk hv)

@[fun_prop] theorem neg (hu : Pleasant u) : Pleasant (fun x ↦ -u x) :=
  (of_lipschitz LipschitzWith.id.neg).comp hu

@[fun_prop] theorem sub (hu : Pleasant u) (hv : Pleasant v) :
    Pleasant (fun x ↦ u x - v x) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

@[fun_prop] theorem sum {ι : Type*} (s : Finset ι) {g : ι → X → E}
    (hg : ∀ i ∈ s, Pleasant (g i)) : Pleasant (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (by simp)).add (ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

theorem of_mul_bound {g : E × F → Y} (hg : Continuous g)
    (h : ∀ p, dist (g p) 0 ≤ ‖p.1‖ * ‖p.2‖) : Pleasant g := by
  refine of_continuous hg 1 2 (by norm_num) (fun p ↦ (h p).trans ?_)
  rw [one_mul, sq, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
      dist_zero_right, dist_zero_right]
  exact mul_le_mul ((le_max_left ..).trans (le_add_of_nonneg_left zero_le_one))
    ((le_max_right ..).trans (le_add_of_nonneg_left zero_le_one))
    (by positivity) (by positivity)

@[fun_prop] theorem smul [NormedSpace ℝ E] {g : X → ℝ}
    (hg : Pleasant g) (hu : Pleasant u) : Pleasant (fun x ↦ g x • u x) := by
  have h : Pleasant (fun p : ℝ × E ↦ p.1 • p.2) :=
    of_mul_bound (by fun_prop) (fun p ↦ by rw [dist_zero_right,norm_smul])
  exact h.comp (hg.prodMk hu)

@[fun_prop] theorem mul {g h : X → ℝ} (hg : Pleasant g) (hh : Pleasant h) :
    Pleasant (fun x ↦ g x * h x) := hg.smul hh

@[fun_prop] theorem div_const {g : X → ℝ} (hg : Pleasant g) (c : ℝ) :
    Pleasant (fun x ↦ g x / c) := by simpa only [div_eq_mul_inv] using hg.mul (const c⁻¹)

@[fun_prop] theorem pow {g : X → ℝ} (hg : Pleasant g) (n : ℕ) :
    Pleasant (fun x ↦ g x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul hg

@[fun_prop] theorem sqrt : Pleasant (fun x ↦ Real.sqrt x) :=
  of_continuous Real.continuous_sqrt 1 1 (by positivity) fun x ↦ by
    simp only [dist_zero_right, pow_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      nlinarith [Real.sq_sqrt hx]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
      positivity

@[fun_prop] protected theorem inner [InnerProductSpace ℝ E]
    (hu : Pleasant u) (hv : Pleasant v) : Pleasant (fun x ↦ ⟪u x, v x⟫) := by
  have h : Pleasant (fun p : E × E ↦ ⟪p.1,p.2⟫) :=
    of_mul_bound (by fun_prop) (fun p ↦ by simpa using (abs_real_inner_le_norm p.1 p.2))
  exact h.comp (hu.prodMk hv)

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

@[fun_prop] theorem clm (L : E →L[ℝ] F) : Pleasant (fun x ↦ L x) :=
  of_lipschitz L.lipschitzWith

@[fun_prop] theorem clm_apply {g : X → E →L[ℝ] F} (hg : Pleasant g) (hu : Pleasant u) :
    Pleasant (fun x ↦ g x (u x)) := by
  have h : Pleasant (fun p : (E →L[ℝ] F) × E ↦ p.1 p.2) :=
    of_mul_bound (by fun_prop) (fun p ↦ by simpa using p.1.le_opNorm p.2)
  exact h.comp (hg.prodMk hu)

end seminormed

section linear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[fun_prop] theorem linear (L : E →ₗ[ℝ] F) : Pleasant (fun x ↦ L x) :=
  clm L.toContinuousLinearMap

@[fun_prop] theorem bilinear [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) {u : X → E} {v : X → F} (hu : Pleasant u) (hv : Pleasant v) :
    Pleasant (fun x ↦ L (u x) (v x)) :=
  ((linear (LinearMap.toContinuousLinearMap.toLinearMap.comp L)).comp hu).clm_apply hv

end linear

end Pleasant

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
