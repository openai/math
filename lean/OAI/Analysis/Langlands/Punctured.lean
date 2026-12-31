module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Punctured Fourier uniqueness via fourth differences -/

public section

namespace OAI.Analysis.Langlands

open MeasureTheory Set
open scoped ComplexConjugate ContDiff

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [Monoid X]
  [MeasurableSpace X] [BorelSpace X]

open BoundedContinuousFunction in
lemma ext_of_integral_circle
    (sep : ∀ x y : X, x ≠ y → ∃ χ : X →ₜ* Circle, χ x ≠ χ y)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ χ : X →ₜ* Circle, ∫ x, (χ x : ℂ) ∂μ = ∫ x, (χ x : ℂ) ∂ν) :
    μ = ν := by
  let c (χ : X →ₜ* Circle) : X →ᵇ ℂ := ofNormedAddCommGroup
    (fun x => χ x) (by fun_prop) 1 (by simp)
  let S := Submodule.span ℂ (range c)
  have hm χ : c χ ∈ S := Submodule.subset_span (mem_range_self _)
  have h1 : (1 : X →ᵇ ℂ) ∈ S := hm 1
  have hm' : ∀ f g, f ∈ S → g ∈ S → f * g ∈ S := by
    intro f g hf hg
    induction hf, hg using Submodule.span_induction₂ with
    | mem_mem _ _ hf hg =>
      obtain ⟨χ,rfl⟩ := hf
      obtain ⟨ψ,rfl⟩ := hg
      exact hm (χ * ψ)
    | zero_left | zero_right => simp
    | add_left => rw [add_mul]; exact S.add_mem ‹_› ‹_›
    | add_right => rw [mul_add]; exact S.add_mem ‹_› ‹_›
    | smul_left => rw [smul_mul_assoc]; exact S.smul_mem _ ‹_›
    | smul_right => rw [mul_smul_comm]; exact S.smul_mem _ ‹_›
  have hs f (hf : f ∈ S) : star f ∈ S := by
    induction hf using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨χ,rfl⟩ := hf
      have e : star (c χ) = c χ⁻¹ :=
        BoundedContinuousFunction.ext fun x => (Circle.coe_inv_eq_conj _).symm
      rw [e]; exact hm _
    | zero => simp
    | add => rw [star_add]; exact S.add_mem ‹_› ‹_›
    | smul => rw [star_smul]; exact S.smul_mem _ ‹_›
  let A : StarSubalgebra ℂ (X →ᵇ ℂ) := ⟨S.toSubalgebra h1 hm', hs _⟩
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := A) ?_ ?_
  · intro x y hxy
    obtain ⟨χ,hχ⟩ := sep x y hxy
    exact ⟨_,⟨_,⟨c χ,hm χ,rfl⟩,rfl⟩, fun e => hχ (Subtype.ext e)⟩
  · intro f hf
    change f ∈ S at hf
    induction hf using Submodule.span_induction with
    | mem _ hf => obtain ⟨χ,rfl⟩ := hf; exact h χ
    | zero => simp
    | add x y _ _ ih jh =>
      simp only [BoundedContinuousFunction.add_apply]
      rw [integral_add (x.integrable _) (y.integrable _),
          integral_add (x.integrable _) (y.integrable _), ih, jh]
    | smul _ _ _ ih => simp only [BoundedContinuousFunction.smul_apply, integral_smul, ih]

variable {μ ν : Measure X}

private lemma restrict_weight
    (sep : ∀ x y : X, x ≠ y → ∃ χ : X →ₜ* Circle, χ x ≠ χ y)
    {w : X → NNReal} (hw : Continuous w)
    (h : ∀ χ : X →ₜ* Circle, let f := fun x => w x • (χ x : ℂ)
      Integrable f μ ∧ Integrable f ν ∧ ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ.restrict (Function.support w) = ν.restrict (Function.support w) := by
  let d : X → ENNReal := fun x => w x
  have hd : Measurable d := hw.measurable.coe_nnreal_ennreal
  have fin {m : Measure X} (hm : Integrable (fun x => w x • (1 : ℂ)) m) :
      IsFiniteMeasure (m.withDensity d) := by
    apply isFiniteMeasure_withDensity
    simpa [d, NNReal.smul_def, Complex.real_smul, ← ofReal_norm] using hm.hasFiniteIntegral.ne
  have : IsFiniteMeasure (μ.withDensity d) := fin (h 1).1
  have : IsFiniteMeasure (ν.withDensity d) := fin (h 1).2.1
  have eq : μ.withDensity d = ν.withDensity d := by
    refine ext_of_integral_circle sep (fun χ => ?_)
    rw [integral_withDensity_eq_integral_smul hw.measurable,
        integral_withDensity_eq_integral_smul hw.measurable]
    exact (h χ).2.2
  have can (m : Measure X) :
      (m.withDensity d).withDensity d⁻¹ = m.restrict (Function.support w) := by
    rw [← withDensity_mul _ hd hd.inv]
    have e : d * d⁻¹ = (Function.support w).indicator 1 := by
      ext x
      by_cases h : w x = 0
      · simp [d, h]
      simpa [d, h] using ENNReal.mul_inv_cancel (a := d x) (by simp [d,h]) (by simp [d])
    rw [e, withDensity_indicator hw.isOpen_support.measurableSet, withDensity_one]
  rw [← can, ← can, eq]

private lemma alg (b p : ℂ) (x : Circle) :
    b * (((Complex.normSq ((x : ℂ)-1) : ℝ) : ℂ))^2 * p =
    b * (p * ((x⁻¹ : Circle) : ℂ) * ((x⁻¹ : Circle) : ℂ)) * ((x : ℂ)-1)^4 := by
  rw [← Complex.mul_conj, map_sub, map_one, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have e : (x : ℂ)⁻¹ - 1 = - ((x : ℂ)⁻¹ * ((x : ℂ) - 1)) := by
    rw [mul_sub, inv_mul_cancel₀ (by simp)]
    ring
  rw [e]
  generalize ((x : ℂ) - 1) = y
  ring

/-- Punctured Fourier uniqueness via fourth character differences.
No regularity assumptions on measures beyond integrability in the formula. -/
lemma ext_fourth
    (sep : ∀ x y : X, x ≠ y → ∃ χ : X →ₜ* Circle, χ x ≠ χ y)
    (hμ : μ {1} = 0) (hν : ν {1} = 0)
    {t : X → ℝ} (ht : Continuous t)
    (h : ∀ (χ ψ : X →ₜ* Circle) (g : ℝ → ℂ),
      ContDiff ℝ ∞ g → HasCompactSupport g →
      let f := fun x => g (t x) * ψ x * ((χ x : ℂ) - 1) ^ 4
      Integrable f μ ∧ Integrable f ν ∧ ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν := by
  have aux (x : {x : X // x ≠ 1}) :
      ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ 1 ∉ U ∧ μ.restrict U = ν.restrict U := by
    obtain ⟨χ,hχ⟩ := sep x.val 1 x.property
    have hx : (χ x : ℂ) - 1 ≠ 0 := by
      rw [map_one] at hχ
      exact sub_ne_zero.mpr (fun e => hχ (Subtype.ext e))
    let b : ContDiffBump (t x) := ⟨1,2, by norm_num, by norm_num⟩
    let W (y : X) := b (t y) * (‖(χ y : ℂ) - 1‖ ^ 2)^2
    let w : X → NNReal := fun y => ⟨W y, mul_nonneg b.nonneg (sq_nonneg _)⟩
    have hw : Continuous w := by
      have := b.continuous
      unfold w W; fun_prop
    refine ⟨_, hw.isOpen_support, ?_, ?_, restrict_weight sep hw (fun ψ => ?_)⟩
    · suffices W x ≠ 0 from fun e => this (congrArg Subtype.val e)
      simp only [W, ContDiffBump.one_of_mem_closedBall b
        (Metric.mem_closedBall_self b.rIn_pos.le)]
      positivity
    · intro h1
      exact h1 (Subtype.ext (show W 1 = 0 by simp [W]))
    · let g : ℝ → ℂ := fun s => b s
      have e : (fun y => w y • (ψ y : ℂ)) =
          fun y => g (t y) * ((ψ * χ⁻¹ * χ⁻¹) y : ℂ) * ((χ y : ℂ) - 1) ^ 4 := by
        ext1 y
        change W y • (ψ y : ℂ) = _
        simp only [W, Complex.real_smul, Complex.sq_norm, Complex.ofReal_mul,
          Complex.ofReal_pow, g, ContinuousMonoidHom.mul_apply, Circle.coe_mul]
        exact alg _ _ _
      rw [e]
      exact h χ _ g
        (Complex.ofRealCLM.contDiff.comp b.contDiff)
        (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp))
  choose U ho hx h1 he using aux
  obtain ⟨T,hT,e⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
  have eq : μ.restrict {1}ᶜ = ν.restrict {1}ᶜ := by
    have u : (⋃ x, U x) = {1}ᶜ := Set.ext fun y => by
      rw [mem_iUnion]
      exact ⟨fun ⟨x,hx⟩ (e : y = 1) => h1 _ (e ▸ hx), fun hy => ⟨_,hx ⟨y,hy⟩⟩⟩
    rw [← u, ← e]
    exact (Measure.restrict_biUnion_congr hT).mpr (fun x _ => he x)
  rwa [Measure.restrict_eq_self_of_ae_mem (by simpa [ae_iff] using hμ),
       Measure.restrict_eq_self_of_ae_mem (by simpa [ae_iff] using hν)] at eq

omit [PolishSpace X] [BorelSpace X] in
/-- If a distribution agrees with integration on character differences at an anchor,
it does so on all the tests needed in `ext_fourth`. -/
lemma anchor_fourth (g : X → ℂ)
    (P : (X → ℂ) → Prop) (D : (X → ℂ) → ℂ)
    (sub : ∀ {f g}, P f → P g → P (f - g) ∧ D (f - g) = D f - D g)
    (mem : ∀ χ : X →ₜ* Circle, P (fun x => g x * χ x))
    (anchor : ∀ χ : X →ₜ* Circle, let f := fun x => g x * ((χ x : ℂ) - 1)
       Integrable f ν ∧ D (fun x => g x * χ x) - D g = ∫ x, f x ∂ν)
    (χ ψ : X →ₜ* Circle) :
    let f := fun x => g x * ψ x * ((χ x : ℂ) - 1) ^ 4
    Integrable f ν ∧ D f = ∫ x, f x ∂ν := by
  let Q (f : X → ℂ) := P f ∧ Integrable f ν ∧ D f = ∫ x, f x ∂ν
  have close {f g} (hf : Q f) (hg : Q g) : Q (f - g) := by
    obtain ⟨m,e⟩ := sub hf.1 hg.1
    exact ⟨m,hf.2.1.sub hg.2.1,e.trans (by rw [hf.2.2,hg.2.2,← integral_sub hf.2.1 hg.2.1]; rfl)⟩
  have init (φ : X →ₜ* Circle) : Q (fun x => g x * ((φ x : ℂ) - 1)) := by
    have pg : P g := by simpa using mem 1
    obtain ⟨m,e⟩ := sub (mem φ) pg
    have eq : (fun x => g x * φ x) - g =
        fun x => g x * ((φ x : ℂ) - 1) := by ext1; simp [mul_sub]
    rw [eq] at m e
    exact ⟨m,(anchor φ).1,e.trans (anchor φ).2⟩
  suffices ∀ (n : ℕ) (φ : X →ₜ* Circle),
      Q (fun x => g x * φ x * ((χ x : ℂ) - 1) ^ (n + 1)) from (this 3 ψ).2
  intro n
  induction n with
  | zero =>
    intro φ
    convert close (init (φ * χ)) (init φ) using 1
    ext1 x
    simp only [Pi.sub_apply, ContinuousMonoidHom.mul_apply, Circle.coe_mul]
    ring
  | succ n ih =>
    intro φ
    convert close (ih (φ * χ)) (ih φ) using 1
    ext1 x
    simp only [Pi.sub_apply, ContinuousMonoidHom.mul_apply, Circle.coe_mul]
    rw [pow_succ]
    ring

end OAI.Analysis.Langlands
