module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.UrysohnsLemma

/-!
# Ultralimits of probability laws on varying spaces

A limit map assigns a point of a compact Hausdorff space to each family of samples.
Riesz extension and representation give a probability measure whose integral agrees
with the ultralimit of the expectations for every continuous observable that converges
along all families. Its support lies in the closure of the limits of allowed samples.
-/

noncomputable section

namespace OAI.MeasureTheory.WeakLimit

open _root_.MeasureTheory Filter Topology

section

variable {Y : Type*} [TopologicalSpace Y]
    (cone : PointedCone ℝ C(Y, ℝ))
    (cone_pos : ∀ f : C(Y, ℝ), (∀ y, 0 ≤ f y) → f ∈ cone)
    (cone_some : ∀ f ∈ cone, ∃ y, 0 ≤ f y)

include cone_pos cone_some

variable [CompactSpace Y]

private lemma extend :
    ∃ F : C(Y, ℝ) →ₗ[ℝ] ℝ, (∀ c, F (ContinuousMap.const _ c) = c) ∧
      ∀ f ∈ cone, 0 ≤ F f := by
  obtain ⟨y, _⟩ := cone_some _ cone.zero_mem
  let D : Submodule ℝ C(Y, ℝ) := {
    carrier := {f | ∀ z, f z = f y}
    zero_mem' := fun _ => rfl
    add_mem' := fun p q z => congrArg₂ (· + ·) (p z) (q z)
    smul_mem' := fun c _ p z => congrArg (fun b => c • b) (p z) }
  let e := (ContinuousMap.evalCLM ℝ y).toLinearMap.toPMap D
  let C (c) : e.domain := ⟨ContinuousMap.const _ c, fun _ => rfl⟩
  refine (riesz_extension cone e ?_ ?_).imp fun F h =>
    ⟨fun c => h.1 (C c), h.2⟩
  · rintro ⟨f, m⟩ h
    obtain ⟨z, h⟩ := cone_some _ h
    rw [m z] at h
    exact h
  · intro f
    refine ⟨C ‖f‖, cone_pos _ fun x => ?_⟩
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs, abs_le] at h
    exact neg_le_iff_add_nonneg'.mp h.1

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
open CompactlySupported

private lemma represent :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧
      ∀ f ∈ cone, 0 ≤ ∫ y, f y ∂μ := by
  obtain ⟨F, c, p⟩ := extend cone cone_pos cone_some
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => F f.toContinuousMap
      map_add' := fun _ _ => F.map_add _ _
      map_smul' := fun _ _ => F.map_smul _ _
      monotone' := fun _ _ h => sub_nonneg.mp ((map_sub F _ _).symm ▸
        p _ (cone_pos _ fun _ => sub_nonneg.mpr (h _))) }
  let μ := RealRMK.rieszMeasure Λ
  have h (f : C(Y, ℝ)) : ∫ y, f y ∂μ = F f :=
    RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, fun f m => (h f).symm ▸ p f m⟩
  rw [← ofReal_measureReal]
  have e := (h _).trans (c 1)
  simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at e
  simp [e]

end

variable {I Y : Type*} {X : I → Type*}
variable [TopologicalSpace Y] [∀ i, TopologicalSpace (X i)]

@[expose] public section

/-- Expectation, with a notion of allowed samples (e.g. membership in support). -/
structure Stage (Z : Type*) [TopologicalSpace Z] where
  mean : C(Z, ℝ) →ₗ[ℝ] ℝ
  const (c : ℝ) : mean (ContinuousMap.const _ c) = c
  good : Set Z
  upper (f) : ∃ z ∈ good, mean f ≤ f z

/-- The varying observables converge along every family of samples. -/
def PointwiseLimit (U : Ultrafilter I) (L : (∀ i, X i) → Y)
    (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)) : Prop :=
  ∀ x, Tendsto (fun i => g i (x i)) U (𝓝 (f (L x)))

/-- The desired transfer of all observable moments. -/
def HasWeakLimit (A : ∀ i, Stage (X i)) (U : Ultrafilter I)
    (L : (∀ i, X i) → Y) [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∀ (f : C(Y, ℝ)) (g : ∀ i, C(X i, ℝ)), PointwiseLimit U L f g →
    Tendsto (fun i => (A i).mean (g i)) U (𝓝 (∫ y, f y ∂μ))

end

variable (A : ∀ i, Stage (X i)) (U : Ultrafilter I) (L : (∀ i, X i) → Y)

/-- Cone of functions to require to have nonnegative expectation. -/
private def cone : PointedCone ℝ C(Y, ℝ) where
  carrier := {f | ∃ g : ∀ i, C(X i, ℝ), (∀ᶠ i in U, 0 ≤ (A i).mean (g i)) ∧
    ∀ x, (∀ i, x i ∈ (A i).good) →
      ∃ r ≤ f (L x), Tendsto (fun i => g i (x i)) U (𝓝 r)}
  zero_mem' := ⟨fun _ => 0, by simp, fun _ _ => ⟨0, le_rfl, tendsto_const_nhds⟩⟩
  add_mem' := by
    rintro a b ⟨g, m, r⟩ ⟨h, n, s⟩
    refine ⟨fun i => g i + h i, ?_, fun x hx => ?_⟩
    · filter_upwards [m, n] with i p q
      rw [map_add]
      exact add_nonneg p q
    · obtain ⟨_, p, t⟩ := r x hx
      obtain ⟨_, q, u⟩ := s x hx
      exact ⟨_, add_le_add p q, t.add u⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ a ⟨g, m, r⟩
    refine ⟨fun i => c • g i, ?_, fun x hx => ?_⟩
    · filter_upwards [m] with i p
      rw [map_smul]
      exact mul_nonneg hc p
    · obtain ⟨_, p, t⟩ := r x hx
      exact ⟨_, mul_le_mul_of_nonneg_left p hc, t.const_mul c⟩

private lemma cone_pos {f : C(Y, ℝ)}
    (h : ∀ x, (∀ i, x i ∈ (A i).good) → 0 ≤ f (L x)) :
    f ∈ cone A U L :=
  ⟨fun _ => 0, by simp, fun x hx => ⟨0, h x hx, tendsto_const_nhds⟩⟩

private lemma cone_some {f : C(Y, ℝ)} (h : f ∈ cone A U L) :
    ∃ y, 0 ≤ f y := by
  obtain ⟨g, m, r⟩ := h
  choose x hx h using fun i => (A i).upper (g i)
  obtain ⟨_, p, t⟩ := r x hx
  exact ⟨_, le_trans (ge_of_tendsto t (m.mono fun i hi => hi.trans (h i))) p⟩

variable [CompactSpace Y]

variable [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]

omit [T2Space Y] in
private lemma int (f : C(Y, ℝ)) (μ : Measure Y) [IsFiniteMeasure μ] :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Realize all observable moments with a single probability measure.
Support stays in any closed set containing the preferred limits
of all good samples. -/
public theorem exists_measure {S : Set Y} (hs : IsClosed S)
    (good : ∀ x, (∀ i, x i ∈ (A i).good) → L x ∈ S) :
    ∃ μ : Measure Y, IsProbabilityMeasure μ ∧ HasWeakLimit A U L μ ∧ μ.support ⊆ S := by
  obtain ⟨μ, hμ, p⟩ := represent (cone A U L)
    (fun _ h => cone_pos _ _ _ fun _ _ => h _) (fun _ => cone_some _ _ _)
  have up (f) (g) (r : PointwiseLimit U L f g) (b : ℝ) (hb : ∫ y, f y ∂μ < b) :
      ∀ᶠ i in U, (A i).mean (g i) < b := by
    by_contra hn
    have m : ∀ᶠ i in U, ¬ (A i).mean (g i) < b := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have h : f - ContinuousMap.const Y b ∈ cone A U L := by
      refine ⟨fun i => g i - ContinuousMap.const _ b, ?_,
        fun x _ => ⟨_, le_rfl, (r x).sub_const b⟩⟩
      filter_upwards [m] with i h
      rwa [map_sub, (A i).const, sub_nonneg, ← not_lt]
    have e := p _ h
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
      integral_sub (int f μ) (integrable_const b), integral_const,
      probReal_univ, one_smul, sub_nonneg] at e
    exact hb.not_ge e
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro f g r
    refine tendsto_order.2 ⟨fun b hb => ?_, up f g r⟩
    simpa using up (-f) (fun i => -g i) (fun x => (r x).neg) (-b) (by simpa [integral_neg] using hb)
  · intro y hy
    by_contra hn
    obtain ⟨f, z, o, r⟩ := exists_continuous_zero_one_of_isClosed
      hs isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
    have k := p (-f) (cone_pos _ _ _ fun x hx => by simp [z (good x hx)])
    rw [show (⇑(-f)) = fun y => -f y from rfl, integral_neg, neg_nonneg] at k
    have e := (integral_eq_zero_iff_of_nonneg (fun y => (r y).1) (int f μ)).mp
      (k.antisymm (integral_nonneg fun y => (r y).1))
    have h : f y = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq f.continuous continuous_const) e hy
    rw [o (Set.mem_singleton y)] at h
    exact one_ne_zero h

end OAI.MeasureTheory.WeakLimit
