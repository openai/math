module

public import Mathlib

@[expose] public section

namespace OAI

namespace EuclideanFiveColor

def ProperColoring (k : ℕ) (c : ℂ → Fin k) : Prop :=
  ∀ x y : ℂ, ‖x - y‖ = 1 → c x ≠ c y

end EuclideanFiveColor

noncomputable section
open MeasureTheory
namespace EuclideanFiveColor
instance anglePeriodPositive : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
abbrev Angles := AddCircle (2*Real.pi)
def angularMeasure : Measure Angles := AddCircle.haarAddCircle
def direction (t : Angles) : ℂ := AddCircle.toCircle t
instance : IsProbabilityMeasure angularMeasure := inferInstanceAs (IsProbabilityMeasure (AddCircle.haarAddCircle (T := 2*Real.pi)))
instance : angularMeasure.IsAddHaarMeasure := inferInstanceAs (AddCircle.haarAddCircle (T := 2*Real.pi)).IsAddHaarMeasure
lemma direction_continuous : Continuous direction := continuous_subtype_val.comp AddCircle.continuous_toCircle
@[simp] lemma direction_norm (t : Angles) : ‖direction t‖ = 1 := Circle.norm_coe _
@[simp] lemma direction_real (t : ℝ) : direction (t : Angles) = (Circle.exp t : ℂ) := by
  simp [direction,AddCircle.toCircle_apply_mk,Real.pi_ne_zero]

lemma direction_add_pi (t : Angles) : direction (t + (Real.pi : Angles)) = -direction t := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← AddCircle.coe_add, direction_real, direction_real, Circle.exp_add]
  simp

/-- Exactly the manuscript weak measurable condition, using normalized Haar angular measure.
A function is understood up to a plane-null set; no regularity is imposed on a proper coloring. -/
def WeakColoring (k : ℕ) (c : ℂ → Fin k) : Prop :=
  AEMeasurable c (volume : Measure ℂ) ∧ ∀ᵐ p ∂(volume : Measure ℂ).prod angularMeasure,
    c p.1 ≠ c (p.1+direction p.2)

section
variable {k : ℕ} (c : ℂ → Fin k)

/-- Points around which every ball contains a positive area of color `i`. -/
def spatialSupport (i : Fin k) : Set ℂ := (volume.restrict {z | c z = i}).support

lemma mem_spatialSupport_ae (hc : Measurable c) (i : Fin k) :
    ∀ᵐ z ∂volume, c z = i → z ∈ spatialSupport c i :=
  (ae_restrict_iff' (measurableSet_eq_fun hc measurable_const)).mp Measure.support_mem_ae

end

end EuclideanFiveColor

namespace Geometry.PlaneColoring

open EuclideanFiveColor Set
variable {k : ℕ} {c : ℂ → Fin k} {i : Fin k}

lemma isClosed_spatialSupport (c : ℂ → Fin k) (i : Fin k) : IsClosed (spatialSupport c i) :=
  Measure.isClosed_support

lemma ae_mem_spatialSupport (hc : Measurable c) :
    ∀ᵐ x ∂volume, x ∈ spatialSupport c (c x) := by
  have h : ∀ᵐ x ∂volume, ∀ i, c x = i → x ∈ spatialSupport c i :=
    ae_all_iff.mpr (mem_spatialSupport_ae c hc)
  exact h.mono fun x hx => hx (c x) rfl

lemma spatialSupport_subset_of_ae_mem (hc : Measurable c) {s : Set ℂ} (hs : IsClosed s)
    (h : ∀ᵐ x ∂volume, c x = i → x ∈ s) :
    spatialSupport c i ⊆ s :=
  Measure.support_subset_of_isClosed hs
    ((ae_restrict_iff' (measurableSet_eq_fun hc measurable_const)).mpr h)

lemma exists_mem_spatialSupport (hc : Measurable c) (x : ℂ) :
    ∃ i, x ∈ spatialSupport c i := by
  apply mem_iUnion.mp
  have h : (volume : Measure ℂ).support ⊆ ⋃ i, spatialSupport c i :=
    Measure.support_subset_of_isClosed
      (isClosed_iUnion_of_finite (isClosed_spatialSupport c))
      ((ae_mem_spatialSupport hc).mono fun x hx => mem_iUnion.mpr ⟨_, hx⟩)
  rw [Measure.support_eq_univ] at h
  exact h (mem_univ _)

variable {A : Type*} [MeasurableSpace A] {C : A → ℂ → Fin k} {x : A → ℂ}

/-- Membership in the essential support is a measurable condition when both
the coloring and the point vary measurably. -/
lemma measurableSet_spatialSupport (hC : Measurable (Function.uncurry C)) (hx : Measurable x)
    (i : Fin k) : MeasurableSet {a | x a ∈ spatialSupport (C a) i} := by
  simp only [spatialSupport, Metric.nhds_basis_ball_inv_nat_succ.mem_measureSupport,
    forall_const, Measure.restrict_apply measurableSet_ball, ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_lt measurable_const
    (measurable_measure_prodMk_left (ν := volume)
      ((measurableSet_lt (measurable_snd.dist (hx.comp measurable_fst))
        (measurable_const (a := 1 / ((n : ℝ) + 1)))).inter
        (measurableSet_eq_fun hC (measurable_const (a := i)))))

end Geometry.PlaneColoring
end

end OAI
