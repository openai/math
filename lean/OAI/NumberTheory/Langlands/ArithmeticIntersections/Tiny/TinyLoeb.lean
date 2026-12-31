module

public import OAI.NumberTheory.Langlands.UFrame.Observe

/-!
# Restricted Loeb sampling
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny


open MeasureTheory Set Filter
open scoped Topology

variable {I : Type} (U : UFrame I) {X : I → Type}
variable (σ : ∀ i, MeasurableSpace (X i))

@[implicit_reducible]
def mist : MeasurableSpace (U.Germ X) :=
  .generateFrom {t | ∃ s : ∀ i, Set (X i), (∀ i, MeasurableSet[σ i] (s i)) ∧ t = U.internalSet s}

lemma mist_le : mist U σ ≤ (inferInstance : MeasurableSpace (U.Germ X)) :=
  MeasurableSpace.generateFrom_le (by
    rintro _ ⟨s,-,rfl⟩
    exact U.measurableSet_internalSet s)

abbrev tinyLaw [U.CI] (μ : ∀ i, Mean (X i)) :=
  (U.loeb μ).trim (mist_le U σ)


lemma mist_internal {s : ∀ i, Set (X i)}
    (h : ∀ᶠ i in U.f, MeasurableSet[σ i] (s i)) :
    MeasurableSet[mist U σ] (U.internalSet s) := by
  classical
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨fun i => if MeasurableSet[σ i] (s i) then s i else ∅,fun i => ?_,?_⟩
  · dsimp; split; assumption; exact .empty
  · ext x
    obtain ⟨x,rfl⟩ := U.cls_surjective x
    rw [U.cls_mem_internalSet,U.cls_mem_internalSet]
    refine eventually_congr (h.mono fun i hi => ?_)
    simp only [hi,ite_true]

-- as UFrame.ObsLim.measurable, restricted generators
lemma mist_obs {Y : Type} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {g : ∀ i, X i → Y} {G : U.Germ X → Y}
    (h : U.ObsLim g G) (hm : ∀ᶠ i in U.f, Measurable[σ i] (g i)) :
    Measurable[mist U σ] G := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
  let : MeasurableSpace (U.Germ X) := mist U σ
  refine measurable_of_isOpen fun s hs => ?_
  let a (q : ℚ) (i) := {x | Metric.ball (g i x) (q : ℝ) ⊆ s}
  have eq : G ⁻¹' s = ⋃ q : ℚ, ⋃ (_ : 0 < (q : ℝ)), U.internalSet (a q) := by
    ext x; obtain ⟨x, rfl⟩ := U.cls_surjective x
    simp only [mem_preimage, mem_iUnion, UFrame.cls_mem_internalSet]
    constructor
    · intro hx
      obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hs _ hx
      obtain ⟨q,qpos,hq⟩ := exists_rat_btwn (half_pos hε)
      refine ⟨q,qpos,?_⟩
      filter_upwards [Metric.tendsto_nhds.mp (h x) (q:ℝ) qpos] with i hi
      exact (Metric.ball_subset_ball' (by linarith)).trans hs
    · rintro ⟨q,qpos,hq⟩
      obtain ⟨i,hi,hball⟩ := (hq.and (Metric.tendsto_nhds.mp (h x) q qpos)).exists
      exact hi (Metric.mem_ball'.mpr hball)
  rw [eq]

  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    mist_internal U σ (hm.mono fun i hi => ?_)
  have hc : IsClosed {y | Metric.ball y (q : ℝ) ⊆ s} := by
    have eq : {y | Metric.ball y (q : ℝ) ⊆ s} = ⋂ z ∈ sᶜ, {y | (q : ℝ) ≤ dist z y} := by
      ext y
      simp only [mem_ofPred_eq,mem_iInter,mem_compl_iff]
      exact ⟨fun h z hz => not_lt.mp fun e => hz (h e),
        fun h z hz => by_contradiction fun e => (h z e).not_gt hz⟩
    rw [eq]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.dist continuous_id)
  exact hi hc.measurableSet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
