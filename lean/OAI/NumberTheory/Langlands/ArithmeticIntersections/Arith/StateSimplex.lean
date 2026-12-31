module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateBody
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSecond
import OAI.MeasureTheory.Langlands.RadonCarrier

/-!
# Local evaluations: state space simplex

Assumes extreme states tensorize (see `Place.StateConvolution`). By StateSecond the
coordinate product criterion applies to the closure of tensorizing states, making
them exactly the extremes and giving a unique extremal decomposition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Place

open _root_.MeasureTheory Set

def IsTensorSimplex (v : R.Place) : Prop :=
  ∀ ⦃f⦄ (hf : v.IsState f), v.IsExtremeState f → hf.Tensorizes

namespace IsTensorSimplex

open MeasureTheory.Langlands

open CoordSimplex

variable {v : R.Place} (h : v.IsTensorSimplex)
include h

theorem extreme_subset : v.states.extremePoints ℝ ⊆ v.tensorizing :=
  fun _ hf => ⟨hf.1, h hf.1 hf⟩

private theorem encloses : Encloses (Boundary.coord v) v.states where
  compact := v.compact_states
  convex := v.convex_states
  mem p := p.isState
  extreme := by
    change _ ⊆ range (@Boundary.len R v)
    rw [Boundary.range_len]
    exact h.extreme_subset.trans subset_closure

theorem extreme_eq : v.states.extremePoints ℝ = range (@Boundary.len R v) :=
  h.encloses.extreme_eq (Boundary.good v)

theorem extreme (p : v.Boundary) : v.IsExtremeState p.len :=
  show p.len ∈ v.states.extremePoints ℝ from h.extreme_eq.symm ▸ mem_range_self p

theorem extreme_iff {f} (hf : v.IsState f) : v.IsExtremeState f ↔ hf.Tensorizes :=
  ⟨h hf, fun ht => h.extreme
    (⟨f,subset_closure (show f ∈ v.tensorizing from ⟨hf,ht⟩)⟩ : v.Boundary)⟩

theorem exists_measure {f} (hf : v.IsState f) :
    ∃ μ : Measure v.Boundary, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ X, (∫ p, p.len X ∂μ) = f X := by
  obtain ⟨μ,hp,hr,hb⟩ := h.encloses.exists_measure hf
  exact ⟨μ,hp,hr,congrFun hb⟩

theorem decomposes : v.evalData.Decomposes := by
  obtain ⟨μ,hp,hr,hb⟩ := h.exists_measure v.normState_isState
  let D : v.EvalData := {
    Ω := μ.support
    compact := isCompact_iff_compactSpace.mp Measure.isClosed_support.isCompact
    nonempty := nonempty_of_isProbabilityMeasure (RadonCarrier.law μ)
    law := RadonCarrier.law μ
    len := fun x => x.val.len
    inj := Boundary.injective.comp Subtype.val_injective
    continuous := fun X => (Boundary.coord v X).continuous.comp continuous_subtype_val
    preState := fun x => x.val.isState.toIsPreState }
  refine v.adequate.decomposes ⟨D, ⟨fun x => x.val.isState, ?_⟩, fun x => h.extreme x.val⟩
  intro X hX
  calc
    _ = ∫ p, Boundary.coord v X p ∂((RadonCarrier.law μ).map Subtype.val) :=
      (integral_map measurable_subtype_coe.aemeasurable
        (Boundary.coord v X).continuous.aestronglyMeasurable).symm
    _ = _ := by
      rw [RadonCarrier.map_law]
      exact (hb X).trans (v.normState_local hX)

theorem eval_extreme (e : v.Eval) : v.IsExtremeState e.len :=
  h.decomposes.extreme _

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

private theorem boundary_map (μ : Measure Ω)
    (f : Ω → R.C → ℝ) (cts : Continuous f)
    (he : ∀ e, v.IsExtremeState (f e))
    (hb : ∀ X, v.IsLocal X → (∫ e, f e X ∂μ) = v.len X) :
    ∃ g : Ω → v.Boundary, Continuous g ∧ (∀ e, (g e).len = f e) ∧
      bary (Boundary.coord v) (μ.map g) = v.normState := by
  have hex (e : Ω) : f e ∈ range (@Boundary.len R v) := by
    rw [← h.extreme_eq]
    exact he e
  choose g hg using hex
  have cg := Boundary.inducing.continuous_iff.mpr (show Continuous (Boundary.len ∘ g) from
    (show Boundary.len ∘ g = f from funext hg).symm ▸ cts)
  refine ⟨g, cg, hg, ?_⟩
  funext X
  by_cases hx : v.IsLocal X
  · rw [bary, integral_map cg.measurable.aemeasurable
      (Boundary.coord v X).continuous.aestronglyMeasurable]
    change (∫ e, (g e).len X ∂μ) = _
    simp_rw [hg]
    rw [hb X hx, v.normState_local hx]
  · rw [bary, Boundary.coord_off hx, v.normState_isState.off hx]
    simp

theorem unique (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.Regular] [μ.IsOpenPosMeasure]
    (f : Ω → R.C → ℝ) (cts : Continuous f)
    (he : ∀ e, v.IsExtremeState (f e))
    (hb : ∀ X, v.IsLocal X → (∫ e, f e X ∂μ) = v.len X) :
    ∃ g : Ω → v.Eval, Continuous g ∧ MeasurePreserving g μ v.law ∧
      ∀ e, (g e).len = f e := by
  obtain ⟨m,cm,lm,bm⟩ := h.boundary_map μ f cts he hb
  obtain ⟨n,cn,ln,bn⟩ := h.boundary_map v.law Eval.len
    (continuous_pi (Eval.continuous_len v)) h.eval_extreme (fun _ => v.integral_len)
  have inj : Function.Injective n := fun e e' he => Eval.ext (by rw [← ln, ← ln, he]; simp)
  have := (Measure.isProbabilityMeasure_map_iff
      (μ := μ) cm.measurable.aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff
      (μ := v.law) cn.measurable.aemeasurable).mpr inferInstance
  have := RadonCarrier.regular_map μ cm
  have := RadonCarrier.regular_map v.law cn
  obtain ⟨g,cg,mg,eg⟩ := RadonCarrier.lift μ cm cn inj
    ((Boundary.good v).ext (bm.trans bn.symm))
  refine ⟨g,cg,⟨cg.measurable, mg⟩, fun e => ?_⟩
  rw [← ln, ← lm, ← eg]
  rfl

end IsTensorSimplex
end Place

theorem EvalSimplex.of_tensorizes
    (h : ∀ {R : Arith} (v : R.Place), v.IsTensorSimplex) : EvalSimplex where
  isExtreme := (h _).eval_extreme
  extreme_iff := (h _).extreme_iff
  unique v _ _ _ _ _ _ := (h v).unique

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
