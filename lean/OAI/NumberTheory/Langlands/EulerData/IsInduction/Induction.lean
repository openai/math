module

public import OAI.NumberTheory.Langlands.EulerData.IsInduction.InductionDefs
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Consequences of induction identities
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.EulerData

open _root_.NumberField Filter
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]


variable {f : K →+* L} {D : EulerData K} {E : EulerData L}
    {a b : ℝ} {s : ℂ}

namespace IsInduction

lemma shifts (h : D.IsInduction f E) : D.shifts = E.shifts := by
  unfold EulerData.shifts
  simp_rw [h.infinite]
  exact Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace L ↦ w.comap f) E.arch

lemma archFactor (h : D.IsInduction f E) : D.archFactor = E.archFactor := by
  rw [EulerData.archFactor, EulerData.archFactor, h.shifts]

lemma conductorFactor (h : D.IsInduction f E) :
    D.conductorFactor = E.conductorFactor := by
  rw [EulerData.conductorFactor, EulerData.conductorFactor, h.conductor]

lemma hasProd_of_finite
    (h : ∀ v, D.localFinite v = ∏ w ∈ FinPlace.over v f, E.localFinite w)
    (he : E.HasGrowth a) (hs : a + 1 < s.re) :
    HasProd (fun v ↦ D.localFinite v s) (E.eulerProduct s) := by
  have ht : Tendsto (fun t : Finset (FinPlace K) ↦ t.biUnion (fun v ↦ v.over f))
      atTop atTop := by
    refine tendsto_atTop.2 fun u ↦ ?_
    filter_upwards [eventually_ge_atTop (u.image (fun w ↦ w.restrict f))] with t ht w hw
    exact Finset.mem_biUnion.mpr ⟨_, ht (Finset.mem_image_of_mem _ hw), by simp⟩
  refine Tendsto.congr' ?_ ((he.hasProd hs).comp ht)
  refine Eventually.of_forall fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [h, MerUnits.prod_apply (fun w _ ↦ (he.ord_localFinite w (by linarith)).ge)]
  · intro v _ v' _ hv
    simp only [Function.onFun, Finset.disjoint_left, FinPlace.mem_over]
    exact fun _ e e' ↦ hv (e.symm.trans e')

lemma eventuallyEq_of_finite
    (h : ∀ v, D.localFinite v = ∏ w ∈ FinPlace.over v f, E.localFinite w)
    (he : E.HasGrowth a) :
    D.eulerProduct =ᶠ[comap Complex.re atTop] E.eulerProduct := by
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (a+1))]
  exact fun _ hs ↦ (hasProd_of_finite h he hs).tprod_eq

lemma eventuallyEq (h : D.IsInduction f E) (he : E.HasGrowth a) :
    D.eulerProduct =ᶠ[comap Complex.re atTop] E.eulerProduct :=
  eventuallyEq_of_finite h.finite he

variable {g : MerUnits}

lemma continues (h : D.IsInduction f E) (hd : D.HasGrowth a) (he : E.Continues g) :
    D.Continues g := by
  obtain ⟨_, hb⟩ := he.exists_growth
  exact ⟨⟨_, hd⟩, he.eventuallyEq.trans (h.eventuallyEq hb).symm⟩

lemma continues_of (h : D.IsInduction f E) (hd : D.Continues g) (he : E.HasGrowth b) :
    E.Continues g :=
  ⟨⟨_, he⟩, hd.eventuallyEq.trans (h.eventuallyEq he)⟩

lemma hasContinuation (h : D.IsInduction f E) (hd : D.HasGrowth a)
    (he : E.HasContinuation) : D.HasContinuation :=
  (h.continues hd he.continues).hasContinuation

lemma hasContinuation_of (h : D.IsInduction f E) (hd : D.HasContinuation)
    (he : E.HasGrowth b) : E.HasContinuation :=
  (h.continues_of hd.continues he).hasContinuation

lemma L_eq (h : D.IsInduction f E) (hd : D.HasGrowth a) (he : E.HasContinuation) :
    D.L = E.L :=
  (h.continues hd he.continues).L_eq

lemma completed_eq (h : D.IsInduction f E) (hd : D.HasGrowth a)
    (he : E.HasContinuation) : D.completed = E.completed := by
  rw [completed, completed, h.conductorFactor, h.archFactor, h.L_eq hd he]

lemma completedCentered_eq (h : D.IsInduction f E) (hd : D.HasGrowth a)
    (he : E.HasContinuation) : D.completedCentered = E.completedCentered := by
  rw [completedCentered, completedCentered, h.conductorFactor, h.archFactor, h.L_eq hd he]

lemma hasFE_iff (h : D.IsInduction f E) (hd : D.HasGrowth a)
    (he : E.HasContinuation) (ε : ℂˣ) : D.HasFE ε ↔ E.HasFE ε := by
  rw [EulerData.hasFE_iff, EulerData.hasFE_iff, h.completed_eq hd he]

end IsInduction

end OAI.NumberTheory.Langlands.EulerData
