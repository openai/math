module

public import OAI.Analysis.AnalyticComplement
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Analytic.Uniqueness
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Path avoidance of analytic subsets

Under local analytic avoidance hypotheses, a path class with endpoints
in an open subset has a representative inside the subset.
-/

@[expose] public noncomputable section

namespace OAI.Analysis

open Set Filter _root_.Topology OAI.NumberTheory.Transcendence

variable {X : Type} [TopologicalSpace X]

/-- Parametrize a neighborhood, with a section; the complement of `A`
pulls back to an analytic set. -/
def HasAnalyticAvoidanceAt (A : Set X) (x : X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (U : Set (ι → ℂ)), IsOpen U ∧ Convex ℝ U ∧
    ∃ (e : C(U, X)) (r : X → U),
      (∀ᶠ y in 𝓝 x, ContinuousAt r y ∧ e (r y) = y) ∧
      ∀ y : U, e y ∈ A →
        ∃ f : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ f U ∧ f y ≠ 0 ∧
          ∀ z : U, e z ∉ A → f z = 0

variable {A : Set X}

theorem locallyPathConnectedSpace_of_analyticAvoidance (h : ∀ x, HasAnalyticAvoidanceAt A x) : LocallyPathConnectedSpace X := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x s so hx
  obtain ⟨ι, _, U, op, -, e, r, hr, -⟩ := h x
  obtain ⟨rc, rx⟩ := hr.self_of_nhds
  have : LocallyPathConnectedSpace U := op.locallyPathConnectedSpace
  have hn : pathComponentIn (e ⁻¹' s) (r x) ∈ 𝓝 (r x) :=
    pathComponentIn_mem_nhds (e.continuous.continuousAt.preimage_mem_nhds (rx.symm ▸ so.mem_nhds hx))
  filter_upwards [rc.preimage_mem_nhds hn, hr]
  rintro y hy ⟨-, ey⟩
  change JoinedIn s x y
  rw [← rx, ← ey]
  exact (JoinedIn.map hy e.continuous.continuousOn).mono (image_preimage_subset ..)

open Path.Homotopic.Quotient

private theorem exists_pathClass_representative_in (op : IsOpen A) (h : ∀ x, HasAnalyticAvoidanceAt A x)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) (γ : Path.Homotopic.Quotient x y) :
    ∃ p : Path x y, mk p = γ ∧ range p ⊆ A := by
  have := locallyPathConnectedSpace_of_analyticAvoidance h
  let T := A ∪ (closure A)ᶜ
  have hd : DenseRange ((↑) : T → X) := by
    intro z
    rw [Subtype.range_val]
    by_cases hz : z ∈ closure A
    · exact closure_mono subset_union_left hz
    · exact subset_closure (Or.inr hz)
  refine Curves.path_induction_dense hd
    (fun x y γ => x.val ∈ A → ∃ p : Path x.val y.val, mk p = γ ∧ range p ⊆ A)
    ?_ ?_ ⟨x, Or.inl hx⟩ ⟨y, Or.inl hy⟩ γ hx
  · intro a b c α β HP HQ ha
    obtain ⟨p, rfl, hp⟩ := HP ha
    obtain ⟨q, rfl, hq⟩ := HQ (hp p.target_mem_range)
    exact ⟨p.trans q, mk_trans .., (p.trans_range q).symm ▸ union_subset hp hq⟩
  intro z
  obtain ⟨ι, _, U, uo, uc, e, r, hr, cut⟩ := h z
  refine ⟨_, hr, ?_⟩
  rintro ⟨a, _⟩ ⟨b, hb⟩ (p : Path a b) hp ha
  have ea := (hp p.source_mem_range).2
  have eb := (hp p.target_mem_range).2
  have ha' : e (r a) ∈ A := ea.symm ▸ ha
  have hb' : e (r b) ∈ A := by
    rcases hb with hb | hb
    · exact eb.symm ▸ hb
    -- Outside the closure implies the pullback is empty, impossible.
    exfalso
    obtain ⟨f, hf, nz, van⟩ := cut _ ha'
    apply nz
    refine hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero uc.isPreconnected
      (r b).property ?_ (r a).property
    have ht : IsOpen (Subtype.val '' (e ⁻¹' (closure A)ᶜ)) :=
      uo.isOpenMap_subtype_val _ (isClosed_closure.isOpen_compl.preimage e.continuous)
    filter_upwards [ht.mem_nhds ⟨r b, by simpa only [mem_preimage, eb], rfl⟩]
    rintro _ ⟨w, hw, rfl⟩
    exact van _ (fun h => hw (subset_closure h))
  have : ContractibleSpace U := uc.contractibleSpace ⟨_, (r a).property⟩
  have : LocallyPathConnectedSpace U := uo.locallyPathConnectedSpace
  have ipc : IsPathConnected (e ⁻¹' A) := by
    apply (op.preimage e.continuous).isConnected_iff_isPathConnected.mp
    refine ⟨⟨_, ha'⟩, ?_⟩
    rw [← compl_compl (e ⁻¹' A)]
    refine isPreconnected_compl_of_local_analytic _ fun w =>
      ⟨ι, inferInstance, _, uo, uc.isPreconnected, id, .id, ⟨w, rfl⟩, ?_⟩
    intro y hy
    exact cut _ (not_not.mp hy)
  obtain ⟨q, hq⟩ := ipc.joinedIn (r a) ha' (r b) hb'
  refine ⟨(q.map e.continuous).cast ea.symm eb.symm, ?_,
    range_subset_iff.mpr hq⟩
  let p' := p.map' (f := r) fun _ hw => (hp hw).1.continuousWithinAt
  have eqp : (p'.map e.continuous).cast ea.symm eb.symm = p := by
    ext t
    exact (hp (mem_range_self _)).2
  rw [← eqp]
  exact eq.mpr (((SimplyConnectedSpace.paths_homotopic q p').map e).pathCast ..)

/-- Paths can be moved under a local removal-of-analytic-locus hypothesis. -/
theorem pathClass_map_surjective_of_analyticAvoidance {Y : Type} [TopologicalSpace Y]
    (f : C(Y, X)) (hf : IsOpenEmbedding ⇑f) (h : ∀ x, HasAnalyticAvoidanceAt (range f) x)
    (a b : Y) :
    Function.Surjective (fun γ : Path.Homotopic.Quotient a b => γ.map f) := by
  intro γ
  obtain ⟨p, eq, hp⟩ := exists_pathClass_representative_in hf.isOpen_range h (mem_range_self _) (mem_range_self _) γ
  choose q hq using range_subset_iff.mp hp
  let q' : Path a b := {
    toFun := q
    continuous_toFun := hf.isInducing.continuous_iff.mpr ((show f ∘ q = ⇑p from funext hq).symm ▸ p.continuous)
    source' := hf.injective ((hq _).trans p.source)
    target' := hf.injective ((hq _).trans p.target) }
  refine ⟨mk q', ?_⟩
  dsimp only
  rw [← mk_map, ← eq, show q'.map f.continuous = p by ext t; exact hq t]

theorem fundamentalGroup_map_surjective_of_analyticAvoidance {Y : Type} [TopologicalSpace Y]
    (f : C(Y, X)) (hf : IsOpenEmbedding ⇑f) (h : ∀ x, HasAnalyticAvoidanceAt (range f) x)
    (a : Y) :
    Function.Surjective (FundamentalGroup.map f a) :=
  pathClass_map_surjective_of_analyticAvoidance f hf h a a

theorem HasAnalyticAvoidanceAt.of_openEmbedding {Y : Type} [TopologicalSpace Y]
    {j : Y → X} (hj : IsOpenEmbedding j) {y : Y} (h : HasAnalyticAvoidanceAt (j ⁻¹' A) y) :
    HasAnalyticAvoidanceAt A (j y) := by
  have : Nonempty Y := ⟨y⟩
  obtain ⟨ι, _, U, uo, uc, e, r, hr, cut⟩ := h
  let o := hj.toOpenPartialHomeomorph j
  have hs : y ∈ o.source := trivial
  have ht : j y ∈ o.target := o.map_source hs
  refine ⟨ι, inferInstance, U, uo, uc, ⟨j ∘ e, hj.continuous.comp e.continuous⟩, r ∘ o.symm,
    ?_, cut⟩
  have inv : Tendsto o.symm (𝓝 (j y)) (𝓝 y) := by
    simpa only [show o.symm (j y) = y from o.left_inv hs] using (o.symm.continuousAt ht).tendsto
  filter_upwards [inv.eventually hr, o.open_target.eventually_mem ht]
  rintro x ⟨hc, he⟩ hx
  exact ⟨hc.comp (o.symm.continuousAt hx), (congrArg j he).trans (o.right_inv hx)⟩

end OAI.Analysis
