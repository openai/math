module

public import OAI.AlgebraicTopology.OpenCell.PuncturedSphere

namespace OAI

@[expose] public section

/-!
# One-core simplification of puncture recognition

It suffices to engulf a **single specified** compact set: the outside of *any one*
chart neighborhood of the puncture, not all compacta. No regularity at boundary
of either cell. Thus for instance one could take as core the compact manifold
outside a much smaller chart. No uniform Freedman recognition asserted here.
-/

noncomputable section
namespace AlgebraicTopology.ChartEngulfing
open Set _root_.Topology Function Metric AlgebraicTopology.Compactification.Stereographic
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- One open cell `f` away from the puncture `e 0`, provided it covers the outside of
`e`, is enough. Push its whole deficiency toward the puncture by ambient homeomorphism.
Yields all the charts needed for Brown Sphere. -/
theorem single_core_suffices {e : E → X} (he : IsOpenEmbedding e)
    (f : E → away (e 0)) (hf : IsOpenEmbedding f)
    (covers : (range e)ᶜ ⊆ range (Subtype.val ∘ f)) :
    ∀ K : Set (away (e 0)), IsCompact K → ∃ g : E → away (e 0),
      IsOpenEmbedding g ∧ K ⊆ range g := by
  let Y := away (e 0)
  let i : Y → X := Subtype.val
  have hi : IsOpenEmbedding i := (isOpen_compl_singleton (x := e 0)).isOpenEmbedding_subtypeVal
  intro K hK
  let L := (range (i ∘ f))ᶜ
  have hL : IsCompact L := (hi.comp hf).isOpen_range.isClosed_compl.isCompact
  have hp : e 0 ∉ i '' K := by
    rintro ⟨x, _, r⟩
    exact x.property r
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.mp (((hK.image hi.continuous).isClosed.isOpen_compl).preimage he.continuous)
    0 (show e 0 ∉ i '' K from hp)
  obtain ⟨b, hb, br⟩ := exists_between hr
  obtain ⟨a, ha, ab⟩ := exists_between hb
  obtain ⟨H, hHL, hHfix, _⟩ := OpenCell.chart_compress he hL
    (fun x hx => by by_contra hn; exact hx (covers hn)) ha ab
  have hH0 : H (e 0) = e 0 := hHfix (mem_image_of_mem _ (mem_closedBall_self ha.le))
  let H' : Y ≃ₜ Y := H.subtype (fun z => by
    change z ∉ {e 0} ↔ H z ∉ {e 0}
    change z ≠ e 0 ↔ H z ≠ e 0
    constructor
    · exact fun ne hn => ne (H.injective (hn.trans hH0.symm))
    · rintro ne rfl
      exact ne hH0
    )
  refine ⟨H' ∘ f, H'.isOpenEmbedding.comp hf, ?_⟩
  intro x hx
  let y : Y := H'.symm x
  by_contra hn
  have hy : i y ∈ L := by
    rintro ⟨z, hz⟩
    apply hn
    change i (f z) = i y at hz
    exact ⟨z, by rw [comp_apply, hi.injective hz]; exact H'.apply_symm_apply x⟩
  obtain ⟨u, hu, h⟩ := hHL hy
  have : H (i y) = i x := congrArg i (H'.apply_symm_apply x)
  exact hrK (closedBall_subset_ball br hu) ⟨x, hx, (h.trans this).symm⟩

/-- For any chosen chart centered at any point in a compact Hausdorff second countable
space, homeomorphic to `S⁴` iff a *single* additional open 4-cell missing that point
suffices for a cover. -/
theorem sphere_iff_single_core [SecondCountableTopology X]
    {e : EuclideanSpace ℝ (Fin 4) → X} (he : IsOpenEmbedding e) :
    Nonempty (X ≃ₜ S4) ↔
      ∃ f : EuclideanSpace ℝ (Fin 4) → away (e 0),
        IsOpenEmbedding f ∧ (range e)ᶜ ⊆ range (Subtype.val ∘ f) := by
  constructor
  · intro h
    obtain ⟨F⟩ := (punct_iff _).1 h
    refine ⟨F.symm, F.symm.isOpenEmbedding, fun x hx => ?_⟩
    have hx' : x ∈ away (e 0) := by
      rintro (_ : x ∈ {e 0})
      exact hx ⟨0, by aesop⟩
    refine ⟨F ⟨x, hx'⟩, ?_⟩
    simp
  · rintro ⟨f, hf, h⟩
    exact (OpenCell.punct_engulf_iff _).2 (single_core_suffices he f hf h)

end AlgebraicTopology.ChartEngulfing

end

end

end OAI
