module

public import OAI.NumberTheory.Langlands.AG.BlowupBasic
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.IsoAbove
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Blowup over the free locus -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.IsBlowup
open Space

variable {k : Type} [Field k] [ChartedAPI k] {X Y : Space k}
  {I : QIdeal X} {f : Y ⟶ X} (h : IsBlowup I f)

include h

lemma free : IsoAbove f I.good := by
  rw [IsoAbove.iff_isIso]
  have ho := openImm_onSet I.isOpen_good
  apply h.base_good ((X.onSet I.good).isPullback_preimage f)
    (h.target.openImm ho) (h.domain.openImm (ho.base ((X.onSet I.good).isPullback_preimage f).flip))
  rw [range_ptMap_onSet]

lemma dense_preimage {U : Set X.Pt} (hu : Dense U) : Dense (ptMap f ⁻¹' U) := by
  let Z := X.onSet I.good
  let g := (Z.preimage f).ι
  have sq := Z.isPullback_preimage f
  have : IsIso (Z.preimageMap f) := IsoAbove.iff_isIso.mp h.free
  have o : OpenImm (g ≫ f) := by
    rw [sq.w]
    exact (OpenImm.of_isIso _).comp (openImm_onSet I.isOpen_good)
  have d : DenseRange (ptMap g) := by
    change Dense (Set.range (ptMap (Y.onSet (ptMap f ⁻¹' I.good)).ι))
    rw [range_ptMap_onSet, ← QIdeal.good_pull]
    exact h.dense
  have e : Dense (ptMap g ⁻¹' (ptMap f ⁻¹' U)) := by
    rw [← Set.preimage_comp,← ptMap_comp']
    exact hu.preimage o.isOpenMap
  intro y
  refine d.induction_on y isClosed_closure ?_
  intro x
  change x ∈ ptMap g ⁻¹' closure (ptMap f ⁻¹' U)
  exact closure_minimal (Set.preimage_mono subset_closure)
    (isClosed_closure.preimage (continuous_ptMap g)) (e x)

end OAI.NumberTheory.Langlands.AG.IsBlowup
