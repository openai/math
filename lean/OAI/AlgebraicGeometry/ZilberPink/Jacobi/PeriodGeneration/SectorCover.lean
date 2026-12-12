module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Eff.QE

/-!
# Finite marked cover by sectors

For a hall with coordinates exhibiting it as a semialgebraic space.
Adapts with modifications the good-cover use in
`OAI.NumberTheory.Transcendence.IteratedPeriods.RegularSingularConnection.Step` (cf. `OAI.NumberTheory.Transcendence.Geo.SA.Topology`);
and cf. especially PeriodBounds.GeometricFamilies.Thread on all this.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Geo
variable {H : Hall} {i : FI}

structure Cover (box : H.Pt → i → ℂ) where
  patch : Type
  fin : Finite patch
  U : patch → Set (i → ℂ)
  cover : ∀ x ∈ range box, ∃ j, x ∈ U j
  sa (j) : SA ∅ (fun x => x ∈ U j)
  isOpen (j) : IsOpen (Subtype.val ⁻¹' U j : Set (range box))
  preconnected (j) : IsPreconnected (U j)
  lift : patch → (i → ℂ) → H.Mark
  section_lift (j) : ∀ x ∈ U j, box (H.loc (lift j x)) = x
  continuousOn (j) : ContinuousOn (lift j) (U j)

variable {box : H.Pt → i → ℂ}

private lemma exists_lift [SATopology] (e : IsEmbedding box) (U : Set (i → ℂ))
    (su : U ⊆ range box)
    (sa : SA ∅ (fun x => x ∈ U)) [ContractibleSpace U] :
    ∃ f, ContinuousOn f U ∧ ∀ x ∈ U, box (H.loc (f x)) = x := by
  have := SASpace.subtype sa
  have := (SASpace.bettiRegular ∅ U).slc
  let g : C(U,H.Pt) :=
    ⟨_,e.toHomeomorph.symm.continuous.comp (continuous_inclusion su)⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty U)
  obtain ⟨s,hs⟩ := H.surjective (g x)
  obtain ⟨k,⟨-,hk⟩,-⟩ := H.covering.existsUnique_continuousMap_lifts g x s hs
  let f := Function.extend Subtype.val k (fun _ => s)
  have eq (z : U) : f z.val = k z := Subtype.val_injective.extend_apply ..
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,fun y hy => ?_⟩
  · rw [show U.domRestrict f = k from funext eq]
    exact k.continuous
  · have : H.loc (f y) = g ⟨y,hy⟩ := (congrArg H.loc (eq ⟨y,hy⟩)).trans (congrFun hk _)
    rw [this]
    exact congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨y,su hy⟩)

lemma cover (e : IsEmbedding box) (sa : SA ∅ (fun x => x ∈ range box)) :
    Nonempty (Cover box) := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  have := SASpace.subtype sa
  obtain ⟨n,V,h⟩ := SATopology.exists_good_cover ∅ (range box)
  let J := {k // (V k).Nonempty}
  let U (j : J) := Subtype.val '' V j.val
  have sa' (j) : SA ∅ (fun x => x ∈ U j) := by
    have := h.sa j.val
    change SA ∅ (fun x => ∃ y ∈ V j.val, y.val = x)
    sadef
  have ct (j) : ContractibleSpace (U j) := by
    have := (h.contractible j.val j.property).space
    exact (IsEmbedding.subtypeVal.homeomorphImage _).symm.contractibleSpace
  choose f c hx using fun j =>
    exists_lift e (U j) (image_subset_iff.mpr (fun x _ => x.property)) (sa' j)
  refine ⟨⟨J, inferInstance, U, ?_, sa', ?_, ?_, f, hx, c⟩⟩
  · intro x hx
    obtain ⟨k,hk⟩ := h.cover ⟨x,hx⟩
    exact ⟨⟨k,_,hk⟩,_,hk,rfl⟩
  · intro j
    rw [show Subtype.val ⁻¹' U j = V j.val from preimage_image_eq _ Subtype.val_injective]
    exact h.isOpen j.val
  · exact fun _ => isPreconnected_iff_preconnectedSpace.mpr inferInstance

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
