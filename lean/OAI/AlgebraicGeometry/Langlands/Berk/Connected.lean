module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Clopen
public import Mathlib.Topology.Connected.LocallyConnected

import OAI.AlgebraicGeometry.Langlands.Affinoid.Rational
import OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom.DomainTopology
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.FiniteSurj

/-!
# Connectedness of the spectrum
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Berk

open Affinoid Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

variable (K)
include K


lemma preconnectedSpace_iff : PreconnectedSpace (Berk A) ↔
    ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h e he
    have he' : Indicator {x : Berk A | x e ≠ 0} e := ⟨he, fun _ => Iff.rfl⟩
    rcases h _ he'.isClopen with h|h <;> rw [h] at he'
    · exact .inl (he'.eq_zero K)
    · exact .inr (he'.eq_one K)
  · intro h U hu
    obtain ⟨e,he⟩ := exists_indicator K hu
    rcases h _ he.idem with rfl|rfl
    · exact .inl (by ext; simp [he.mem])
    · exact .inr (by ext; simp [he.mem])

variable (A) in
lemma connectedSpace [IsDomain A] : ConnectedSpace (Berk A) where
  toPreconnectedSpace := (preconnectedSpace_iff K).mpr fun _ he => by
    refine or_iff_not_imp_left.mpr fun hn => ?_
    exact mul_left_cancel₀ hn (he.eq.trans (mul_one _).symm)
  toNonempty := nonempty K _


lemma isClopen_connectedComponent (x : Berk A) : IsClopen (connectedComponent x) := by
  have := isNoetherianRing K A
  let S := {e | IsIdempotentElem e ∧ x e = 0}
  have fg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp fg
  let V := ⋂ e ∈ s, {y : Berk A | y e ≠ 0}ᶜ
  have hv : IsClopen V := by
    apply isClopen_biInter_finset
    intro e he
    exact (Indicator.isClopen ⟨(hs he).1, fun _ => Iff.rfl⟩).compl
  have hx : x ∈ V := mem_iInter₂.mpr fun _ he h => h (hs he).2
  have hv' : V ⊆ connectedComponent x := by
    rw [connectedComponent_eq_iInter_isClopen]
    intro y hy
    have hle : Ideal.span S ≤ RingHom.ker (y.val K) := by
      rw [show Ideal.span S = Ideal.span s from hspan]
      exact Ideal.span_le.mpr fun e he => (y.val_eq_zero K e).mpr
        (not_not.mp (mem_iInter₂.mp hy e he))
    apply mem_iInter.mpr
    rintro ⟨U,hU,hxU⟩
    obtain ⟨e,he⟩ := exists_indicator K hU.compl
    have heS : e ∈ S := ⟨he.idem, not_not.mp fun hn => (he.mem x).mpr hn hxU⟩
    by_contra hn
    exact (he.mem y).mp hn ((y.val_eq_zero K _).mp (hle (Ideal.subset_span heS)))
  rwa [Subset.antisymm (hv.connectedComponent_subset hx) hv']


lemma exists_connected_region {x : Berk A} {U : Set (Berk A)} (hu : U ∈ nhds x) :
    ∃ V ∈ nhds x, IsRegion K V ∧ IsConnected V ∧ V ⊆ U := by
  obtain ⟨W,hw,⟨B,f,hf⟩,hwu⟩ := exists_region K hu
  obtain ⟨y,rfl⟩ := hf.surj (mem_of_mem_nhds hw)
  have hc := isClopen_connectedComponent K y
  exact ⟨_, hf.image_mem_nhds hw (hc.isOpen.mem_nhds mem_connectedComponent),
    hf.image_isRegion (isRegion_clopen K hc),
    isConnected_connectedComponent.image _ (continuous_map f).continuousOn,
    image_subset_iff.mpr (fun z _ => hwu (hf.mem z))⟩

variable (A) in
lemma locallyConnectedSpace : LocallyConnectedSpace (Berk A) := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hu
  obtain ⟨V,hv,-,hc,hvu⟩ := exists_connected_region K hu
  exact ⟨V,hv,hc.isPreconnected,hvu⟩

end OAI.AlgebraicGeometry.Langlands.Berk
