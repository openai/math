module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.EquivDefs

/-!
# Full faithfulness and equivalence from subobject data

If an exact functor transports the full subobject lattices bijectively on a
subquotient-dense additive family, then on every object. It is then fully faithful;
if the transported family is subquotient-dense in the target, it is an equivalence.
Also separate injectivity and surjectivity results.
-/

public section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac} [Abel D] [Abel E]
  {H : AF D E}

namespace Exact

theorem faithful_of_sub_injective (eH : H.Exact)
    (h : ∀ Y, Function.Injective (H.sub (X := Y))) :
    H.Faithful := by
  rw [AF.faithful_iff]
  intro X Y f hf
  have he : f.range = ⊥ := h Y (by rw [eH.sub_range, hf]; simp)
  refine Mor.ext fun x => ?_
  have : f x ∈ f.range := ⟨_,rfl⟩
  simpa [he]

theorem full_of_sub_bijective (eH : H.Exact)
    (h : ∀ Y, Function.Bijective (H.sub (X := Y))) :
    H.Full := by
  intro X Y f
  -- Lift the graph to a subobject on the biproduct.
  let g := bip.lift (aid _) f ≫ₐ (H.bipIso X Y).inv
  have hg : g.Monic := (bip.monic_graph f).seq (H.bipIso X Y).inv_monic
  obtain ⟨s, hs⟩ := (h _).2 g.range
  let e : IsoA (H s.obj) (H X) := (eH.map_monic s.incl_monic).iso hg hs
  have he : H.map s.incl = e.hom ≫ₐ g := (Mor.Monic.iso_hom ..).symm
  have h1 : H.map (s.incl ≫ₐ bip.fst) = e.hom := by rw [map_seq,he]; simp [g]
  have h2 : H.map (s.incl ≫ₐ bip.snd) = e.hom ≫ₐ f := by rw [map_seq,he]; simp [g]
  -- Its first projection is an isomorphism (after H, so before H).
  have hi : (s.incl ≫ₐ bip.fst).IsIso :=
    (eH.faithful_of_sub_injective (fun Y => (h Y).1)).of_map_isIso (by
      rw [h1]; exact e.hom_isIso)
  refine ⟨hi.iso.inv ≫ₐ (s.incl ≫ₐ bip.snd), ?_⟩
  apply e.hom_epic.cancel.mp
  rw [← h2, ← h1, ← map_seq]
  change H.map (hi.iso.hom ≫ₐ hi.iso.inv ≫ₐ _) = _
  rw [IsoA.hom_inv_seq]

theorem essSurj_of_sub_surjective (eH : H.Exact)
    (h : ∀ Y, Function.Surjective (H.sub (X := Y)))
    (d : H.SubquotDense) :
    H.EssSurj := by
  intro Z
  obtain ⟨Y, U, i, p, hi, hp⟩ := d Z
  obtain ⟨s, hs⟩ := h _ i.range
  let e : IsoA (H s.obj) U := (eH.map_monic s.incl_monic).iso hi hs
  obtain ⟨t, ht⟩ := h _ (e.hom ≫ₐ p).ker
  rw [← t.ker_proj, eH.sub_ker] at ht
  exact ⟨t.quot, ⟨(eH.map_epic t.proj_epic).iso (e.hom_epic.seq hp) ht⟩⟩

end Exact

namespace SubquotDense

variable {F : AF C D} (d : F.SubquotDense)

include d

theorem sub_injective (eH : H.Exact)
    (h : ∀ X, Function.Injective (H.sub (X := F X))) (Y) :
    Function.Injective (H.sub (X := Y)) := by
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  intro a b e
  exact hp.pull_injective <| hi.push_injective <| h X <| by
    rw [eH.sub_push, eH.sub_push, eH.sub_pull, eH.sub_pull, e]

theorem sub_surjective (eH : H.Exact)
    (h : ∀ X, Function.Surjective (H.sub (X := F X))) (Y) :
    Function.Surjective (H.sub (X := Y)) := by
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  intro a
  obtain ⟨s,hs⟩ := h X ((H.map i).push ((H.map p).pull a))
  refine ⟨p.push (i.pull s), ?_⟩
  rw [eH.sub_push, eH.sub_pull, hs, (eH.map_monic hi).pull_push, (eH.map_epic hp).push_pull]

theorem sub_bijective (eH : H.Exact)
    (h : ∀ X, Function.Bijective (H.sub (X := F X))) (Y) :
    Function.Bijective (H.sub (X := Y)) :=
  ⟨d.sub_injective eH (fun X => (h X).1) Y, d.sub_surjective eH (fun X => (h X).2) Y⟩

theorem faithful (eH : H.Exact)
    (h : ∀ X, Function.Injective (H.sub (X := F X))) :
    H.Faithful := eH.faithful_of_sub_injective (d.sub_injective eH h)

theorem full (eH : H.Exact)
    (h : ∀ X, Function.Bijective (H.sub (X := F X))) :
    H.Full := eH.full_of_sub_bijective (d.sub_bijective eH h)

theorem of_iso {G : AF C D} (a : AI F G) : G.SubquotDense := by
  intro Y
  obtain ⟨X,U,i,p,hi,hp⟩ := d Y
  exact ⟨X,U,_,p,hi.seq (a.app X).hom_monic,hp⟩

omit d in
theorem of_seq {B : Ac} {P : AF B C} (dc : (P.seq F).SubquotDense) : F.SubquotDense := by
  intro Y
  obtain ⟨X,U,i,p,hi,hp⟩ := dc Y
  exact ⟨P X,U,i,p,hi,hp⟩

theorem isEquiv (eH : H.Exact)
    (h : ∀ X, Function.Bijective (H.sub (X := F X)))
    (dc : (F.seq H).SubquotDense) :
    H.IsEquiv :=
  ⟨d.full eH h, d.faithful eH fun X => (h X).1,
    eH.essSurj_of_sub_surjective (d.sub_surjective eH fun X => (h X).2) dc.of_seq⟩

end SubquotDense
end OAI.NumberTheory.Langlands.AF
