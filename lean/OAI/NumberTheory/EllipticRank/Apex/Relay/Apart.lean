module
public import OAI.NumberTheory.EllipticRank.ANG.Crossing

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set ANG

variable {ι : Type} [Fintype ι]

private def SplitOn (f : Face ι) (j : Sector ι) :=
  j.carrier ⊆ side f ∨ j.carrier ⊆ side (-f)

private lemma mesh_tiles (k : Sector ι) (D : Finset (Face ι)) :
    ∃ S : Finset (Sector ι), Apart S id ∧
      (∀ p ∈ k.cone, ∃ j ∈ S, p ∈ j.cone) ∧
      ∀ j ∈ S, j ≤ k ∧ ∀ f ∈ D, SplitOn f j := by
  induction D using Finset.cons_induction generalizing k with
  | empty =>
    exact ⟨{k}, by simp [Apart], by simp, by simp⟩
  | cons f D nf ih =>
    by_cases a : SplitOn f k
    · obtain ⟨T,h,c,t⟩ := ih k
      refine ⟨T,h,c,fun j m => ⟨(t j m).1, ?_⟩⟩
      rw [Finset.forall_mem_cons]
      exact ⟨a.imp (fun u _ hx => u ((t j m).1 hx)) (fun u _ hx => u ((t j m).1 hx)), (t j m).2⟩
    obtain ⟨s⟩ : Nonempty (Split k f) := by
      cases slice k f with
      | all h => exact False.elim (a (.inl h))
      | none _ h => exact False.elim (a (.inr h))
      | split s => exact ⟨s⟩
    obtain ⟨L,al,cl,hl⟩ := ih s.l
    obtain ⟨R,ar,cr,hr⟩ := ih s.r
    refine ⟨L ∪ R, ?_, ?_, ?_⟩
    · have d : Disjoint (interior s.l.cone) (interior s.r.cone) :=
        Set.disjoint_left.mpr fun p hp hq => (side_strict s.ne s.low hp).not_ge
          (by simpa using side_cone s.high (interior_subset hq))
      intro i m j n h
      rcases Finset.mem_union.mp m with ml|mr <;> rcases Finset.mem_union.mp n with nl|nr
      · exact al i ml j nl h
      · exact (slope_disjoint d).mono (interior_mono (hl i ml).1) (interior_mono (hr j nr).1)
      · exact (slope_disjoint d.symm).mono (interior_mono (hr i mr).1) (interior_mono (hl j nl).1)
      · exact ar i mr j nr h
    · rintro _ ⟨r,hr,x,hx,rfl⟩
      rcases le_total (f (dir x)) 0 with lt|ge
      · obtain ⟨j,m,n⟩ := cl _ ⟨r,hr,x,s.left.symm.subset ⟨hx,lt⟩,rfl⟩
        exact ⟨j,Finset.mem_union_left _ m,n⟩
      · obtain ⟨j,m,n⟩ := cr _ ⟨r,hr,x,s.right.symm.subset ⟨hx,(mem_side_neg _).mpr ge⟩,rfl⟩
        exact ⟨j,Finset.mem_union_right _ m,n⟩
    · intro j m
      rw [Finset.forall_mem_cons]
      rcases Finset.mem_union.mp m with n|n
      · exact ⟨(hl j n).1.trans s.l_le,.inl (fun _ h => s.low ((hl j n).1 h)),(hl j n).2⟩
      · exact ⟨(hr j n).1.trans s.r_le,.inr (fun _ h => s.high ((hr j n).1 h)),(hr j n).2⟩

/-- Arrange by faces so mesh pieces are inside or outside (up to boundary). -/
lemma mesh_sector (k : Sector ι) {Z : Type} [Finite Z] (L : Z → Sector ι) :
    ∃ S : Finset (Sector ι), Apart S id ∧
      (∀ p ∈ k.cone, ∃ j ∈ S, p ∈ j.cone) ∧
      ∀ j ∈ S, ∀ z, Facing j (L z) := by
  let := Fintype.ofFinite Z
  obtain ⟨S,h,c,t⟩ := mesh_tiles k (Finset.univ.biUnion fun z => (L z).faces)
  refine ⟨S,h,c,fun j m z => or_iff_not_imp_right.mpr fun e => ?_⟩
  obtain ⟨p,hp,hq⟩ := Set.not_disjoint_iff.mp e
  refine fun x hx => Sector.mem_iff_faces.mpr fun f n => ?_
  rcases (t j m).2 f (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,n⟩) with l|r
  · exact l hx
  have ne : f ≠ 0 := by rintro rfl; simp at n
  exact False.elim ((side_strict (neg_ne_zero.mpr ne) r hp).not_ge
    (by simpa using Sector.facets_le hq _ n))

end OAI.NumberTheory.EllipticRank.Apex
