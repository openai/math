module

public import OAI.GeometricTopology.FaceAttachment.Gluing

namespace OAI

@[expose] public section

/-! Products of ball pairs with specified faces. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology
namespace BallFace
open scoped unitInterval
variable {X Y Z : Type}
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 [T2Space X] [T2Space Y] [T2Space Z]
 {n m k : ℕ}
 {U A C E : Set X}
 {V B D F : Set Y}
 {R G H L : Set Z}

omit [T2Space X] [T2Space Y] [T2Space Z] in
/-- swaps and reassociation for certificates -/
lemma prodAssoc_image (U : Set X) (V : Set Y) (R : Set Z) :
  Homeomorph.prodAssoc X Y Z '' ((U ×ˢ V) ×ˢ R) = U ×ˢ (V ×ˢ R) := by
 rw[Homeomorph.image_eq_preimage_symm]
 ext; exact and_assoc
omit [T2Space X] [T2Space Y] [T2Space Z] in
lemma prodAssoc_symm_image (U : Set X) (V : Set Y) (R : Set Z) :
  (Homeomorph.prodAssoc X Y Z).symm '' (U ×ˢ (V ×ˢ R)) = (U ×ˢ V) ×ˢ R := by
 rw[Homeomorph.image_eq_preimage_symm]
 ext; exact and_assoc.symm
omit [T2Space X] [T2Space Y] in
lemma prodComm_image (U : Set X) (V : Set Y) :
  Homeomorph.prodComm X Y '' (U ×ˢ V) = V ×ˢ U := by
 rw[Homeomorph.image_eq_preimage_symm]
 ext; exact and_comm

lemma prod_left (p : BallFace m V B D F) (w : BallPair n U A) :
    BallFace (n+m) (U ×ˢ V) (U ×ˢ B)
       (A ×ˢ V ∪ U ×ˢ D) (A ×ˢ B ∪ U ×ˢ F) := by
 let i := EmbeddedArc.unitInterval
 let J : Set I := univ
 have q := prism (w.prod p.face) i
 let H := Homeomorph.prodAssoc X Y I
 have r := q.image _ H.continuous.continuousOn H.injective.injOn
 dsimp only [H] at r
 rw [union_prod, union_prod] at r
 simp only [image_union, prodAssoc_image] at r
 obtain ⟨a, e, d, g⟩ := p.align i
 let f := CompactGraph.refl w.compact
 have b := e.matches

 have t : f.Matches A A := fun _ _ h => (CompactGraph.ofInjection_iff.mp h).2 ▸ Iff.rfl
 rw [union_left_comm,←prod_union] at r
 let S := Set.prod_mono (show U ⊆ U from Subset.rfl) p.face_sub
 let l := f.prod a
 exact r.copy l.symm S (union_subset (prod_mono w.1 Subset.rfl) (prod_mono Subset.rfl p.swap_faces.face_sub))
   (union_subset (prod_mono w.1 p.face_sub) (prod_mono Subset.rfl (p.face.1.trans p.face_sub)))
   (l.matchesSymm (f.matchesTensor a f.matches_all b))
   (l.matchesSymm (l.matchesUnion (f.matchesTensor a t a.matches_all) (f.matchesTensor a f.matches_all d)))
   (l.matchesSymm (l.matchesUnion (f.matchesTensor a t b) (f.matchesTensor a f.matches_all g)))

lemma prod_right (p : BallFace n U A C E) (w : BallPair m V B) :
   BallFace (n+m) (U ×ˢ V) (A ×ˢ V)
      (U ×ˢ B ∪ C ×ˢ V) (A ×ˢ B ∪ E ×ˢ V) := by
 let f := Homeomorph.prodComm Y X
 have h := (p.prod_left w).image _ f.continuous.continuousOn f.injective.injOn
 simpa only [f, image_union, prodComm_image, add_comm m n] using h

lemma triple_prod (p : BallPair n U A) (q : BallPair m V B) (w : BallFace k R G H L) :
   let O := (U ×ˢ B) ×ˢ R ∪ (U ×ˢ V) ×ˢ G
   let N := (A ×ˢ V) ×ˢ R ∪ (U ×ˢ V) ×ˢ H
   BallFace (n+m+k) ((U ×ˢ V) ×ˢ R) O N (O ∩ N) := by
 let f := (Homeomorph.prodAssoc X Y Z).symm
 have s := ((w.swap_faces.prod_left q).swap_faces.prod_left p)
 have t := s.image _ f.continuous.continuousOn f.injective.injOn
 rw [←t.seam] at t
 simpa only [f, image_union, prod_union, prodAssoc_symm_image, add_assoc] using t

end BallFace

end GeometricTopology

end

end

end OAI
