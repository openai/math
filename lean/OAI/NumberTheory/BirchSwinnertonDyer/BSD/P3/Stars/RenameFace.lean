module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.RenameFun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face

/-!
# Formal faces along a relabeling

Restrict `FaceLimit` along an embedding relabeling the axes.
Assume the domain allows every axis mapping to an allowed axis.
Window span bound and palette can shrink.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits
universe v u

variable {ι κ G : Type} {p : Aster ι G → Prop} {q : Aster κ G → Prop}

lemma Domain.full {b : Base κ G} (d : Domain b q) (e : ι ↪ κ) :
    Domain (b.pull e) (fun A => q (A.rename e)) := by
  obtain ⟨ℓ,pos,cases⟩ := d
  rcases cases with rfl | ⟨k,le,rfl⟩
  · simp only [b.valid_rename]; exact .long _
  · simp only [b.short_rename]; exact .short _ (pos.trans_le le)

variable [Group G] {C : Type u} [Category.{v} C] {b : Base κ G}

namespace Renaming

/-- In the full pullback, every test on a mapped face
can be reached up to preorder equivalence. -/
lemma exists_preimage (e : ι ↪ κ) (d : Domain b q)
    {I : Finset ι} (A : Subtype q) (h : A.val.face = I.map e) :
    ∃ B, B.val.face = I ∧ (full q e).star B ≤ A ∧ A ≤ (full q e).star B := by
  have hs : (A.val.face : Set κ) ⊆ Set.range e := by
    rw [h]
    intro j hj
    obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i,rfl⟩
  have hv : q ((A.val.pull e hs).rename e) := by
    obtain ⟨_,_,rfl|⟨_,_,rfl⟩⟩ := d
    · rw [b.valid_rename]; exact Base.Valid.pull e hs A.property
    · rw [b.short_rename]; exact Base.Short.pull e hs A.property
  refine ⟨⟨A.val.pull e hs,hv⟩,?_,A.val.rename_pull_iso e hs⟩
  apply Finset.map_injective e
  exact (A.val.map_pull_face e hs).trans h

end Renaming

namespace FaceCone.Complete

variable {X : Subtype q ⥤ C} {D : Finset κ ⥤ C} {c : FaceCone X D}

/-- Preserve completeness if a renaming is essentially surjective
on each face. -/
lemma rename_of_surj (h : c.Complete) (R : Renaming p q)
    {b' : Base ι G} (dp : Domain b' p) (sx : Subdivision X)
    (surj : ∀ ⦃I : Finset ι⦄ (A : Subtype q), A.val.face = I.map R.e →
      ∃ B, B.val.face = I ∧ R.star B ≤ A ∧ A ≤ R.star B) :
    (c.rename R).Complete := by
  refine (c.rename R).complete_of_here dp (sx.rename R) ?_
  intro I
  have k := h.here (I.map R.e)
  constructor
  · intro Z f g w
    change Z ⟶ D.obj (I.map R.e) at f g
    apply k.hom_ext
    intro A ha
    obtain ⟨B,hb,le,_⟩ := surj A ha
    have hb' : (R.star B).val.face = I.map R.e := congrArg (Finset.map R.e) hb
    rw [← (c.here _).w (homOfLE le) hb' ha, ← Category.assoc, ← Category.assoc g]
    exact congrArg (· ≫ X.map (homOfLE le)) (w B hb)
  · intro Z x
    choose back face lo hi using @surj I
    let p' (A : Subtype p) (ha : A.val.face = I) : Z ⟶ X.obj (R.star A) := x.proj A ha
    have w {A B : Subtype p} (ha : A.val.face = I) (hb : B.val.face = I)
        (le : R.star A ≤ R.star B) :
        p' A ha ≫ X.map (homOfLE le) = p' B hb :=
      x.w (homOfLE (R.star_le_star.mp le)) ha hb
    obtain ⟨f,hf⟩ := k.liftExists (U := Z) {
      proj := fun A h => p' (back A h) (face A h) ≫ X.map (homOfLE (lo A h))
      w := by
        intro A B g ha hb
        have le := ((lo A ha).trans g.le).trans (hi B hb)
        rw [← w (face A ha) (face B hb) le,Category.assoc,Category.assoc]
        rw [← X.map_comp,← X.map_comp]; rfl
    }
    refine ⟨f, fun B hb => ?_⟩
    have hb' : (R.star B).val.face = I.map R.e := congrArg (Finset.map R.e) hb
    exact (hf _ hb').trans (w _ hb _)

lemma rename (h : c.Complete) (R : Renaming p q)
    {b' : Base ι G} (dp : Domain b' p) (dq : Domain b q)
    (axes : b'.axes = R.e ⁻¹' b.axes)
    (sx : Subdivision X) : (c.rename R).Complete := by
  let S := Renaming.full q R.e
  have k := h.rename_of_surj S (dq.full R.e) sx (fun _ => Renaming.exists_preimage _ dq)
  exact ((c.rename S).complete_reduce_iff dp (dq.full R.e) (fun _ hx => R.valid hx)
    (sx.rename S) axes).mpr k

end FaceCone.Complete

namespace FaceLimit

variable [HasZeroMorphisms C] {X : Subtype q ⥤ C} {b' : Base ι G}

/-- Restrict a limiting cone along an axes embedding. -/
def rename (F : FaceLimit X) (R : Renaming p q)
    (dp : Domain b' p) (dq : Domain b q)
    (axes : b'.axes = R.e ⁻¹' b.axes)
    (sx : Subdivision X) : FaceLimit (R.stars ⋙ X) where
  diagram := R.faces ⋙ F.diagram
  proj A h := F.proj (R.star A) (Finset.map_subset_map.mpr h)
  __ := (F.complete.rename R dp dq axes sx).toFaceLimit

variable (F : FaceLimit X) (R : Renaming p q)
variable (dp : Domain b' p) (dq : Domain b q)
variable (axes : b'.axes = R.e ⁻¹' b.axes)
variable (sx : Subdivision X)

lemma map_rename {Y : Subtype q ⥤ C} (G : FaceLimit Y)
    (sy : Subdivision Y) (η : X ⟶ Y) :
    (F.rename R dp dq axes sx).map (G.rename R dp dq axes sy)
      (Functor.whiskerLeft R.stars η) =
      Functor.whiskerLeft R.faces (F.map G η) := by
  refine NatTrans.ext (funext fun I => (G.rename R dp dq axes sy).hom_ext ?_)
  intro A ha
  exact ((F.rename ..).map_app_proj (G.rename ..) _ I A ha.ge).trans
    (F.map_app_proj G η _ _ _).symm

end FaceLimit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
