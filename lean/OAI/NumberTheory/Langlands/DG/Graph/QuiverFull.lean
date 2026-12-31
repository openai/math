module

public import OAI.NumberTheory.Langlands.DG.Graph.QuiverMap
public import OAI.NumberTheory.Langlands.DG.AtV

/-!
# Forgetting quiver coherence: full, essentially surjective, square-zero kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Graph

variable (Q : Graph) {D : DGCat} {X Y Z : Diag Q.shape D}

/-- A natural transformation in the underlying quiver category lifts. -/
lemma full (a : ∀ i, X.ob i ⟶ Y.ob i)
    (ha : ∀ {i j} (e : Q.edge i j),
      X.arm (Q.arrow_gen e) ≫ a j = a i ≫ Y.arm (Q.arrow_gen e)) :
    ∃ f : X ⟶ Y, ∀ i, atV f i = a i := by
  choose b hb using fun i => D.π_surjective (a i)
  obtain ⟨x,hx⟩ := Q.exists_z_of_comm (f := X) (g := Y) b
    (fun e => by rw [hb,hb,ha])
  exact ⟨(Q.shape ⤇ D).π x, fun i => by rw [atV_π,hx,hb]⟩

open Diag

private lemma zero_rep {f : X ⟶ Y} (hf : ∀ i, atV f i = 0) :
    ∃ x : (Q.shape ⤇ D).Z X Y, (Q.shape ⤇ D).π x = f ∧
      ∀ i : Q.shape.Obj, (vert D i).map x.1 = 0 := by
  obtain ⟨x,e,h⟩ := Q.exists_z_of_π f (fun _ => 0) (fun i => by rw [map_zero,vert_h_map,hf])
  exact ⟨x,e,fun i => congrArg Subtype.val (h i)⟩

lemma comp_zero {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : ∀ i, atV f i = 0) (hg : ∀ i, atV g i = 0) :
    f ≫ g = 0 := by
  obtain ⟨x,rfl,hx⟩ := Q.zero_rep hf
  obtain ⟨y,rfl,hy⟩ := Q.zero_rep hg
  suffices h : (Q.shape ⤇ D).zcomp y x = 0 by rw [← DGCat.π_zcomp,h,map_zero]
  apply Subtype.ext
  change (Q.shape ⤇ D).comp y.1 x.1 = 0
  apply Q.hom_ext
  · intro i
    rw [Strict.map_comp,hx,map_zero,map_zero]
  · intro i j e
    rw [eval_comp_arrow _ x.2.1 (Q.arrow_gen e),hx,hy]
    simp

open Preadditive Category

private lemma retract {f : X ⟶ X} (hf : ∀ i, atV f i = 𝟙 _) :
    f - f ≫ (f - 𝟙 _) = 𝟙 _ := by
  have e : ∀ i, atV (f - 𝟙 _) i = 0 := by simp [hf]
  have h := Q.comp_zero e e
  rw [sub_comp,id_comp,sub_eq_zero] at h
  rw [h,sub_sub_cancel]

lemma isIso {f : X ⟶ Y} (hf : ∀ i, IsIso (atV f i)) : IsIso f := by
  obtain ⟨g,hg⟩ := Q.full (X := Y) (Y := X) (fun i => inv (atV f i)) (by
    intro i j e
    rw [← cancel_epi (atV f i),IsIso.hom_inv_id_assoc,← atV_naturality_assoc]
    simp)
  refine ⟨g - g ≫ (f ≫ g - 𝟙 _), ?_, ?_⟩
  · rw [comp_sub,← assoc]
    apply Q.retract
    simp [hg]
  · rw [sub_comp,assoc,sub_comp,id_comp,assoc]
    rw [← Q.retract (f := g ≫ f) (by simp [hg])]
    simp only [assoc,comp_sub,comp_id]

lemma full_iso (a : ∀ i, X.ob i ≅ Y.ob i)
    (ha : ∀ {i j} (e : Q.edge i j),
      X.arm (Q.arrow_gen e) ≫ (a j).hom = (a i).hom ≫ Y.arm (Q.arrow_gen e)) :
    ∃ f : X ≅ Y, ∀ i, atV f.hom i = (a i).hom := by
  obtain ⟨f,hf⟩ := Q.full (X := X) (Y := Y) (fun i => (a i).hom) ha
  have : IsIso f := Q.isIso fun i => by rw [hf]; infer_instance
  exact ⟨asIso f,hf⟩

end Graph
end OAI.NumberTheory.Langlands.DG
