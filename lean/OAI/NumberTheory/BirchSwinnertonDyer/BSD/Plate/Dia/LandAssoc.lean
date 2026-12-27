module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Land
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Assoc

/-!
# Graph, projections, tensor constraints on diagrams
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open CategoryTheory
open ProdCat hiding associator

universe v u
variable {C : Type u} [Category.{v} C] [ProdCat C]
variable {X Y U V : C} {D E : Dia C}

private lemma assocP₂ (X U V : C) :
    (ProdCat.associator X U V).hom ≫ snd _ _ = pm (snd X U) (𝟙 V) :=
  ProdCat.ext (by simp) (by simp)

private lemma assocP₁ (U V X : C) :
    (ProdCat.associator U V X).hom ≫ pm (𝟙 U) (fst _ _) = fst _ _ :=
  ProdCat.ext (by simp) (by simp)

namespace Land

lemma assoc_pr₂ (X : C) (D E : Dia C) :
    (associator (of X) D E).hom ≫ᵈ pr₂ X (D.tensor E) = (pr₂ X D).tensorRight E := by
  apply Hom.ext
  funext ⟨⟨i,j⟩,k⟩
  simp +instances [DMat.seq_apply,associator_hom,pr₂_row,DMat.tensor_id_right]
  erw [assocP₂]
  rfl

lemma assoc_pr₁ (D E : Dia C) (X : C) :
    (associator D E (of X)).hom ≫ᵈ (pr₁ E X).tensorLeft D = pr₁ (D.tensor E) X := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply,associator_hom,pr₁_row,DMat.tensor_id_left]
  erw [assocP₁]
  rfl


private lemma graphAssoc (x : U ⟶ X) (V : C) :
    pm (fork x (𝟙 U)) (𝟙 V) ≫ (ProdCat.associator X U V).hom =
      fork (fst U V ≫ x) (𝟙 _) :=
  ProdCat.ext (by simp) (ProdCat.ext (by simp) (by simp))

lemma graph_wr (a : D.Land X) (E : Dia C) :
    (a.wr E).graph = a.graph.tensorRight E ≫ᵈ (associator (of X) D E).hom := by
  apply Hom.ext
  funext ⟨i,j⟩
  simp +instances [DMat.seq_apply,associator_hom,graph_row,DMat.tensor_id_right]
  erw [graphAssoc]
  rfl

lemma over_braid (a : D.Land X) (E : Dia C) :
    Over (a.wr E) (a.wl E) (braiding D E).hom := by
  intro i
  rw [braiding_hom]
  apply Word.All.zsmul
  exact .single (swap_snd_assoc _ _ _)

private lemma diagSwap (X : C) :
    diag X ≫ swap X X = diag X :=
  ProdCat.ext (by simp) (by simp)

lemma self_graph_braid (X : C) :
    (self X).graph ≫ᵈ (braiding (of X) (of X)).hom = (self X).graph := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply,self_graph_row,braiding_hom,deg_of]
  erw [diagSwap]
  rfl

lemma over_graph (a : D.Land X) (b : D.Land Y) :
    Over a (a.wl (of Y)) b.graph := by
  intro i
  rw [graph_row]
  exact .single (fork_snd_assoc (b.π i) (𝟙 _) _ |>.trans (Category.id_comp _))

end Land
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
