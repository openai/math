module

public import OAI.NumberTheory.Langlands.AG.EQC.Tensor
public import OAI.NumberTheory.Langlands.AG.WordTensor

/-!
# Equivariant tensor words
-/

@[expose] public noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.EQC

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y}
variable {ι : Type}

@[instance_reducible] def word (M : ι → EQC G) (l : List ι) : EQC G where
  val := QC.word (fun i => (M i).val) l
  act h := WordTensor.map (fun i => (M i).act h) l
  act_bij h := by
    induction l with
    | nil => exact Function.bijective_id
    | cons i l ih => exact TensorProduct.map_bijective ((M i).act_bij h) ih
  act_act h j k e _ := by
    apply LinearMap.congr_fun (f := (WordTensor.map _ _).comp (WordTensor.map _ _))
    rw [← WordTensor.map_comp]
    congr 1
    exact funext fun i => LinearMap.ext ((M i).act_act h j k e)
  map_act {A B} {_ _ _ _ _ _} φ h j hx hy e _ := LinearMap.congr_fun
    (show (WordTensor.map (fun i => (M i).val.mapL φ hy) l).comp
        (WordTensor.map (fun i => (M i).act h) l) =
      (WordTensor.map (fun i => (M i).act j) l).comp
        (WordTensor.map (fun i => (M i).val.mapL φ hx) l) from by
      rw [← WordTensor.map_comp, ← WordTensor.map_comp]
      congr 1
      exact funext fun i => LinearMap.ext ((M i).map_act _ _ _ _ _ e)) _

lemma word_val (M : ι → EQC G) (l) :
    (word M l).val = QC.word (fun i => (M i).val) l := rfl

lemma word_nil (M : ι → EQC G) : word M [] = unit G := rfl

lemma word_cons (M : ι → EQC G) (i l) :
    word M (i::l) = tensor (M i) (word M l) := rfl

lemma word_pull {f : X ⟶ Y} (g : GD.Map G H f) (M : ι → EQC H) (l) :
    (pull g).obj (word M l) = word (fun i => (pull g).obj (M i)) l := rfl

variable {M N : ι → EQC G}

def wordHom (f : ∀ i, M i ⟶ N i) (l) : word M l ⟶ word N l :=
  ⟨QC.wordHom (fun i => (f i).hom) l, fun {_ x y _} h _ => LinearMap.congr_fun
    (show (WordTensor.map (fun i => (f i).hom.appL y) l).comp
        (WordTensor.map (fun i => (M i).act h) l) =
      (WordTensor.map (fun i => (N i).act h) l).comp
        (WordTensor.map (fun i => (f i).hom.appL x) l) from by
      rw [← WordTensor.map_comp, ← WordTensor.map_comp]
      congr 1
      exact funext fun i => LinearMap.ext ((f i).app_act h)) _⟩

lemma wordHom_nil (f : ∀ i, M i ⟶ N i) : wordHom f [] = 𝟙 (unit G) := rfl

lemma wordHom_cons (f : ∀ i, M i ⟶ N i) (i l) :
    wordHom f (i::l) = tensorHom (f i) (wordHom f l) := rfl

end OAI.NumberTheory.Langlands.AG.EQC
