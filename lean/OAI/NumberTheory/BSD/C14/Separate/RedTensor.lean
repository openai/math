module

public import OAI.NumberTheory.BSD.C03.Place.Defs
public import OAI.NumberTheory.BSD.Cat.NCyl
import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.Cyl

/-!
# Reduction of a nonempty finite tensor

The common projection of the tensor to the tensor of reductions
has kernel the ideal. Gives a canonical isomorphism.
-/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj
namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} [A.Tensor] (v : A.BarePlace) [v.IsMonoidal]
variable {ι : Type*} [Finite ι]

lemma ideal_tensor (t : ℝ) (X : ι → A.C.Obj) (i : ι) :
    v.ideal t (tensor X) = Obj.cyl X i (v.ideal t (X i)) := by
  apply (tensorSplit i X).hom_map_inj
  rw [v.map_ideal t (tensorSplit i X).bijective.2, ideal_tens, map_tensorSplit_cyl, tensRight_cut]

variable [Nonempty ι]

lemma ker_tensor_proj (t : ℝ) (X : ι → A.C.Obj) :
    (Hom.tensor fun i => v.proj t (X i)).ker = v.ideal t (tensor X) := by
  cases nonempty_fintype ι
  rw [Hom.ker_tensor_of_surjective (fun i => v.proj_surjective t (X i)),
    Cut.crossMany_eq_sup_cyl]
  simp only [ker_proj, ← ideal_tensor, Finset.sup_const Finset.univ_nonempty]

def redTensor (t : ℝ) (X : ι → A.C.Obj) :
    (v.red t).obj (tensor X) ≅ₒ tensor (fun i => (v.red t).obj (X i)) :=
  Hom.quotIso _ (Hom.tensor_surjective fun i => v.proj_surjective t (X i))
    (v.ker_tensor_proj t X)

lemma redTensor_proj (t : ℝ) (X : ι → A.C.Obj) (x) :
    v.redTensor t X (v.proj t _ x) = (Hom.tensor fun i => v.proj t (X i)) x :=
  Hom.quotIso_proj ..

lemma redTensor_comp_proj (t : ℝ) (X : ι → A.C.Obj) :
    (v.redTensor t X).hom ∘ₒ v.proj t _ = Hom.tensor (fun i => v.proj t (X i)) :=
  Hom.ext (v.redTensor_proj t X)

lemma redTensor_natural (t : ℝ) {X Y : ι → A.C.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    (v.redTensor t Y).hom ∘ₒ (v.red t).map (Hom.tensor f) =
      (Hom.tensor fun i => (v.red t).map (f i)) ∘ₒ (v.redTensor t X).hom := by
  apply (Hom.cancel_right (v.proj_surjective t _)).mp
  rw [Hom.assoc, Hom.assoc, redTensor_comp_proj, red_map_comp_proj,
      ← Hom.assoc, redTensor_comp_proj, Hom.tensor_comp_tensor, Hom.tensor_comp_tensor]
  simp only [red_map_comp_proj]

end OAI.NumberTheory.BSD.AC.BarePlace
