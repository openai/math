module

public import OAI.NumberTheory.BSD.C11.C.GrLim.Tensor
import OAI.NumberTheory.BSD.Cat.NaryBasic
import OAI.NumberTheory.BSD.Cat.NExact
import OAI.NumberTheory.BSD.Cat.NAdd
import OAI.NumberTheory.BSD.Cat.Exact

/-! # Pointwise tensor operations -/

public section
namespace OAI.NumberTheory.BSD.C11

open ShaFiniteness Stage Obj
open Function (Surjective)

variable {C : Stage} [C.Tensor] {ι J : Type} [Finite ι] [Finite J] {X X' Y Y' : ι → C.Obj}

theorem eval_pointTensor (f : ∀ i, X i ⟶ₒ C.copies J (Y i)) (j : J) :
    eval _ j ∘ₒ pointTensor f = Hom.tensor (fun i => eval _ j ∘ₒ f i) := rfl

theorem pointTensor_apply (f : ∀ i, X i ⟶ₒ C.copies J (Y i)) (x) (j : J) :
    pointTensor f x j = Hom.tensor (fun i => eval _ j ∘ₒ f i) x := rfl

theorem pointTensor_comp_tensor
    (f : ∀ i, X i ⟶ₒ C.copies J (Y i)) (h : ∀ i, X' i ⟶ₒ X i) :
    pointTensor f ∘ₒ Hom.tensor h = pointTensor (fun i => f i ∘ₒ h i) := by
  ext x
  funext j
  exact Hom.tensor_tensor_apply (fun i => eval _ j ∘ₒ f i) h x

theorem tensor_piMap_comp_pointTensor
    (h : J → ∀ i, Y i ⟶ₒ Y' i) (f : ∀ i, X i ⟶ₒ C.copies J (Y i)) :
    Hom.piMap (fun j => Hom.tensor (h j)) ∘ₒ pointTensor f =
      pointTensor (fun i => Hom.piMap (fun j => h j i) ∘ₒ f i) := by
  ext x
  funext j
  exact Hom.tensor_tensor_apply (h j) (fun i => eval _ j ∘ₒ f i) x

theorem range_pointTensor (f : ∀ i, X i ⟶ₒ C.copies J (Y i)) :
    (pointTensor f).range = pointCut (fun i => (f i).range) := by
  let g := Hom.tensor (fun i => (f i).toRange)
  have surj : Surjective g := Hom.tensor_surjective (fun i => (f i).toRange_surjective)
  have eq : pointTensor (fun i => (f i).range.incl) ∘ₒ g = pointTensor f :=
    pointTensor_comp_tensor (fun i => (f i).range.incl) _
  rw [← eq, Hom.range_comp, Hom.range_eq_top.mpr surj]
  rfl

theorem range_pointTensor_le {f : ∀ i, X i ⟶ₒ C.copies J (Y i)}
    {b : ∀ i, (C.copies J (Y i)).Cut} (h : ∀ i, (f i).range ≤ b i) :
    (pointTensor f).range ≤ pointCut b := by
  have eq : pointTensor (fun i => (b i).incl) ∘ₒ
      Hom.tensor (fun i => (f i).restrict _ (h i)) = pointTensor f :=
    pointTensor_comp_tensor (fun i => (b i).incl) _
  rw [← eq, Hom.range_comp]
  exact Hom.map_le_range ..

theorem pointCut_mono {a b : ∀ i, (C.copies J (Y i)).Cut} (h : ∀ i, a i ≤ b i) :
    pointCut a ≤ pointCut b :=
  range_pointTensor_le (f := fun i => (a i).incl) (fun i => by rw [Cut.range_incl]; exact h i)

theorem map_pointCut'
    (h : J → ∀ i, Y i ⟶ₒ Y' i) (a : ∀ i, (C.copies J (Y i)).Cut) :
    (Hom.piMap (fun j => Hom.tensor (h j))).map (pointCut a) =
      pointCut (fun i => (Hom.piMap (fun j => h j i)).map (a i)) := by
  rw [pointCut, ← Hom.range_comp, tensor_piMap_comp_pointTensor, range_pointTensor]
  simp only [Hom.range_comp, Cut.range_incl]

theorem map_pointCut
    (h : ∀ i, Y i ⟶ₒ Y' i) (a : ∀ i, (C.copies J (Y i)).Cut) :
    (Hom.piMap (fun _ => Hom.tensor h)).map (pointCut a) =
      pointCut (fun i => (Hom.piMap (fun _ => h i)).map (a i)) :=
  map_pointCut' (fun _ => h) a

theorem pointTensor_surjective (f : ∀ i, X i ⟶ₒ C.copies J (Y i))
    (i₀ : ι) (h : Surjective (f i₀)) (hs : ∀ i ≠ i₀, ∀ j, Surjective (eval _ j ∘ₒ f i)) :
    Surjective (pointTensor f) := by
  classical
  cases nonempty_fintype J
  rw [← Hom.range_eq_top, range_pointTensor]
  apply top_unique
  intro x _
  rw [← sum_single x]
  apply (pointCut _).sg.sum_mem
  intro j _
  let g : ∀ i, X i ⟶ₒ C.copies J (Y i) := fun i =>
    if i = i₀ then single _ j ∘ₒ eval _ j ∘ₒ f i else f i
  have hg (i) : (g i).range ≤ (f i).range := by
    by_cases hi : i = i₀
    · subst i; rw [Hom.range_eq_top.mpr h]; exact le_top
    · rw [show g i = f i from ite_eq_right hi]
  apply range_pointTensor_le hg
  have he (i) : Surjective (eval _ j ∘ₒ g i) := by
    by_cases hi : i = i₀
    · subst i
      intro y
      obtain ⟨z,hz⟩ := h (single _ j y)
      exact ⟨z, by simp [g,hz]⟩
    · rw [show g i = f i from ite_eq_right hi]
      exact hs i hi j
  obtain ⟨t,ht⟩ := Hom.tensor_surjective he (x j)
  apply Hom.mem_range.mpr
  refine ⟨t,?_⟩
  funext l
  rw [pointTensor_apply]
  by_cases hl : l = j
  · subst l; rw [single_apply_same]; exact ht
  · rw [single_apply_of_ne hl, Hom.tensor_zero i₀]
    · rfl
    · ext
      simp [g,hl]

end OAI.NumberTheory.BSD.C11
