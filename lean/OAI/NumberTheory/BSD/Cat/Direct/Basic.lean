module

public import OAI.NumberTheory.BSD.Cat.Direct.Defs
public import OAI.NumberTheory.BSD.Cat.Tensor
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Functoriality of direct sum decompositions

* Intertwining maps preserve the blockwise cut assembly.
* `d.map` along an additive functor.
* `d.tensLeft Z`, `d.tensRight Z`: tensor a decomposition with another factor.
* `d.tens d'`: tensor two decompositions.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Direct

open Obj

variable {C D : Stage} {ι : Type} [Finite ι]
variable {X X' : C.Obj} {Y Y' : ι → C.Obj}
variable (d : Direct X Y) (d' : Direct X' Y')

lemma map_cut (f : X ⟶ₒ X') (g : ∀ i, Y i ⟶ₒ Y' i)
    (h : ∀ i, f ∘ₒ d.inj i = d'.inj i ∘ₒ g i) (A : ∀ i, (Y i).Cut) :
    f.map (d.cut A) = d'.cut (fun i => (g i).map (A i)) := by
  apply eq_of_forall_ge_iff
  intro W
  rw [cut_le, f.gc, cut_le]
  simp only [← f.gc _ _, ← Hom.comp_map, h]

lemma comap_cut (f : X ⟶ₒ X') (g : ∀ i, Y i ⟶ₒ Y' i)
    (h : ∀ i, d'.proj i ∘ₒ f = g i ∘ₒ d.proj i) (A : ∀ i, (Y' i).Cut) :
    f.comap (d'.cut A) = d.cut (fun i => (g i).comap (A i)) := by
  ext x
  rw [Hom.mem_comap, mem_cut, mem_cut]
  simp only [Hom.mem_comap, ← Hom.comp_apply, h]

variable (F : AddFun C D)

/-- Push along an additive functor. -/
def map : Direct (F.obj X) (fun i => F.obj (Y i)) where
  inj i := F.map (d.inj i)
  proj i := F.map (d.proj i)
  same i := by rw [← F.map_comp, d.same, F.map_id]
  ne h := by rw [← F.map_comp, d.ne h, F.map_zero]
  sum := by
    cases nonempty_fintype ι
    rw [finsum_eq_sum_of_fintype]
    simp only [← F.map_comp, ← F.map_sum, d.sum_univ, F.map_id]

@[simp] lemma inj_map (i : ι) : (d.map F).inj i = F.map (d.inj i) := rfl
@[simp] lemma proj_map (i : ι) : (d.map F).proj i = F.map (d.proj i) := rfl

lemma cut_map (A : ∀ i, (Y i).Cut) :
    (d.map F).cut (fun i => F.cut (A i)) = F.cut (d.cut A) := by
  apply le_antisymm
  · exact (d.map F).cut_le.mpr fun i => F.map_le_cut (d.map_inj_le A i)
  · exact (d.map F).le_cut.mpr fun i => F.map_le_cut (d.map_proj_cut A i).le

variable [C.Tensor]

/-- Tensor by Z on the left. -/
def tensLeft (Z : C.Obj) : Direct (Z ⊗ₒ X) (fun i => Z ⊗ₒ Y i) :=
  d.map Z.tensLeft

@[simp] lemma inj_tensLeft (Z : C.Obj) (i : ι) :
    (d.tensLeft Z).inj i = Z.id ⊗ₕ d.inj i := rfl
@[simp] lemma proj_tensLeft (Z : C.Obj) (i : ι) :
    (d.tensLeft Z).proj i = Z.id ⊗ₕ d.proj i := rfl

/-- Tensor by Z on the right. -/
def tensRight (Z : C.Obj) : Direct (X ⊗ₒ Z) (fun i => Y i ⊗ₒ Z) :=
  d.map Z.tensRight

@[simp] lemma inj_tensRight (Z : C.Obj) (i : ι) :
    (d.tensRight Z).inj i = d.inj i ⊗ₕ Z.id := rfl
@[simp] lemma proj_tensRight (Z : C.Obj) (i : ι) :
    (d.tensRight Z).proj i = d.proj i ⊗ₕ Z.id := rfl

variable {κ : Type} [Finite κ] {W : κ → C.Obj}
variable (d₂ : Direct X' W)

/-- Binary tensor product of decompositions. -/
def tens : Direct (X ⊗ₒ X') (fun i : ι × κ => Y i.1 ⊗ₒ W i.2) where
  inj i := d.inj i.1 ⊗ₕ d₂.inj i.2
  proj i := d.proj i.1 ⊗ₕ d₂.proj i.2
  same i := by rw [← Hom.tens_comp, d.same, d₂.same, id_tens_id]
  ne {i j} h := by
    rw [← Hom.tens_comp]
    by_cases h₁ : i.1 = j.1
    · rw [d₂.ne (fun h₂ => h (Prod.ext h₁ h₂)), Hom.tens_zero]
    · rw [d.ne h₁, Hom.zero_tens]
  sum := by
    cases nonempty_fintype ι
    cases nonempty_fintype κ
    rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    simp only [← Hom.tens_comp, ← Hom.tens_sum, ← Hom.sum_tens,
      d₂.sum_univ, d.sum_univ, id_tens_id]

@[simp] lemma inj_tens (i : ι × κ) :
    (d.tens d₂).inj i = d.inj i.1 ⊗ₕ d₂.inj i.2 := rfl
@[simp] lemma proj_tens (i : ι × κ) :
    (d.tens d₂).proj i = d.proj i.1 ⊗ₕ d₂.proj i.2 := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Direct
