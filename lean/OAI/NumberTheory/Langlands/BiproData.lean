module

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tensor products of arbitrary biproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [SemTensor C] {ι : Type*} {κ : Type*}
variable [Finite ι] [Finite κ] {X : ι → C} {Y : κ → C}

/-- Tensoring biproduct data. -/
@[instance_reducible] def tensor (P : BiproData X) (Q : BiproData Y) :
    BiproData (fun p : ι × κ => X p.1 ⊗ₒ Y p.2) where
  obj := P.obj ⊗ₒ Q.obj
  incl p := P.incl p.1 ⊗ₐ Q.incl p.2
  proj p := P.proj p.1 ⊗ₐ Q.proj p.2
  diag _ := by simp [tMap_seq_tMap, P.diag, Q.diag]
  off := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    rw [tMap_seq_tMap]
    by_cases h₁ : i = i'
    · have h₂ : j ≠ j' := fun e => h (Prod.ext h₁ e)
      rw [Q.off h₂, tMap_zero]
    · rw [P.off h₁, zero_tMap]
  ext_out h := by
    refine ((tRight Q.obj).mapBipro P).ext_out fun i => ?_
    refine ((tLeft (X i)).mapBipro Q).ext_out fun j => ?_
    change _ ◁ₐ Q.incl j ≫ₐ P.incl i ▷ₐ _ ≫ₐ _ = _ ◁ₐ Q.incl j ≫ₐ P.incl i ▷ₐ _ ≫ₐ _
    simp only [← Mor.seq_assoc, wl_seq_wr]
    exact h (i,j)

end OAI.NumberTheory.Langlands.BiproData
