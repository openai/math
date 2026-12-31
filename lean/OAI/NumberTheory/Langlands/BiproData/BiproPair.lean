module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Product decomposition -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BiproData

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [SemTensor C]
variable {ι κ : Type} [Finite ι] [Finite κ] {X : ι → C} {Y : κ → C}
variable (P : BiproData X) (Q : BiproData Y)

theorem eq_out_pair {Z} {f g : Mor (P.obj ⊗ₒ Q.obj) Z}
    (h : ∀ i j, P.incl i ⊗ₐ Q.incl j ≫ₐ f = P.incl i ⊗ₐ Q.incl j ≫ₐ g) :
    f = g := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← tMap_aid, ← P.total, ← Q.total, sum_tMap]
  simp only [tMap_sum, Mor.sum_seq, tMap_seq, Mor.seq_assoc, h]

/-- Product decomposition. -/
@[instance_reducible]
def pair : BiproData (fun ij : ι × κ => X ij.1 ⊗ₒ Y ij.2) where
  obj := P.obj ⊗ₒ Q.obj
  incl ij := P.incl ij.1 ⊗ₐ Q.incl ij.2
  proj ij := P.proj ij.1 ⊗ₐ Q.proj ij.2
  diag ij := by rw [tMap_seq_tMap, diag, diag, tMap_aid]
  off {x y} d := by
    rw [tMap_seq_tMap]
    by_cases h : x.1 = y.1
    · rw [Q.off (fun k => d (Prod.ext h k)), tMap_zero]
    · rw [P.off h, zero_tMap]
  ext_out h := P.eq_out_pair Q (fun i j => h (i,j))

end OAI.NumberTheory.Langlands.BiproData
