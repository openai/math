module

public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Coordinates in custom biproducts

`BiproData.entry`, `matrix` are for morphisms **from** the first biproduct
to the second. Entries are indexed row-major (target,source).
See also `bipro.entry`, `bipro.matrix` in BiproDefs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData

open scoped Ac

variable {C : Ac} {I J K : Type*}
variable {X : I → C} {Y : J → C} {Z : K → C}
variable (p : BiproData X) (q : BiproData Y) (r : BiproData Z)

/-- Entry: target row, source column. -/
def entry (f : Mor p.obj q.obj) (j i) : Mor (X i) (Y j) :=
  p.incl i ≫ₐ f ≫ₐ q.proj j

theorem entry_ext [Finite J] {f g : Mor p.obj q.obj}
    (h : ∀ j i, p.entry q f j i = p.entry q g j i) : f = g :=
  q.ext_in fun j => p.ext_out fun i => h j i

@[simp]
theorem entry_zero (j i) : p.entry q 0 j i = 0 := by
  simp [entry]

@[simp]
theorem entry_add (f g : Mor p.obj q.obj) (j i) :
    p.entry q (f + g) j i = p.entry q f j i + p.entry q g j i := by
  simp only [entry, Mor.add_seq, Mor.seq_add]

@[simp]
theorem entry_aid (i) : p.entry p (aid _) i i = aid _ := by
  simpa [entry] using p.diag i

theorem entry_aid_ne {j i} (h : j ≠ i) : p.entry p (aid _) j i = 0 := by
  simpa [entry] using p.off h.symm

theorem entry_seq [Fintype J] (f : Mor p.obj q.obj) (g : Mor q.obj r.obj) (k i) :
    p.entry r (f ≫ₐ g) k i = ∑ j, p.entry q f j i ≫ₐ q.entry r g k j := by
  simp only [entry, Mor.seq_assoc]
  conv_lhs => rw [← Mor.aid_seq (g ≫ₐ _), ← q.total]
  simp only [Mor.sum_seq, Mor.seq_sum, Mor.seq_assoc]

variable [Finite I] [Finite J]

/-- Assemble from entries. -/
def matrix (A : ∀ j i, Mor (X i) (Y j)) : Mor p.obj q.obj :=
  p.iso.hom ≫ₐ bipro.matrix A ≫ₐ q.iso.inv

@[simp]
theorem entry_matrix (A : ∀ j i, Mor (X i) (Y j)) (j i) :
    p.entry q (p.matrix q A) j i = A j i := by
  simp only [entry, matrix, Mor.seq_assoc, iso_inv_proj]
  rw [← Mor.seq_assoc, incl_iso_hom]
  exact bipro.entry_matrix ..

@[simp]
theorem matrix_entry (f : Mor p.obj q.obj) :
    p.matrix q (p.entry q f) = f :=
  entry_ext p q (entry_matrix p q _)

end OAI.NumberTheory.Langlands.BiproData
