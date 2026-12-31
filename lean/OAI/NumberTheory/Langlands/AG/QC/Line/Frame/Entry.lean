module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.QC.Linear

/-! # Matrix coefficient of a morphism of lines -/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC.Line.Frame

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}
  {L M N L' M' : Line X} {x : X A}

variable (b : L.Frame x) (c : M.Frame x) (d : N.Frame x)

/-- Matrix coefficient in the given frames. -/
def entry (f : L.sheaf ⟶ M.sheaf) : A := c.coeff (f.app x b.vec)

lemma coeff_app (f : L.sheaf ⟶ M.sheaf) (v : L.sheaf.obj x) :
    c.coeff (f.app x v) = b.coeff v * entry b c f := by
  simpa [entry, -coeff_smul_vec] using congrArg (fun w => c.coeff (f.app x w)) (b.coeff_smul_vec v).symm

@[simp] lemma entry_smul_vec (f : L.sheaf ⟶ M.sheaf) :
    entry b c f • c.vec = f.app x b.vec :=
  c.coeff_smul_vec _

@[simp] lemma entry_id : entry b b (𝟙 _) = 1 := b.coeff_vec

lemma entry_comp (f : L.sheaf ⟶ M.sheaf) (g : M.sheaf ⟶ N.sheaf) :
    entry b d (f ≫ g) = entry b c f * entry c d g :=
  coeff_app c d g _

@[simp] lemma entry_zero : entry b c 0 = 0 := by simp [entry]

@[simp] lemma entry_add (f g : L.sheaf ⟶ M.sheaf) :
    entry b c (f + g) = entry b c f + entry b c g := by simp [entry]

@[simp] lemma entry_smul (a : k) (f : L.sheaf ⟶ M.sheaf) :
    entry b c (a • f) = a • entry b c f := by
  simp [entry]
  rw [Algebra.smul_def]

@[simp] lemma entry_map (φ : A ⟶ B) {y : X B} (h : X.map φ x = y)
    (f : L.sheaf ⟶ M.sheaf) :
    entry (b.map φ h) (c.map φ h) f = φ (entry b c f) := by simp [entry]

@[simp] lemma entry_pull (i : Y ⟶ X) {y : Y A} (b : L.Frame (i.app y)) (c : M.Frame (i.app y))
    (f : L.sheaf ⟶ M.sheaf) :
    entry (b.pull i) (c.pull i) ((QC.pull i).map f) = entry b c f := rfl

/-- Inverse to pulling a frame. -/
def unpull (i : Y ⟶ X) {y : Y A} (b : (L.pull i).Frame y) : L.Frame (i.app y) :=
  let ⟨e⟩ := b
  ⟨e⟩

@[simp] lemma pull_unpull (i : Y ⟶ X) {y : Y A} (b : (L.pull i).Frame y) :
    (b.unpull i).pull i = b := rfl

@[simp] lemma unpull_pull (i : Y ⟶ X) {y : Y A} (b : L.Frame (i.app y)) :
    (b.pull i).unpull i = b := rfl

@[simp] lemma transport_symm (e : L.sheaf ≅ M.sheaf) :
    ((b.transport (L' := M) e).transport e.symm : L.Frame x) = b := by
  ext; simp

@[simp] lemma symm_transport (e : M.sheaf ≅ L.sheaf) :
    ((b.transport (L' := M) e.symm).transport e : L.Frame x) = b :=
  transport_symm b e.symm

lemma entry_transport (e : L.sheaf ≅ L'.sheaf) (e' : M.sheaf ≅ M'.sheaf)
    (f : L'.sheaf ⟶ M'.sheaf) :
    entry (b.transport (L' := L') e) (c.transport (L' := M') e') f =
      entry b c (e.hom ≫ f ≫ e'.inv) := rfl

lemma entry_conj (e : L.sheaf ≅ L'.sheaf) (e' : M.sheaf ≅ M'.sheaf)
    (f : L.sheaf ⟶ M.sheaf) :
    entry (b.transport (L' := L') e) (c.transport (L' := M') e') (e.inv ≫ f ≫ e'.hom) =
      entry b c f := by simp [entry]

end OAI.NumberTheory.Langlands.AG.QC.Line.Frame
