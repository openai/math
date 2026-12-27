module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.MatrixPi

/-! Repeating a sliced mask. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol Ban

variable {P : Probe.{0}} [P.Saturated] {X : Ban ℝ P} {U : P.C}
variable {m n : Type} [Fintype m] [Fintype n]

def diag (m : Type) [Fintype m] (a : X.over U ⟶ X.over U) :
    (X.pow m).over U ⟶ (X.pow m).over U :=
  ∑ i : m, (π (fun _ => X) i).over U ≫ a ≫ (ι (fun _ => X) i).over U

@[reassoc] lemma diag_π (a : X.over U ⟶ X.over U) (i : m) :
    diag m a ≫ (π _ i).over U = (π _ i).over U ≫ a := by
  rw [diag, Preadditive.sum_comp, Finset.sum_eq_single_of_mem i (by simp)]
  · rw [Category.assoc, Category.assoc,←comp_over]
    simp
  · intro j _ ne
    rw [Category.assoc, Category.assoc,←comp_over]
    simp [ne]

@[reassoc] lemma ι_diag (a : X.over U ⟶ X.over U) (i : m) :
    (ι (fun _ => X) i).over U ≫ diag m a = a ≫ (ι (fun _ => X) i).over U := by
  rw [diag, Preadditive.comp_sum, Finset.sum_eq_single_of_mem i (by simp)]
  · rw [←Category.assoc,←comp_over]
    simp
  · intro j _ ne
    rw [←Category.assoc,←comp_over]
    simp [Ne.symm ne]

lemma over_input_ext {Y : BanSlice ℝ U} {f g : (X.pow m).over U ⟶ Y}
    (h : ∀ i, (ι (fun _ => X) i).over U ≫ f = (ι (fun _ => X) i).over U ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ←id_over, ←pi_total, sum_over,
    Preadditive.sum_comp, Preadditive.sum_comp]
  simp [h]

lemma over_output_ext {Y : BanSlice ℝ U} {f g : Y ⟶ (X.pow m).over U}
    (h : ∀ i, f ≫ (π _ i).over U = g ≫ (π _ i).over U) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ←id_over, ←pi_total, sum_over,
    Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [comp_over, ←Category.assoc,h]

lemma diag_scalar (a : X.over U ⟶ X.over U) (B C : Matrix n m (End X))
    (h : ∀ i j, ∃ c : ℝ, B i j = algebraMap ℝ (End X) c ∧ C i j = algebraMap ℝ (End X) c) :
    diag m a ≫ (matrixPi B).over U = (matrixPi C).over U ≫ diag n a := by
  apply over_output_ext
  intro i
  apply over_input_ext
  intro j
  obtain ⟨c,hB,hC⟩ := h i j
  simp only [Category.assoc,ι_diag_assoc,diag_π]
  conv_rhs => rw [← Category.assoc ((matrixPi C).over U), ← Category.assoc]
  rw [←comp_over _ (π _ _), ←comp_over _ (π _ _), ←comp_over,←comp_over,
    ι_matrixPi_π,ι_matrixPi_π,hB,hC]
  simp [Algebra.algebraMap_eq_smul_one]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
