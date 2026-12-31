module

public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws

/-! # Basic operations on division-line arrows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Division

open Laws
open scoped TensorProduct

variable [Division] {d e : Type} [Fintype d] [Fintype e]
variable {W W' W'' W''' : Width d} {V V' V'' : Width e}

@[simp]
theorem castArrow_rfl (f : Arrow W W') : castArrow rfl rfl f = f := rfl

@[simp]
theorem symbol_castArrow (h : W = W'') (k : W' = W''') (f : Arrow W W') :
    symbol (castArrow h k f) = symbol f := by subst_vars; rfl

variable [Laws]

instance : CommMonoid (Sec d) where
  one_mul := sec_one_mul
  mul_one x := (sec_comm x 1).trans (sec_one_mul x)
  mul_assoc := sec_assoc
  mul_comm := sec_comm

@[simp]
theorem comp_id (f : Arrow W W') : comp f (id _) = f := by
  apply symbol_injective
  rw [symbol_comp, symbol_id, mul_one]

@[simp]
theorem id_comp (f : Arrow W W') : comp (id _) f = f := by
  apply symbol_injective
  rw [symbol_comp, symbol_id, one_mul]

theorem assoc (f : Arrow W W') (g : Arrow W' W'') (h : Arrow W'' W''') :
    comp (comp f g) h = comp f (comp g h) := by
  apply symbol_injective
  simp [symbol_comp, mul_assoc]

@[simp]
theorem box_id (W : Width d) (V : Width e) : box (id W) (id V) = id _ := by
  classical
  apply symbol_injective
  simp [symbol_box, symbol_id, changeVars_one]

theorem box_comp (f : Arrow W W') (f' : Arrow W' W'') (g : Arrow V V') (g' : Arrow V' V'') :
    box (comp f f') (comp g g') = comp (box f g) (box f' g') := by
  classical
  apply symbol_injective
  simp only [symbol_box, symbol_comp, changeVars_mul]
  exact mul_mul_mul_comm ..

@[simp]
theorem pull_id (L : Matrix d e GaussRat) (W : Width d) :
    pull L (id W) = id _ := by
  apply symbol_injective
  simp [symbol_pull, symbol_id, changeVars_one]

theorem pull_comp (L : Matrix d e GaussRat) (f : Arrow W W') (g : Arrow W' W'') :
    pull L (comp f g) = comp (pull L f) (pull L g) := by
  apply symbol_injective
  simp [symbol_pull, symbol_comp, changeVars_mul]

theorem add_box (f f' : Arrow W W') (g : Arrow V V') :
    box (f + f') g = box f g + box f' g := by
  obtain ⟨k, h⟩ := kunneth W W' V V'
  simp [← h, TensorProduct.add_tmul]

theorem box_add (f : Arrow W W') (g g' : Arrow V V') :
    box f (g + g') = box f g + box f g' := by
  obtain ⟨k, h⟩ := kunneth W W' V V'
  simp [← h, TensorProduct.tmul_add]

theorem smul_box (a : K0) (f : Arrow W W') (g : Arrow V V') :
    box (a • f) g = a • box f g := by
  obtain ⟨k, h⟩ := kunneth W W' V V'
  simp [← h, ← TensorProduct.smul_tmul']

theorem box_smul (a : K0) (f : Arrow W W') (g : Arrow V V') :
    box f (a • g) = a • box f g := by
  obtain ⟨k, h⟩ := kunneth W W' V V'
  simp [← h, TensorProduct.tmul_smul]

/-- Künneth induction: every arrow on split widths is a sum of boxes. -/
@[elab_as_elim]
theorem box_induction
    {motive : Arrow (W.sum V) (W'.sum V') → Prop}
    (x : Arrow (W.sum V) (W'.sum V'))
    (box : ∀ f g, motive (box f g))
    (add : ∀ a b, motive a → motive b → motive (a+b)) :
    motive x := by
  obtain ⟨k, h⟩ := kunneth W W' V V'
  obtain ⟨x, rfl⟩ := k.surjective x
  induction x with
  | tmul f g => rw [h]; exact box f g
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

end OAI.NumberTheory.Langlands.ED.Division
