module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Module

/-!
# Scaling controlled twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {ι κ : Type} {I : Type*} {u : ι → ℝ} {v : κ → ℝ}
variable {P S : Type*}
variable [AddCommGroup P] [Controls P] [Module ℝ P] [ControlsSMul P]

namespace Ctrl

instance [Nulls P] [SMulNulls ℝ P] : SMulNulls (Ctrl u ℝ) (Ctrl u P) where
  smul_mem_nulls _ _ h i := smul_mem_nulls _ (h i)

instance [Nulls P] [SMulNulls ℝ P] : SMulNulls ℝ (Ctrl u P) where
  smul_mem_nulls _ _ h i := smul_mem_nulls _ (h i)

@[simp] lemma const_smul (a : ℝ) (x : Ctrl u P) :
    const u a • x = a • x := rfl

instance : IsScalarTower ℝ (Ctrl u ℝ) (Ctrl u P) where
  smul_assoc _ _ _ := Ctrl.ext (funext fun _ => mul_smul ..)

lemma const_real_smul (a : ℝ) (x : P) :
    const u (a • x) = a • const u x := rfl

lemma reindex_smul (r : κ → ι) (hr : Lin v (u ∘ r)) (a : Ctrl u ℝ) (x : Ctrl u P) :
    reindex r hr (a • x) = reindex r hr a • reindex r hr x := rfl

lemma reindex_real_smul (r : κ → ι) (hr : Lin v (u ∘ r)) (a : ℝ) (x : Ctrl u P) :
    reindex r hr (a • x) = a • reindex r hr x := rfl

variable [PartialOrder P]

instance [IsOrderedModule ℝ P] : IsOrderedModule (Ctrl u ℝ) (Ctrl u P) where
  smul_le_smul_of_nonneg_left _ h _ _ e i := smul_le_smul_of_nonneg_left (e i) (h i)
  smul_le_smul_of_nonneg_right _ h _ _ e i := smul_le_smul_of_nonneg_right (e i) (h i)

instance [IsOrderedModule ℝ P] : IsOrderedModule ℝ (Ctrl u P) where
  smul_le_smul_of_nonneg_left _ h _ _ e i := smul_le_smul_of_nonneg_left (e i) h
  smul_le_smul_of_nonneg_right _ h _ _ e i := smul_le_smul_of_nonneg_right e (h i)

section

variable [Mass P ℝ] [ControlsMass P] [SMulMass ℝ P]

instance : SMulMass (Ctrl u ℝ) (Ctrl u P) where
  mass_smul _ _ := Ctrl.ext (funext fun _ => mass_smul ..)

instance : SMulMass ℝ (Ctrl u P) where
  mass_smul _ _ := Ctrl.ext (funext fun _ => mass_smul ..)

end

variable [SeamFlip P] [ControlsFlip P] [SMulFlip ℝ P]

instance : SMulFlip (Ctrl u ℝ) (Ctrl u P) where
  rev_smul _ _ := Ctrl.ext (funext fun _ => rev_smul ..)

instance : SMulFlip ℝ (Ctrl u P) where
  rev_smul _ _ := Ctrl.ext (funext fun _ => rev_smul ..)

end Ctrl

variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Controls S] [ControlsFlip S]
  [Module ℝ S] [ControlsSMul S] [SMulFlip ℝ S]

namespace SeamTuple

@[simp] lemma const_smul_ctrl (a : ℝ) (x : SeamTuple I (Ctrl u S)) :
    Ctrl.const u a • x = a • x := rfl

@[simp] lemma atIndex_smul (a : Ctrl u ℝ) (x : SeamTuple I (Ctrl u S)) (k) :
    (a • x).atIndex k = a k • x.atIndex k := rfl

@[simp] lemma atIndex_real_smul (a : ℝ) (x : SeamTuple I (Ctrl u S)) (k) :
    (a • x).atIndex k = a • x.atIndex k := rfl

lemma const_real_smul (a : ℝ) (x : SeamTuple I S) :
    (a • x).const u = a • x.const u := rfl

lemma reindex_smul (r : κ → ι) (hr : Lin v (u ∘ r)) (a : Ctrl u ℝ)
    (x : SeamTuple I (Ctrl u S)) :
    (a • x).reindex r hr = Ctrl.reindex r hr a • x.reindex r hr := rfl

end SeamTuple

namespace Twist

@[simp] lemma const_smul_ctrl (a : ℝ) (x : Twist I (Ctrl u P) (Ctrl u S)) :
    Ctrl.const u a • x = a • x := rfl

variable [PartialOrder P]

@[simp] lemma eval_smul (a : Ctrl u ℝ) (x : Twist I (Ctrl u P) (Ctrl u S)) (k) :
    (a • x).eval k = a k • x.eval k := rfl

@[simp] lemma eval_real_smul (a : ℝ) (x : Twist I (Ctrl u P) (Ctrl u S)) (k) :
    (a • x).eval k = a • x.eval k := rfl

lemma const_real_smul (a : ℝ) (x : Twist I P S) :
    (a • x).const u = a • x.const u := rfl

lemma reindex_smul (r : κ → ι) (hr : Lin v (u ∘ r)) (a : Ctrl u ℝ)
    (x : Twist I (Ctrl u P) (Ctrl u S)) :
    (a • x).reindex r hr = Ctrl.reindex r hr a • x.reindex r hr := rfl

end Twist

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
