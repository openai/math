module
public import OAI.NumberTheory.HeckeWeil.G.Mix

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # Binary stacks and the shear oracle for order -/

open OAI.NumberTheory.HeckeWeil.AR Blocks

/-- Two entries false/true. -/
def Slots.lr {X : Sort*} (x y : X) : two → X
  | false => x
  | true => y

@[simp] lemma Slots.lr_false {X : Sort*} (x y : X) : lr x y false = x := rfl
@[simp] lemma Slots.lr_true {X : Sort*} (x y : X) : lr x y true = y := rfl

open Slots

open scoped BigOperators

lemma avg_two (f : two → ℝ) : 𝔼 i, f i = (f false + f true) / 2 := by
  change (𝔼 i : Bool, f i) = _
  rw [Fintype.expect_eq_sum_div_card]
  simp [add_comm]

lemma Slots.only_left {X : Sort*} (x u : X) : two.only false x u = lr x u := by
  funext i; cases i <;> simp [only]

lemma Slots.only_right {X : Sort*} (x u : X) : two.only true x u = lr u x := by
  funext i; cases i <;> simp [only]

lemma boolShear_single : two.Single boolShear true true := by
  refine ⟨1, ?_⟩
  rw [Slots.only_right]
  funext i; cases i
  · rfl
  · exact zero_add _

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A B : F}
variable (x y z w : W A)

lemma pairStack_eq : x ⊕ᵍ y = stack two (lr x y) := rfl

lemma stack_two (x : two → W A) : stack two x = x false ⊕ᵍ x true := by
  rw [pairStack_eq]
  exact stack_congr two (by intro i; cases i <;> rfl)

lemma forall_two {p : two → Prop} : (∀ i, p i) ↔ p false ∧ p true :=
  ⟨fun h => ⟨h _, h _⟩, fun h i => by
    cases i
    · exact h.1
    · exact h.2⟩

@[simp] lemma pairStack_eq_iff : x ⊕ᵍ y = z ⊕ᵍ w ↔ x = z ∧ y = w := by
  rw [pairStack_eq, pairStack_eq, stack_eq_iff, forall_two]
  rfl

@[simp] lemma pairStack_le_iff : x ⊕ᵍ y ≤ z ⊕ᵍ w ↔ x ≤ z ∧ y ≤ w := by
  rw [pairStack_eq, pairStack_eq, stack_le_iff, forall_two]
  rfl

lemma pairStack_self : x ⊕ᵍ x = 0 ⊗ᵍ x := by
  rw [← stack_const, stack_two]

lemma pairStack_inf : (x ⊕ᵍ y) ⊓ (z ⊕ᵍ w) = (x ⊓ z) ⊕ᵍ (y ⊓ w) := by
  rw [pairStack_eq, pairStack_eq, ← stack_inf, stack_two]; rfl

lemma pairStack_sup : (x ⊕ᵍ y) ⊔ (z ⊕ᵍ w) = (x ⊔ z) ⊕ᵍ (y ⊔ w) := by
  rw [pairStack_eq, pairStack_eq, ← stack_sup, stack_two]; rfl

lemma shift_pairStack (t : ℝ) : shift (x ⊕ᵍ y) t = shift x t ⊕ᵍ shift y t := by
  rw [pairStack_eq, ← stack_shift, stack_two]; rfl

lemma dil_pairStack [Conic W] (t : ℝ) : dil t (x ⊕ᵍ y) = dil t x ⊕ᵍ dil t y := by
  rw [pairStack_eq, ← stack_dil, stack_two]; rfl

lemma pairStack_ten (z : W B) :
    F.assoc _ _ _ ▷ᵍ ((x ⊕ᵍ y) ⊗ᵍ z) = (x ⊗ᵍ z) ⊕ᵍ (y ⊗ᵍ z) := by
  rw [pairStack_eq, stack_ten, stack_two]; rfl

lemma shear_ten (z : W B) :
    F.assoc _ _ _ ▷ᵍ (shear x y ⊗ᵍ z) = shear (x ⊗ᵍ z) (y ⊗ᵍ z) := by
  rw [shear, ← mix_ten, pairStack_ten]

lemma len_pairStack : len (x ⊕ᵍ y) = (len x + len y) / 2 := by
  simp only [pairStack_eq, len_stack]
  rw [avg_two]; rfl

lemma dist_sq_pairStack :
    dist (x ⊕ᵍ y) (z ⊕ᵍ w) ^ 2 = (dist x z ^ 2 + dist y w ^ 2) / 2 := by
  simp only [pairStack_eq, dist_sq_stack]
  rw [avg_two]; rfl

lemma pair_pairStack :
    pair (x ⊕ᵍ y) (z ⊕ᵍ w) = (pair x z + pair y w) / 2 := by
  simp only [pairStack_eq, pair_stack]
  rw [avg_two]; rfl

lemma shear_iff : shear x y = x ⊕ᵍ y ↔ x ≤ y := by
  constructor
  · intro h
    have e := (shear_elim x y _ _ inf_le_left inf_le_right le_sup_left le_sup_right).1
    rw [h, pairStack_inf, pairStack_eq_iff, inf_sup_self] at e
    exact inf_eq_left.mp e.1.symm
  · intro h
    simpa only [Slots.only_right] using!
      mix_only two boolShear true true boolShear_single y x h

end OAI.NumberTheory.HeckeWeil.G
