module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Measured action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ActionA

open CategoryTheory.Langlands

open scoped Ac

variable {C A : Ac} [Tensor A]
  [Abel C] [Measured C] [Abel A] [Measured A]

/-- Biexact action compatible with length. -/
structure IsMeasured (S : ActionA C A) : Prop where
  left_exact : ∀ X, (S.left X).Exact
  right_exact : ∀ a, (S.right a).Exact
  len_mul : ∀ X a, len C (S X a) = len C X * len A a

theorem regular_isMeasured (A : Ac) [Tensor A] [Abel A] [Measured A] [TensorMeasured A] :
    (regular A).IsMeasured :=
  ⟨fun _ => TensorExact.tLeft_exact _, fun _ => TensorExact.tRight_exact _, len_tObj⟩

namespace IsMeasured

variable {S : ActionA C A}

theorem left_scales (h : S.IsMeasured) (X) : (S.left X).Scales (len C X) :=
  ⟨h.left_exact X, h.len_mul X, (len C).nonneg _⟩

theorem right_scales (h : S.IsMeasured) (a) : (S.right a).Scales (len A a) :=
  ⟨h.right_exact a, fun X => (h.len_mul X a).trans (mul_comm _ _), (len A).nonneg _⟩

end IsMeasured

end OAI.NumberTheory.Langlands.ActionA
