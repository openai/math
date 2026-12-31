module

public import OAI.NumberTheory.Langlands.ED.Mix.Cylinder
public import OAI.NumberTheory.Langlands.ED.Mix.WindowSpan
import OAI.NumberTheory.Langlands.BiAF.BiExact
import OAI.NumberTheory.Langlands.AFBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.CategoryTheory.Langlands.TensorBifunctor

/-! # Lifting superimposed cylinders -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

section
variable {C : Ac} [Abel C] {X Y P Z : C}

private theorem pullback_push (q : Sq X Y) (S : Sb Y) (T : Sb X) :
    q.pull (S ⊓ q.push T) = q.pull S ⊓ (q.lo ⊔ T) := by
  rw [q.pull_inf, q.pull_push, sup_comm, ← sup_inf_assoc_of_le _ q.lo_le_hi,
    ← inf_assoc, inf_right_comm, inf_eq_left.mpr (q.pull_le_hi S)]

variable [Tensor C] [TensorExact C] {f : Mor X Y} (b : Sb (P ⊗ₒ Z))

private theorem biexact : (tensorBi C).Exact := ⟨tLeft_exact,tRight_exact⟩

theorem pull_behind (hf : f.Monic) :
    ((f ▷ₐ P) ▷ₐ Z).pull (behind Y b) = behind X b := by
  unfold behind
  rw [← IsoA.pull_eq_push, ← Mor.seq_pull, tAssoc_nat₁, Mor.seq_pull]
  erw [biexact.pull_left_of_monic hf b, IsoA.pull_eq_push]
  rfl

theorem push_behind (hf : f.Epic) :
    ((f ▷ₐ P) ▷ₐ Z).push (behind X b) = behind Y b := by
  unfold behind
  apply (tAssoc Y P Z).hom_monic.push_injective
  rw [← Mor.seq_push, tAssoc_nat₁, Mor.seq_push]
  simp_rw [← Mor.seq_push, IsoA.inv_hom, Mor.aid_push]
  rw [Mor.aid_seq]
  exact biexact.push_left_of_epic hf b

end

namespace WindowSpan
variable {R : Arith} {X Y : R.Bundle} (w : WindowSpan X Y) {P Z : R.Bundle}

theorem push_overlay (b : (P.tensor Z).Cut) :
    ((w.tensor P).tensor Z).q.push (behind X.gen b) = behind Y.gen b := by
  unfold q
  erw [Sq.span_push]
  rw [tensor_left, tensor_left, tensor_right, tensor_right]
  erw [pull_behind _ w.monic]
  exact push_behind b w.epic

theorem pull_ahead (Z : R.Bundle) (a : Y.Cut) :
    (w.tensor Z).q.pull ((tRight Z.gen).sub a) = (tRight Z.gen).sub (w.q.pull a) := by
  rw [pull, pull, tensor_left, tensor_right,
    (tRight_exact _).sub_push, (tRight_exact _).sub_pull]
  rfl

theorem overlay (a : (Y.tensor P).Cut) (b : (P.tensor Z).Cut) :
    ((w.tensor P).tensor Z).q.pull (together a b) =
      ahead ((w.tensor P).q.pull a) Z.gen ⊓
        (((w.tensor P).tensor Z).q.lo ⊔ behind X.gen b) := by
  unfold together ahead
  erw [← w.push_overlay b, pullback_push, pull_ahead]

theorem lo_tensor (Z : R.Bundle) :
    (w.tensor Z).q.lo = (tRight Z.gen).sub w.q.lo := by
  simpa using w.pull_ahead Z ⊥

end WindowSpan
end OAI.NumberTheory.Langlands.ED.Mix
