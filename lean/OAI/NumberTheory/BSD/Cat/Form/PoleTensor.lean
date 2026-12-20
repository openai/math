module

public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
public import OAI.NumberTheory.BSD.C03.Tensor
import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Pricing a tensor product

Tensor the spans. In particular one pays using the two *source* ranks.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} [A.Tensor] {X X' Y Y' : A.Bundle}
variable {f : X.fiber ⟶ₒ X'.fiber} {g : Y.fiber ⟶ₒ Y'.fiber} {k l : ℝ}

lemma Paid.tens (hf : X.Paid X' f k) (hg : Y.Paid Y' g l) :
    (X ⊗ᵦ Y).Paid (X' ⊗ᵦ Y') (f ⊗ₕ g) (k * Y.rank + X.rank * l) := by
  obtain ⟨S,i,i',hi,hi',hs⟩ := paid_iff_span.mp hf
  obtain ⟨T,j,j',hj,hj',ht⟩ := paid_iff_span.mp hg
  let e : S.fiber ≅ₒ X.fiber := ⟨i.fiber,hi⟩
  let d : T.fiber ≅ₒ Y.fiber := ⟨j.fiber,hj⟩
  apply paid_of_span (i.tens j) (i'.tens j')
  · exact (e.tens d).bijective
  · rw [Hom.tens_fiber, Hom.tens_fiber, ← Obj.Hom.tens_comp, hi', hj']
  · rw [mass_tens, mass_tens,
        show S.rank = X.rank from e.vol_eq,
        show T.rank = Y.rank from d.vol_eq, add_sub_add_comm, ← sub_mul, ← mul_sub]
    exact add_le_add (mul_le_mul_of_nonneg_right hs Y.rank_nonneg)
      (mul_le_mul_of_nonneg_left ht X.rank_nonneg)

lemma Paid.tens_integral (hf : X.Paid X' f k) (hg : Y.Integral Y' g) :
    (X ⊗ᵦ Y).Paid (X' ⊗ᵦ Y') (f ⊗ₕ g) (k * Y.rank) := by
  simpa only [mul_zero, add_zero] using hf.tens hg.paid

lemma Integral.tens_paid (hf : X.Integral X' f) (hg : Y.Paid Y' g l) :
    (X ⊗ᵦ Y).Paid (X' ⊗ᵦ Y') (f ⊗ₕ g) (X.rank * l) := by
  simpa only [zero_mul, zero_add] using hf.paid.tens hg

lemma Paid.tens_id (hf : X.Paid X' f k) (Y : A.Bundle) :
    (X ⊗ᵦ Y).Paid (X' ⊗ᵦ Y) (f ⊗ₕ Y.fiber.id) (k * Y.rank) :=
  hf.tens_integral (Integral.id Y)

lemma Paid.id_tens (hg : Y.Paid Y' g l) (X : A.Bundle) :
    (X ⊗ᵦ Y).Paid (X ⊗ᵦ Y') (X.fiber.id ⊗ₕ g) (X.rank * l) :=
  (Integral.id X).tens_paid hg

lemma Rational.tens (hf : X.Rational X' f) (hg : Y.Rational Y' g) :
    (X ⊗ᵦ Y).Rational (X' ⊗ᵦ Y') (f ⊗ₕ g) :=
  (hf.paid.tens hg.paid).rational

end OAI.NumberTheory.BSD.AC.Bundle
