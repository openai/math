module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Socket

/-! Middle pocket for a spectator. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith} [Coherent R] (A E U : R.Bundle)

/-- Insert the second argument into the middle slot. -/
def pocket : Socket (A.tensor U) E (A.tensor (E.tensor U)) :=
  Socket.pref ⟨Adaptor.braid ..⟩ A

namespace Pocket

abbrev tuck := (pocket A E U).L

omit [Coherent R] in
lemma rect (x y z) :
    (pocket A E U).rect (Sb.tensor x z) y = Sb.tensor x (Sb.tensor y z) := by
  rw [pocket,Socket.pref_rect]
  exact congrArg (Sb.tensor x) (Sb.braid_push_tensor ..)

lemma size (x) : rk (tuck A E U x) = rk x*E.rank := Socket.rk_L ..

lemma move (B : R.Bundle) (f : Mor A.gen B.gen) (x) :
    tuck B E U ((f ⊗ₐ aid U.gen).push x) =
      (f ⊗ₐ aid _).push (tuck A E U x) :=
  ((Socket.pref_across (B:=A) (Y:=B) _ f).push x)

lemma drop {a b z x}
    (l : Sb.tensor a z ≤ x ⊔ Sb.tensor b ⊤) (y) :
    Sb.tensor a (Sb.tensor y z) ≤ tuck A E U x ⊔ Sb.tensor b (Sb.tensor y ⊤) := by
  rw [← rect A E U,←rect A E U,Socket.rect,Socket.rect]
  refine le_trans ((pocket A E U).hom.push_mono (Sb.tensor_mono l le_rfl)) ?_
  rw [Sb.sup_tensor,Mor.push_sup]
  refine sup_le_sup ?_ le_rfl
  rw [tuck,Socket.L_eq]
  exact Mor.push_mono _ (Sb.tensor_mono le_rfl le_top)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pocket
