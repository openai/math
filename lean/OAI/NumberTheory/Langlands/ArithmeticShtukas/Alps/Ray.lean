module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Sun
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# The car of a sun pulse
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open CategoryTheory.Langlands

open Filter LatticeModifications Supply PIT
open scoped Ac

variable {I : Type} {M : Machine I}

private lemma pure_aux (c : Sun M) (i : I) (j : M.Mask i)
    (g) (eq : 0 = g) :
    Car.mk ((c.active i j ≫ₐ (M.bench i).F.map
      (castArrow rfl (congrArg _ eq) (M.R i).unit.hom)) ≫ₐ
      (M.bench i).F.map (tLUnit _).inv) =
    (Car.pure (M.R i) (M.bench i).A (c.active i j)).regrade eq := by
  subst g
  rw [Mor.seq_assoc, ← (M.bench i).F.map_seq, tLUnit_inv_nat, tLUnit_tUnit]
  rfl

theorem ray_car (c : Sun M) (i : I) (j : M.Mask i) :
    c.pulse.car i j =
    (Car.pure _ _ (c.active i j)).regrade deg_empty.symm :=
  pure_aux c i j _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
