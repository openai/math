module

public import OAI.NumberTheory.BSD.Central.Arith.KLin
public import OAI.NumberTheory.BSD.Cat.Mat.Scalars
import OAI.NumberTheory.BSD.C03.Faithful

/-! # Rationality of tensor arithmetic categories

The tensor category assumption asks only that positive integers act
injectively on the generic-fiber unit; hence bijectively by strictness,
hence also bijectively on the integral unit by degree. Thus the categories
carry canonical rational scalars.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Function

namespace OAI.NumberTheory.BSD.AC

variable (A : AC) [A.Tensor]

instance : A.C.Rational := by
  have q : Nonempty (ℚ →+* A.unit.obj.End) := by
    apply rat_ringHom_nonempty
    rintro (_|n) h
    · exact (h rfl).elim
    rw [Obj.Hom.isUnit_iff_bijective, ← Bundle.Hom.natCast_obj]
    apply Bundle.Hom.bijective_obj _ _ le_rfl
    rw [Bundle.Hom.natCast_fiber, ← nsmul_one]
    have hi : Injective ((n+1) • (1 : A.unit.fiber.End)) :=
      Tensor.unit_injective n
    exact ⟨hi, Obj.Hom.rk_eq_tgt.mp (Obj.Hom.rk_eq_src.mpr hi)⟩
  exact Rational.of_unit q.some

instance : A.G.Rational :=
  Rational.push A.η

def ratKLin : A.KLin ℚ where
  C := A.C.ratKLin
  G := A.G.ratKLin
  linear := A.η.linear_rat

end OAI.NumberTheory.BSD.AC
