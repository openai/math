module

public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.AF.AbelCarries
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Scalar action and additive functors
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands.ED
open scoped NumberTheory.Langlands.Ac

namespace Scalar

open NumberTheory.Langlands

variable {C D E : Ac} [Scalar C] [Scalar D] [Scalar E]
variable {F : AF C D} {X Y : C} {X' Y' : D}

/-- Compatibility of a functor with K0-scalars. -/
def Pres (F : AF C D) : Prop :=
  ∀ (X : C) a, F.map (op X a) = op (F X) a

theorem Pres.smul (h : Pres F) (a : K0) (f : Mor X Y) :
    F.map (a • f) = a • F.map f := by
  rw [smul_mor, F.map_seq, h, smul_mor]

theorem Pres.op (h : Pres F) (i : IsoA (F X) X') (a : K0) :
    F.Carries i i (Scalar.op X a) (Scalar.op X' a) := by
  rw [AF.Carries, h, natural]

theorem Pres.carries (h : Pres F) {i : IsoA (F X) X'} {j : IsoA (F Y) Y'}
    {f : Mor X Y} {g : Mor X' Y'} (a : K0) (p : F.Carries i j f g) :
    F.Carries i j (a • f) (a • g) :=
  p.seq (h.op j a)

theorem pres_id : Pres (AF.id C) := fun _ _ => rfl

theorem Pres.seq {G : AF D E} (f : Pres F) (g : Pres G) :
    Pres (F.seq G) := fun X a =>
  (congrArg G.map (f X a)).trans (g _ a)

theorem pres_tLeft [Tensor C] [TensorScalar C] (X : C) :
    Pres (tLeft X) := TensorScalar.left X

theorem pres_tRight [Tensor C] [TensorScalar C] (X : C) :
    Pres (tRight X) := fun _ => TensorScalar.right _ X

theorem qLinear : QLinear C where
  isIso_nsmul_aid X n hn := by
    have a : IsUnit (n : K0) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
    have b := a.map (op X)
    rw [map_natCast, ← nsmul_one, Mor.isUnit_iff] at b
    exact b

end Scalar

end OAI.ArithmeticGeometry.Langlands.Script
