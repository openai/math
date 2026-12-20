module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Tower
public import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic
import Mathlib.Algebra.Algebra.Tower

/-! # Scalar towers and canonical action by ℚ -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet} (K L : Type*) [Field K] [Field L]

section Step
variable [Algebra K L] [C.Linear K] [C.Linear L] [C.Tower K L]

instance : IsScalarTower K L C.Arr where
  smul_assoc a b f := by rw [Algebra.smul_def, mul_smul, Tower.smul]

instance {X Y : C.Ob} : IsScalarTower K L (X.Hom Y) where
  smul_assoc a b f := Ob.Hom.ext (smul_assoc a b f.arr)

instance : IsScalarTower K L C.Center where
  smul_assoc a b z := by ext X : 1; simp only [Center.smul_app, smul_assoc]

end Step

lemma Linear.eq_of_scalar (s t : C.Linear K) (h : @Sheet.scalar C K _ s = @Sheet.scalar C K _ t) :
    s = t := by
  cases s; cases t
  congr
  exact congrArg (fun e : K →+* C.Center => ⇑e) h

instance : Subsingleton (C.Linear ℚ) :=
  ⟨fun s t => Linear.eq_of_scalar _ s t (Subsingleton.elim ..)⟩

lemma Arr.qsmul_rat [s : C.Linear ℚ] (q : ℚ) (f : C.Arr) : f.qsmul q = q • f := by
  have h : Nonempty (C.Linear ℚ) := ⟨s⟩
  rw [qsmul, dite_eq_left h, Subsingleton.elim (Classical.choice h) s]

instance [Algebra ℚ K] [C.Linear K] [s : C.Linear ℚ] : C.Tower ℚ K := by
  rw [Subsingleton.elim s (C.restrictLinear ℚ K)]
  exact C.tower_restrictLinear ℚ K

lemma Arr.qsmul_eq [CharZero K] [C.Linear K] (q : ℚ) (f : C.Arr) : f.qsmul q = (q : K) • f := by
  let := C.restrictLinear ℚ K
  rw [qsmul_rat]
  rfl

instance [C.Linear K] : C.Tower K K := ⟨fun _ _ => rfl⟩

lemma Tower.trans (M : Type*) [Field M] [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [C.Linear K] [C.Linear L] [C.Linear M]
    [C.Tower K L] [C.Tower L M] : C.Tower K M where
  sca X a := by rw [IsScalarTower.algebraMap_apply K L M, Tower.sca, Tower.sca]

end OAI.NumberTheory.BSD.RADCOM.Sheet
