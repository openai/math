module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-! The subgroup killed by a natural number. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

/-- Elements killed by `n`. -/
def ntors (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n).ker

namespace ntors

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

@[simp] theorem mem_iff {a : A} : a ∈ ntors A n ↔ n • a = 0 := Iff.rfl

theorem smul_val (a : ntors A n) : n • (a : A) = 0 := mem_iff.mp a.prop

theorem smul (a : ntors A n) : n • a = 0 := Subtype.ext (smul_val a)

/-- Map on n-torsion. -/
def map (n : ℕ) (f : A →+ B) : ntors A n →+ ntors B n :=
  (f.domRestrict (ntors A n)).codRestrict (ntors B n) fun a => mem_iff.mpr <| show n • f a = 0 from by
    rw [← map_nsmul, smul_val, map_zero]

@[simp] theorem map_val (f : A →+ B) (a : ntors A n) :
    (map n f a : B) = f a := rfl

end ntors

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
