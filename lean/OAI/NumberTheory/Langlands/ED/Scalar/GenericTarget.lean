module

public import OAI.NumberTheory.Langlands.ED.Scalar.GenericDefs
import OAI.NumberTheory.Langlands.AFExact

/-! # Generic target for pencils -/

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections
open scoped Ac
variable {R : Arith} {s : Scalar R}

public theorem Valid.effective_generic (h : s.Valid) : s.generic.Effective where
  scalar_add _ _ _ := by simp [generic,h.add]
  scalar_mul _ _ _ := by simp [generic,h.mul,TFun.mapUnit_seq,tScalar_seq]
  scalar_one _ := by simp [generic,h.one]
  natural _ _ _ _ := tScalar_nat _ _
  realization := ⟨{
    cat := R.G
    j := AF.id _
    bijective := fun _ _ => Function.bijective_id
    short_iff := fun _ _ => Iff.rfl
    retract := fun {_ Y} _ _ _ => ⟨Y, ⟨IsoA.refl Y⟩⟩
    ext_or_ker := Or.inl (fun {_ _ Z} _ _ _ => ⟨Z, ⟨IsoA.refl Z⟩⟩)
  }⟩

public theorem preserves_gen (s : Scalar R) : s.target.Preserves s.generic R.gen where
  linear a X := by
    apply (Arith.Bundle.map_eq_iff ..).mpr
    change R.ηT.map (tScalar _ _) ≫ₐ _ = _
    rw [R.ηT.map_tScalar]
    exact tScalar_nat ..
  exact _ _ _ f g h := (R.exact h).of_iso
    (R.genericIso.app _) (R.genericIso.app _) (R.genericIso.app _)
    (R.genericIso.natural f) (R.genericIso.natural g)

end OAI.NumberTheory.Langlands.ED.Scalar
