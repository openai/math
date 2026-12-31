module

public import OAI.NumberTheory.Langlands.AF.FormGenerates.WireCover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ATBasic

/-! Extensionality for arithmetic maps via generated wires. -/

public section

namespace OAI.NumberTheory.Langlands.AF.FormGenerates

open scoped Ac

open ArithmeticIntersections Arith

variable {C : Ac} {R S : Arith} {F : AF C R.B} {close : Bool}

theorem at_ext (hf : F.FormGenerates close) (m n : AddMap R S)
    {a b : AT m.c n.c}
    (h : ∀ X, a.app (F.bundle X).obj = b.app (F.bundle X).obj) : a = b := by
  have key (A : R.Bundle) : a.app A.obj = b.app A.obj := by
    obtain ⟨X, D, i, p, hi, hp⟩ := hf.cover A
    have e : a.app D.obj = b.app D.obj :=
      (n.exactC.map_monic hi).cancel.mp (by rw [← a.natural, ← b.natural, h])
    apply (m.bundle A).map_injective (n.bundle A)
    apply (m.exactG.map_epic hp).cancel.mp
    rw [← m.bundle_map, Bundle.map_seq_map, Bundle.map_seq_map, a.natural, b.natural, e]
  ext Y
  obtain ⟨A, p, hA, hp⟩ := R.cover' Y
  let : IsBundle A := ⟨hA⟩
  have e : a.app A = b.app A := key (Bundle.of A)
  exact (m.exactC.map_epic hp).cancel.mp (by rw [a.natural, b.natural, e])

end OAI.NumberTheory.Langlands.AF.FormGenerates
