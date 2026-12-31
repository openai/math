module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenRange

/-! If a map is an equivalence on coherent objects, so also on bundles. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

set_option backward.isDefEq.respectTransparency.types false in
theorem bundle_equiv {R S : Arith} (m : Map R S) (same : m.c.IsEquiv) :
    m.bundleT.IsEquiv where
  full := fun {X Y} => @same.full X.obj Y.obj
  faithful := fun {X Y} => @same.faithful X.obj Y.obj
  essSurj A := by
    obtain ⟨X,⟨i⟩⟩ := same.essSurj A.obj
    have := IsBundle.of_iso i
    have := m.isBundle_of_c X
    exact ⟨Bundle.of X,⟨isoObj i⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
