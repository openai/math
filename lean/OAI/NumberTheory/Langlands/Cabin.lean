module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-! Bundling the inner CI frame. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands

structure ArithmeticShtukas.Cabin where
  J : Type
  V : UFrame J
  [ci : V.CI]

open ArithmeticShtukas

attribute [instance] Cabin.ci

abbrev UFrame.cabin {J : Type} (V : UFrame J) [V.CI] : Cabin := ⟨J, V⟩

namespace ArithmeticShtukas.Cabin

abbrev Reindex (m n : Cabin) := m.V.Reindex n.V

instance (m : Cabin) : Nonempty m.J := m.V.nonempty

instance : Nonempty Cabin := ⟨UFrame.omega.cabin⟩

variable {I : Type} (U : UFrame I) (m : I → Cabin)

abbrev Ix := Σ i, (m i).J

abbrev era : UFrame (Ix m) := U.bind (fun i => (m i).V)

abbrev fst : (era U m).Reindex U := U.bindFst _

end ArithmeticShtukas.Cabin
end OAI.NumberTheory.Langlands
