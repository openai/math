module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TesterCore
public import OAI.NumberTheory.Langlands.DG.KillSpec

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open DG _root_.CategoryTheory Limits

/-!
Resolution criteria for a shape presented by killing complexes
can be formulated via a tester; use dummy labels. Its tester DG category
is definitionally the stable hull.
-/

namespace KillSpec

open LatticeModifications

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
  (k : KillSpec (cpx A))

abbrev test : Test Empty where
  Packet := A
  rel := k.rel
  label _ := 0
  rank _ := 0
  cone := {
    Pos _ := True
    add _ _ := trivial
    smul _ _ := trivial
    exists_pos := ⟨0,trivial⟩
    isOpen := isOpen_univ }

theorem test_T : k.test.T = k.shape.hull := rfl

theorem test_q : k.test.q = k.under k.shape.ι := rfl

theorem test_gen : k.test.gen = cpx.ι A ⋙ k.read k.shape.ι := rfl

end KillSpec
end OAI.NumberTheory.Langlands.DG
