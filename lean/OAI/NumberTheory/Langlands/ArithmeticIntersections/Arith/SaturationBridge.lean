module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Returns
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECTest.Signature
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize

/-!
# Instantiation of abstract EC
-/


noncomputable section

open Set Function

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Cardinal Filter Restrict ECTest Saturation
/-- Desired restriction lemma. -/
@[expose] public def Restrict.Principle : Prop :=
  ∀ (R : Arith) [Full R] [Trimmed R],
    ∀ᶠ D in test R,
      ∃ S : Arith, Full S ∧ Trimmed S ∧ ∃ m : Map S R,
        m.Strong ∧ Injective m.token ∧ range m.token = D


variable {κ : Cardinal.{0}} (rest : Principle)
include rest

public theorem hullAPI : HullAPI := by
  constructor
  intro R _ _ κ k c X hx
  obtain ⟨D, i, sz, S, w, v, m, s, j, e⟩ := (Suitable.hull ⟨k, c⟩ (rest R).1 hx)
  subst D
  exact ⟨S, w, v, sizeLE_of_token ((mk_range_eq _ j).ge.trans sz),
    m, s, j, i, fun f h => ECTest.lift m s j f h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
