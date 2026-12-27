module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Layers.Unwire
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Wire.Reading

/-!
# Application-facing unwiring theorem and standalone result
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]
  {D : Type*} [Category* D] [Abelian D]

/-- Derived recovery by composition tests. -/
theorem unwire (W : ModuleCat.{0} ℤ ⥤ D) [W.Additive]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (counts : Detects W) (past : ∀ j : J, Finite {k : J // Nonempty (k ⟶ j)})
    {X Y : Chain J R} (hX : FinCoh X) (hY : FinCoh Y)
    (h : Xi (record W X) (record W Y)) :
    ∃ (P : Chain J R) (f : P ⟶ X) (g : P ⟶ Y), QE f ∧ QE g := by
  exact Wire.unwire W counts past hX hY h

theorem unwire_spec : BSDSpec.Laurent.Layers.Unwire := by
  intro D _ _ W _ _ _ J _ R _ X Y c p
  exact unwire W c p

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
