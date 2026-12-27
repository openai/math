module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ardy

/-!
# Bases smooth over an algebraic field
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace Plate

inductive WebBase (R : Type) [CommRing R] : Prop
  | mk {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (f : K →+* R) (hf : f.Smooth)

theorem WebBase.ardy {R : Type} [CommRing R] (h : WebBase R) : Ardy R := by
  obtain ⟨f,hf⟩ := h
  exact .mk f hf

end Plate

namespace Ad.Door

theorem Strip.webBase {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (D : Strip K) :
    Plate.WebBase D.R := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  have : Algebra.IsAlgebraic ℚ K := .of_injective K.val K.val.injective
  exact .mk (algebraMap K _) (RingHom.smooth_algebraMap.mpr inferInstance)

theorem Latch.webBase (L : Latch) : Plate.WebBase L.R := L.minus.webBase

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
