module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Strong
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Generic
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Propagation by birational pullback
-/

noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function


variable {k : Type} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fld.Generic]

public lemma br_birational (Y : SchFT k) [Smooth Y.π] [IsIntegral Y.X]
    {X : Scheme.{0}} (f : X ⟶ Y.X)
    (U : Y.X.Opens) (ne : U ≠ ⊥) [IsIso (f ∣_ U)]
    (hℓ : (ℓ : k) ≠ 0) : Injective (brPullZ ℓ f) := by
  have : Nonempty U.toScheme := (show (U : Set Y.X).Nonempty from Set.nonempty_iff_ne_empty.mpr
    (fun h => ne (SetLike.coe_injective h))).to_subtype
  let g := inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι
  have e : g ≫ f = U.ι := by simp [g]

  let η : Sp U.toScheme.functionField ⟶ U := U.toScheme.fromSpecStalk (genericPoint _)
  intro a b h
  apply Fld.Generic.brZ Y (η ≫ U.ι) hℓ
  rw [← e]
  simp only [brPullZ_comp_apply, h]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
