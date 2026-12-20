module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.TB

/-!
# Twisted image bundle

Factor a morphism. Charge is automatic via `TB.Hom.charge_of_surjective`.
-/

public section
open Matrix Function
namespace AlgebraicGeometry.Scheme.TB

variable {i j k : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k]
variable {X : Scheme.{0}} {A : X.TB i} {C : X.TB k}

/-- If the raw image is free and the inclusion remains injective at v1,
it too is a twisted bundle. -/
lemma Hom.image {F : Matrix j i X.R0} {G : Matrix k j X.R0}
    (h : A.Hom C (G * F))
    (hF : Function.Surjective F.mulVec) (hG : Injective (G.map X.v1).mulVec) :
    ∃ B : X.TB j, A.Hom B F ∧ B.Hom C G := by
  obtain ⟨U, hU⟩ := Matrix.mulVec_surj_iff.mp (Matrix.mulVec_surj_map hF X.v0)
  let T := F.map X.v1 * A.mat * U
  have g : G.map X.v1 * T = C.mat * G.map X.v0 := by
    unfold T
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, h.eq, Matrix.map_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hU, Matrix.mul_one]
  have f : F.map X.v1 * A.mat = T * F.map X.v0 := by
    apply mul_left_cancel_of_injective hG
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, h.eq, Matrix.map_mul,
      ← Matrix.mul_assoc _ T, g, Matrix.mul_assoc]
  have t : Function.Surjective T.mulVec := by
    intro x
    obtain ⟨y, rfl⟩ := mulVec_surj_map hF X.v1 x
    obtain ⟨z, rfl⟩ := A.equiv.surjective y
    exact ⟨F.map X.v0 *ᵥ z, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec]⟩
  exact ⟨⟨T, (mulVec_surjective_iff_isUnit.mp t).mat_isEquiv⟩, f, g⟩

end AlgebraicGeometry.Scheme.TB
