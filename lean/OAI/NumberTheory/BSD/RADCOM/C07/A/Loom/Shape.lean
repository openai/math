module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Syntax
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs

/-!
# Shapes and sign/translation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Function

/-- Shape at diagonal widths. -/
def Shape.diag (Y Z : Finset ℕ) (A C : HMat ℕ) : Shape :=
  ⟨Y,Z,A.diagonal,C.diagonal⟩

variable {Λ : Type*} [AddCommGroup Λ]

/-- Signed translation. -/
def SignedTag (g : Λ → Λ) : Prop :=
  ∃ t, (∀ x, g x = x + t) ∨ (∀ x, g x = -x + t)

theorem SignedTag.id : SignedTag (fun x : Λ => x) :=
  ⟨0,Or.inl fun x => (add_zero x).symm⟩

theorem SignedTag.plus (t : Λ) : SignedTag (fun x => x + t) := ⟨t,Or.inl fun _ => rfl⟩

theorem SignedTag.bijective {g : Λ → Λ} (h : SignedTag g) : Bijective g := by
  rcases h with ⟨t,h|h⟩
  · rw [funext h]
    exact (Equiv.addRight t).bijective
  · rw [funext h]
    exact ((Equiv.neg Λ).trans (Equiv.addRight t)).bijective

/-- Label matching by signed translations. -/
def Pairing.Signed (p : Pairing Λ) : Prop :=
  ∀ i ∈ p.s, SignedTag (p.tag i)

end OAI.NumberTheory.BSD.RADCOM.Cones
