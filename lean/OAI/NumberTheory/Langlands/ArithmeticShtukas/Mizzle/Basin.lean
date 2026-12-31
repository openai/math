module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Gift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Cuts

/-!
# Pooling seam in one basin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open Cache DG CategoryTheory Mountain

variable {M : Type} [GeneralizedBooleanAlgebra M] {X Y : Dial}

/-- A family of choices whose targets split. -/
def Cistern {A B : DGCat.{0}} (P : M → Prop) (g : M → Set (Nick M A B)) : Prop :=
  ∃ f : M → Nick M A B, (∀ m, P m → f m ∈ g m) ∧ Cuts P (fun m => (f m).tgt)

/-- One basin at a fixed width (e.g. label + bar*a). -/
structure Basin (P : M → Prop) (mass : M → ℝ) (g : M → Gift M X Y) (width : ℚ) : Prop where
  rate : ∃ s, ∀ m, P m → (g m).rate = (mass m)⁻¹ * s
  T : Cistern P (fun m => (g m).T width)
  S : Cistern P (fun m => (g m).S width)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
