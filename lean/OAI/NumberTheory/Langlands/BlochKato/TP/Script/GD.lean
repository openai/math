module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Diagonal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.RawTensor
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Menu

/-!
# Global Script dominance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script ED

namespace Board

variable (V α : Type)

abbrev Ar : (α × Lens V) → Type := fun l => l.2.Index

variable {V α}

abbrev pal {C : Ac.{0}} [Abel C] {Y : C} (γ : α → Pigment V Y) :
    Pal (Ar V α) Y := fun l => γ l.1 l.2

abbrev valid [Division] [TorsionData]
    (l : α × Lens V) : Prop := l.2.Valid

end Board

variable {I : Type} (U : UFrame I) {C : I → Ac.{0}} [∀ i, Abel (C i)]
  [∀ i, Tensor (C i)] [∀ i, Measured (C i)] [∀ i, Scalar (C i)]
variable {P V : Type} [AddSemigroup P]
  [Division] [TorsionData]

abbrev Raw.layout (A : ∀ i, Raw (C i) P) (m : Menu) (i : I) :=
  Raw.tensor m.s m.e (fun _ => A i)

abbrev Raw.palette (A : ∀ i, Raw (C i) P) (γ : ∀ i, ℕ → Pigment V (A i).Y)
    (m : Menu) (ℓ : m.α ↪ ℕ) (i : I) :
    m.α → Pigment V (Raw.layout A m i).Y :=
  pigment m.s m.e (fun k => γ i (ℓ k))

def GD (A : ∀ i, Raw (C i) P) (γ : ∀ i, ℕ → Pigment V (A i).Y) : Prop :=
  ∀ (m : Menu) (ℓ : m.α ↪ ℕ), Compulsory.Dominates U Board.valid
    (Raw.layout A m) (fun i => Board.pal (Raw.palette A γ m ℓ i))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
