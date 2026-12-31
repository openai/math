module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Board
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.GD
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Twist
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ULScalarBase

/-!
# The Script witness verification criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script ED
open scoped Ac

variable {P V α : Type} [AddCommGroup P] [Lattice P] [Module ℝ P] [Poles P]
  [Division] [TorsionData] [AddCommGroup V] [Module Torsion.P V]
variable {I : Type} (U : UFrame I) {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Scalar (C i)] [∀ i, Tensor (C i)]
variable [Serre.Available.{0}]

/-- With some spectator `Z` of volume 1 the raw layout gives witness actors. -/
def Secure (a : ∀ i, Raw (C i) (α → P))
    (γ : ∀ i, α → Pigment V (a i).Y) : Prop :=
  ∃ Z : (U.ranked C).cat, len _ Z = 1 ∧
    ∀ (b : Board (U.ranked C).cat α P V) {h : V → ℝ} (_ : b.Valid h)
      (c : Raw.Coding (fun i => (a i).twist (Z.rep i)) b.grid)
      (_ : ∀ p k l, b.lane k l p = c.cols p
        (fun i => (tLeft (Z.rep i)).columns (γ i k l))),
      b.Witnessed

/-- Global security after compulsory diagonal reindexing. -/
def GS (A : ∀ i, Raw (C i) P) (γ : ∀ i, ℕ → Pigment V (A i).Y) : Prop :=
  ∀ (m : Menu) (ℓ : m.α ↪ ℕ),
    Secure U (Raw.layout A m) (Raw.palette A γ m ℓ)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
