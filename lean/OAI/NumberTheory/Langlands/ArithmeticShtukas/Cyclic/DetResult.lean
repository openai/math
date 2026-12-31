module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Creator
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TurnStates

/-!
# Determinant states (interface)

Applied to the creator and its full-turn orbit on the scheme fiber, the
cyclic Satake result yields cycle classes in all turn configurations,
the determinants' trace laws, and a contraction formula.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix

universe u

variable {n : ℕ} {E : Type} {θ : Equiv.Perm E}

/-- Swap in context. -/
def crossing {R : Type} [CommRing R] (a : Word n E) (x y : Step n E) (b : Word n E) :
    Mat (a ++ x :: y :: b) (a ++ y :: x :: b) R :=
  tensor (1 : Mat a a R) (tensor (swap [x] [y]) (1 : Mat b b R))

/-- Rank-one list operations induced by cyclic action. -/
def Cycles.turnSpaces [NeZero n] (S : Cycles.{u} n E θ) : TurnSpaces.{u} E θ where
  cycle A := S.space (steps n A)
  rotate a x := (S.rotate (steps n a) [x.toStep n]).comp (S.transfer (List.map_append ..))
  swap a x y b :=
    (S.transfer (List.map_append ..).symm).comp
      ((S.act (crossing (steps n a) (x.toStep n) (y.toStep n) (steps n b))).comp
        (S.transfer (List.map_append ..)))

/-- Parameter with diagonal composite matrices (in standard bases). -/
def Diagonal (θ : Equiv.Perm E) (s : D n E ℂ) (roots : E → Fin n → ℂˣ) : Prop :=
  ∀ σ, (around θ s σ).val = Matrix.diagonal (fun i => (roots σ i : ℂ))

/-- Conclusion on specializing cyclic Satake to the two lists. -/
def DeterminantStates : Prop :=
  ∀ (n : ℕ) [NeZero n] (E : Type) [Finite E] (θ : Equiv.Perm E)
    (d : Lists n E) (s : D n E ℂ) (roots : E → Fin n → ℂˣ),
    Diagonal θ s roots →
    ∀ (O : Coordinate n E) (S : Cycles.{u} n E θ) (Φ : S.space []),
      States S Φ (O.point θ s) →
      ∃ t : TurnStates d roots S.turnSpaces,
        t.state (d.initial θ) t.orbit.z = S.act (creator d ℂ) Φ ∧
        ∀ v, S.act (creator d ℂ)ᵀ (t.state (d.initial θ) v) =
          ((mass d : ℂ) * t.orbit.row v) • Φ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
