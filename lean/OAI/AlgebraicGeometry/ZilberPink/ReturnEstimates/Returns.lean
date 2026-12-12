module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.AlignedModel
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ExactLocus
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SectorBound

/-!
# Coarse and fine returns
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period OAI.NumberTheory.Transcendence Groups

/-- Coordinate and period proximity for fine returns. -/
def RootModel.close {ι : Type} [Fintype ι] {i : FI} {X : AffineSystem i}
    (D : RootModel ι X) (π : i → ι) (j : X.patch)
    (x : ι → ℂ) (ε : ℝ) (m : D.Y.Mark) : Prop :=
  dist (D.place m) x ≤ ε ∧
  ∀ a b, dist ((X.V.P (D.f.lift m)).val a b) ((X.P j (x ∘ π)).val a b) ≤ ε

variable [M : World] [Arith M]

variable {i : ★ FI}

/-- Fine returns at all sufficiently high polynomial scales (asking
only for unboundedness of k on those scales). -/
def Fine (A : InternalSystem) (u : ★ ℝ)
    (π : ★ (A.i → i)) (j : ★ A.X.patch)
    (r : Chart i) (x : Space i)
    (D : ★ (RootModel i A.X)) : Prop :=
  ∀ n : ℕ, ∃ (k η ε : ★ ℝ) (S : ★ (Set D.Y.Mark)),
    u^n ≤ k ∧ Huge k ∧
    Limited η ∧ st η ∈ Set.Ioo 0 1 ∧
    (∀ a : ℕ, ε ≤ sExp (-((a : ★ ℝ)*k))) ∧
    ☆(Supply D.Y D.cc S (finePrice k η)) ∧
    ☆(S ⊆ D.region π j r x) ∧
    ☆(∀ m ∈ S, D.close π j x ε m) ∧
    (∀ m : ★ D.Y.Mark, ☆(m ∈ S) → MatchedSample u x ☆(D.place m))

structure Returns (A : InternalSystem) (u : ★ ℝ)
    (π : ★ (A.i → i)) (j : ★ A.X.patch)
    (r : Chart i) (x : Space i)
    (D : ★ (RootModel i A.X)) : Prop where
  aligned : ☆(D.Aligned π j r x)
  coarse : ∃ C, Subpower u C ∧ 1 ≤ C ∧ ☆(D.Coarse π j r x C)
  fine : Pays (.poly u) x → Captures (.low u) r x → Fine A u π j r x D

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
