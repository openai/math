module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Book
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Sheet
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Pair
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {k : Type} [Field k] {d : ℕ}

def Sheet.Lattice (S : Sheet k d) (ℓ : ℕ) : Prop :=
  ∃ (m : ℕ) (L : Fin m → S.X.Line) (c : ℕ), (∀ i, S.i.lineMap (L i) = 1) ∧ 0 < c ∧
    ∀ (t : ℕ) (z : KummerRoot.On (ℓ^t) (Sp k))
      (α : S.F.pair.H (ZMod (ℓ^t)) 2) (r : ℕ), r.Coprime (ℓ^t) →
      ∃ v : Fin m → Fin (ℓ^t),
        c • S.F.pair.π (ZMod (ℓ^t)) 2 α =
          (z.pull S.s).c1 ((∏ i, L i ^ (v i).val) ^ r)

/-- Existence of a Hermitian endpoint with split corners and a bounded lattice cutting out
relative classes. -/
class Hermitian : Prop where
  exists_sheet (k : Type) [Field k] [IsAlgClosed k] [OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FFAlg k]
      (p : ℕ) [Fact p.Prime] [CharP k p] {e : ℕ} (pos : 0 < e) :
    ∃ (S : Sheet k (p^e+1)) (P : Polynomial (Plane (Sp k)).Raw),
      Book (p^e+1) (Plane.F (Sp k)).H P ∧
      Casts (Plane.F (Sp k)).H P S.p S.u ∧
      Smooth S.s ∧ Smooth (S.i ≫ S.s) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → S.Lattice ℓ

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
