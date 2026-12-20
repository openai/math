module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate.CurveZero
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.ExpU
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusGerm

/-!
# Exclusion: uniform bound for pointed Frobenius labels

The bound can depend on the (fixed) Frobenius power n, but not on the
coefficient exponent t.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open Et OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

variable {k : Type} [Field k] {P : SchPair}

/-- Image in H² of units of the absolute class, using μ coordinates z. -/
def absBr {n : ℕ} (z : KummerRoot.On n P.X) (v : P.H (ZMod n) 2) : Mu.br P.X :=
  Mu.expU z 2 (P.π (ZMod n) 2 v)

/-- Uniform bound for all labels v of weight q with zero curve pullbacks. -/
def Bound (s : P.X ⟶ Sp k) (ℓ q : ℕ) (f : P.Hom P) : Prop :=
  ∃ B : ℕ, ∀ (t : ℕ) (z : KummerRoot.On (ℓ^t) (Sp k)) (v : P.H (ZMod (ℓ^t)) 2),
    CurveZero s v → f.pull (ZMod (ℓ^t)) 2 v = q • v →
      ∃ b : ℕ, 0 < b ∧ b ≤ B ∧ b • absBr (z.pull s) v = 0

/-- Exclusion over an algebraic closure of a finite field. -/
class Exclusion : Prop where
  bound {k : Type} [Field k] [IsAlgClosed k] [FFAlg k]
      (p : ℕ) [Fact p.Prime] [CharP k p]
      (Y : SchFT k) [IsProjective Y.π] [Smooth Y.π] [IsIntegral Y.X]
      (dim : Order.krullDim Y.X = 2)
      (ℓ : ℕ) [Fact ℓ.Prime] (ne : ℓ ≠ p) :
    ∃ (X D : SchFT k) (g : X ⟶ Y) (i : D ⟶ X) (_ : IsClosedImmersion i.hom),
      IsProjective X.π ∧ Smooth X.π ∧ IsIntegral X.X ∧ Order.krullDim X.X = 2 ∧
      (∃ V : Y.X.Opens, V ≠ ⊥ ∧ IsIso (g.hom ∣_ V)) ∧
      Smooth D.π ∧ IsIntegral D.X ∧ Order.krullDim D.X = 1 ∧
      ∀ᶠ n in highly, ∀ f : (pair i.hom).Hom (pair i.hom),
        f.map = (highFrob p X n).hom → Bound X.π ℓ (p^n) f

end OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceTate
