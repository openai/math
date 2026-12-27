module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.HeatCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Scale
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Transport

/-!
# Elliptic heat quantities

`H` is mean elliptic energy (primitive charge; per hyp area, i.e.
factor 1/4 compared to disk density). Only used for `Easy` pairs.

`roast` heats by discrete prox steps; `StrongSeed` is the
analytic estimate needed in the ladder.

Spec equations `H_eq` (HeatAccess), `roast_eq`, not definitional.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad

open RS RS.Modular MeasureTheory

variable {S : World} {I : Span}

@[expose] def skyArea := (arena.total volume).toReal

/-- Implementation of elliptic pair energy. -/
noncomputable def rawH (P : Couple S I) : ℝ := by
  exact J arena (sky P.1 P.2) / skyArea

private noncomputable opaque hpack (P : Couple S I) : {v : ℝ // v = rawH P} :=
  ⟨_, rfl⟩

/-- Mean elliptic energy. -/
noncomputable def H (P : Couple S I) : ℝ := (hpack P).val

lemma H_rawH (P : Couple S I) : H P = rawH P := (hpack P).property

private noncomputable opaque rpack (n : ℕ) (P : Couple S I) :
    {v : Couple S I //
      v = ((prox n (sky P.1 P.2) UpperHalfPlane.I).head,
           (prox n (sky P.1 P.2) UpperHalfPlane.I).tail)} :=
  ⟨_, rfl⟩

/-- Heated pair (agreement on sky pair is a theorem under `Easy`). -/
def roast (n : ℕ) (P : Couple S I) : Couple S I := (rpack n P).val

theorem roast_eq (n : ℕ) (P : Couple S I) :
    roast n P = ((prox n (sky P.1 P.2) UpperHalfPlane.I).head,
                 (prox n (sky P.1 P.2) UpperHalfPlane.I).tail) :=
  (rpack n P).property

/-- Strong heat-seed estimate relative to the conjugate pair. -/
@[expose] def StrongSeed (A : S.Pad I (Fin 2)) (ε C : ℝ) : Prop :=
  ∀ P : Couple S I, Easy P → ∀ n : ℕ,
    apart (roast n P) P + n * H (roast n P) ≤
      ε * S.r + C * (n / (S.k : ℝ) + apart P (A.bar, A))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad
