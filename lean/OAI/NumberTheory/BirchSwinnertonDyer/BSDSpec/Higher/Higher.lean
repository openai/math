module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Periods
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Independence of higher elliptic values
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Higher

def Theorem : Prop :=
  ∀ (b : ℕ), 2 ≤ b →
    ∀ (ι : Type) (E : ι → WeierstrassCurve ℚ) (m : ι → ℕ),
      (∀ i, (E i).IsElliptic) →
      (∀ i, b ≤ m i) →
      (Pairwise fun i j => m i = m j → Elliptic.NoQMap (E i) (E j)) →
      AlgebraicIndependent (Periods.field b) (fun i => (E i).LSeries (m i))

/-- A higher value determines both integer and rational isogeny class;
conversely it is unchanged under rational isogeny. -/
def Determination : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) (m n : ℕ),
    E.IsElliptic → F.IsElliptic → 2 ≤ m → 2 ≤ n →
    (E.LSeries m = F.LSeries n ↔ m = n ∧ ¬ Elliptic.NoQMap E F)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Higher
