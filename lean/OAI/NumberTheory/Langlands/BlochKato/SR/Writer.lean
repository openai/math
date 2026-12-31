module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Stitch
public import OAI.NumberTheory.Langlands.BlochKato.SR.Lease
public import OAI.NumberTheory.Langlands.BlochKato.EngineSplit

/-!
# SR supply-to-book interface

Aiming for the pressure book provided we can produce engines and calibration nets
with catalyst leases. The lease must afford certain fixed prices even as
calibration colors progress.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} (B : Movie K n m) (S : Roll K)

/-- Screen properties. -/
structure Screen.Rented {B : Movie K n m} {S} (T : Screen B S) : Prop where
  leased : T.Leased
  wet : T.Wet
  split o i : (T.view o i).SplitOK

/-- Screens with tiny permanent catalyst longitude bound, any color minimum. -/
def Supply : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ζ : ℝ, 0 < ζ → ∀ l : ℕ, ∃ T : Screen B S,
    T.Rented ∧ T.price ≤ C ∧ T.ζ ≤ ζ ∧ l ≤ T.top

def Writer : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} (B : Movie K n m) (S : Roll K) (c : Cast B) {b : ℝ},
    B.SR S b → Supply B S → Book (R := c.music S) Device.Ripe ((m : ℝ)/n)

end OAI.NumberTheory.Langlands.BlochKato.SR
