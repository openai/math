module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Box
public import OAI.NumberTheory.Langlands.DegreesPair

/-!
# Transverse trace bounds (Paper 9)

The pure-surplus version of BoxEnergy suffices even for SW X8.
For the incoming Trace laws see the mathematical requirements
of SW X7 and SR:19 (stability, §19.3).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HS

variable {X H : Type*} [PseudoMetricSpace X]

/-- Proximal output Z, using the *time-one* prox of the scaled mixture. -/
abbrev joint (D : DegreePair X) (a b : ℝ) : X → X :=
  (D.mix a b).prox 1

/-- Effective surplus above intercept. -/
def above (D : DegreePair X) (c a b : ℝ) (x : X) : ℝ :=
  D.surplus a b x / (a*b) - c

/-- Proximal gap with center x and competitor y. -/
def miss (D : DegreePair X) (a b : ℝ) (x y : X) : ℝ :=
  (D.mix a b).M 1 x - D.mix a b y + dist x y ^ 2 / 2

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Pays (D : DegreePair X) (w : X → H) (c : ℝ) (simple : Set X) : Prop :=
  ∀ ⦃a b⦄, 0 < a → 0 < b →
    BoxEnergy simple (w ∘ joint D a b) (fun x e => above D c a b x ≤ e)

def Stable (D : DegreePair X) (w : X → H) (c : ℝ) : Prop :=
  ∀ ⦃a b⦄, 0 < a → 0 < b → ∀ x ⦃y⦄, y ∈ D.dom →

    dist (w y) (w (joint D a b x)) ^ 2 ≤
      4 * miss D a b x y * (above D c a b x + miss D a b x y / (a*b))

/-- Transverse energy laws for a pair of degrees with an intercept lower bound c.
Values of w outside the joint domain are inessential. -/
structure Trace (D : DegreePair X) (w : X → H) (c : ℝ) : Prop where
  reserve : D.HasReserve c
  stable : Stable D w c
  pays : Pays D w c Set.univ

end OAI.NumberTheory.Langlands.BlochKato.HS
