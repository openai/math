module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top.Assertion

/-!
# Capstone supplement: TP cor:Ymult analogue

For arbitrary irreducibles, solutions of rank at least the central multiplicity.
Supplementary to and separate from Top's simultaneous (matched) results.
As there, a **changed geometry**, not a literal manuscript statement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY

open FundamentalCurve

set_option autoImplicit false

open Studio Gait Scale _root_.OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K]

/-- Realification (ordinary real and imaginary parts). -/
abbrev full (U : UDual K) (k : K) := Pack.mat Fanfare.reIm (fun _ => U.ρ k)

/-- At least central multiplicity in complex rank (raw rank / 4). -/
def High (R : Rates K) {D : Cadre K} {dye : D.Pigment}
    (B : Braid D dye) (T : TanShift D.E) (U : UDual K) : Prop :=
  Action (full U) ∧ ∀ S, Permit (full U) S →
    ∀ A : Finset ℕ, 2 ≤ A.card → (∀ x ∈ A, D.b x = 1) →
      let r : Echo.Radar K _ := ⟨R, S, withTime (full U)⟩
      4 * Wave.freq U {0} ≤ (((D.baseline S).orchestra B T r).auditorium A).rank

variable (K)

def Claim : Prop :=
  (∃ U : UDual K, 0 < Wave.freq U {0}) ∧
  ∃ R : Rates K, ∀ {ι : Type} [Fintype ι] (U : ι → UDual K),
    ∃ (D : Cadre K) (dye : D.Pigment) (B : Braid D dye),
      Nonempty (TanShift D.E) ∧ ∀ T : TanShift D.E,
        Site R B T ∧ ∀ i, High R B T (U i)

def Assertion : Prop :=
  ∃ (_ : HaveContact) (_ : HavePrimeDistribution)
    (B : Base) (_ : B.Valid) (T : Tower B) (_ : T.Valid),
    Claim T.K

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY
