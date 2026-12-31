module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Doubling
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit.Diamonds
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit.Detection
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.ProjectionReport

/-!
Activating pair detection on a visit.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S} {h : A.Sound R}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

namespace Visit
variable {a : Axes A.b} {f : Orb h c.q S} {d₀ : Dress e tr}
    {b : Board} {m : Mooring A.Z (Seam K) X} (t : Visit a f d₀ b m)

private lemma lands :
    ∀ᶠ D in atTop, ∀ z j k, reaches A.T (yard a d₀ b) D (t.output D z j k) := by
  filter_upwards [t.authentic.compares.1] with D land z j k
  exact land (t.lift z) j k

private lemma compat (D z j k) :
    release A.T (yard a d₀ b) D (t.output (2*D) z j k) = t.output D z j k :=
  t.authentic.compares.2.1 D (2*D) (le_mul_of_one_le_left bot_le one_le_two) (t.lift z) j k

theorem paired (beat : ∀ᶠ D in atTop, Beat A.T (yard a d₀ b) D) :
    t.Paired := by
  have step := doubles (T := A.T) (Y := yard a d₀ b) (m := m)
    (Δ := Δ) (g := t.tower.link) (β := t.output) beat t.reports t.lands t.compat
  have solve := pair step t.detects
  exact solve

end Visit

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
