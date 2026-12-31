module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Geometry
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Diamond
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Prefixes
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit.Detection

/-!
Completing the uniqueness credentials.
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

def Paired : Prop :=
  ∀ᶠ D in atTop, ∀ i j, i ≠ j → ∀ z,
    (t.tower.link D).Dark i z → (t.tower.link D).Dark j z → z = 0

theorem projects (ready : b.Ready) (pair : t.Paired) :
    t.tower.Projects (mass (Δ × ι) S) := by
  refine ⟨t.coherent, t.identifies, t.detects, pair, ?_⟩
  classical
  have wet : (S.erase arch).Nonempty :=
    ⟨_, Finset.mem_erase.mpr ⟨here_ne tr.safe, pin_mem tr.safe⟩⟩
  have crit := diamond (Q := (yard a d₀ b).q 0) d₀.main.seated.toCrew
    e.ready.toPrimed e.chord ready.aPos.le ready.a_lt_C.le (tr.safe.arch _) wet
  exact crit

end Visit

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
