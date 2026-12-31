module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Jubilee
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Trials
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Calibration
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Acute
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit.Finite
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Picnic

/-!
Combining credentials on a trial to get the genuine projection.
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
  {tr : Routes c S}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]
  [PeriodRings]

theorem genuine {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {q r : ℕ} {mode : I → Mode c J} {z : Zenith R c.χ A e}
    {a : Axes A.b} {f : Orb z.sound c.q S} {d₀ : Dress e tr}
    {P : Marquetry.Tablet K A.S.E.R} {m : Mooring A.Z (Seam K) X}
    (picnic : Picnic r mode z tr a f d₀) (hw : total mode = 2 * q)
    (showcase : Mikado.Exhibit z tr a d₀)
    (canvas : Marquetry.Canvas A.S p P)
    (ferry : Ferry a f c.R m)
    (acute : PairAcuteAPI K)
    (marquetry : Marquetry.API K)
    (pulls : ∀ b, Pulls A.T (yard a d₀ b)) :
    Genuine P A.T S c.R.P a.J q r m := by
  filter_upwards [
    Board.ready, visits picnic hw ferry, visibility showcase,
    seasoning marquetry canvas a d₀, beating acute a d₀]
    with b ready visit visible season beat
  obtain ⟨t,catalog⟩ := visit
  obtain ⟨V,seasoned,work⟩ := season
  refine ⟨t.tied,V,seasoned,t.tower,t.projects ready (t.paired beat),?_⟩
  intro w mem ne
  have ok := calibrate (m := m) (g := t.tower.link) catalog t.reports
    (pulls b) mem ne (work w mem ne) (visible w mem ne)
  exact ok

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
