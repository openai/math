module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Catalog

/-!
Calibrating a catalog using Marquetry and Mikado credentials.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Palace Marquetry Scale CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {T : Zoom A.E} {Y : Yard A p I} {D : ℝ≥0}
    {Δ X : Type} [AddCommGroup X] [Module T.target.R X]
    {m : Mooring T.target (Seam K) X}

/-- The incidence input from Marquetry at the stamp of a test. -/
def Pulls (T : Zoom A.E) (Y : Yard A p I) : Prop :=
  ∀ D w t t' le (e : ∀ n, Y.Judgments n D),
    (∀ n, Y.Descends D w t t' le n (e n)) →
    Opened T Y w D t t' le →
    (slots T Y D).IncK (fun n => Y.stamp D w t t' le _ (e (height p n)))

theorem calibrate {g : ∀ D, Link m (slots T Y D) Δ} {β} {q r : ℕ}
    (catalog : Catalog T Y q r (X := X) (Δ := Δ) β)
    (reports : ∀ᶠ D in atTop, Report (g D) (β D))
    (pulls : Pulls T Y)
    {P : Tablet K A.E.R} {V} {w : VPlace} (mem : w ∈ Y.S) (ne : w ≠ arch)
    (work : Y.Work P w V)
    (visible : Visible T Y w) :
    Calibrated P V Y.toTrunk (tower Y g) q r w := by
  obtain ⟨tags,valid,full,hj⟩ := work
  refine ⟨tags,valid,full,?_⟩
  filter_upwards [reports, catalog w mem ne, hj, visible] with D report c j v
  filter_upwards [c,j,v] with t ct jt vt
  filter_upwards [ct,jt,vt,eventually_ge_atTop t] with t' pay job opens le
  choose e he using job le
  let s : (tower Y g).Series D := fun n => Y.stamp D w t t' le n (e n)
  refine ⟨s,fun n => (he n).1,success (g := g) (e := e) report (pay le) ?_ ?_⟩
  · exact pulls D w t t' le e (fun n => (he n).2.1) (opens le)
  · intro n
    exact (he _).2.2

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
