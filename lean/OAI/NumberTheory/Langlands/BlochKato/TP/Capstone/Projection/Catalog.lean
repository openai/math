module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Payout
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Report
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Thermal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Marquetry.Work

/-!
A catalog of payouts on a yard, indexed by stamp parameters.
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Palace Marquetry Scale CX Crown

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection


variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {A : Stage K} {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {T : Zoom A.E} {Y : Yard A p I} {D : ℝ≥0}
    {Δ X : Type} [AddCommGroup X] [Module T.target.R X]
    {m : Mooring T.target (Seam K) X}

def Card (T : Zoom A.E) (Y : Yard A p I) (d : ℝ≥0) (q r : ℕ)
    {X Δ : Type} [AddCommGroup X] [Module T.target.R X]
    (β : (Δ → X) → Δ → Bool → (slots T Y d).Line .wood)
    (w : VPlace) (t t' : ℝ≥0) (le : t ≤ t') : Prop :=
  Payout (heat T (Y.q d)).q (kiln T (Y.q d) w t t' le) q r β

def Catalog (T : Zoom A.E) (Y : Yard A p I) (q r : ℕ)
    {X Δ : Type} [AddCommGroup X] [Module T.target.R X]
    (β : ∀ d, (Δ → X) → Δ → Bool → (slots T Y d).Line .wood) : Prop :=
  ∀ w ∈ Y.S, w ≠ arch → ∀ᶠ d in atTop, ∀ᶠ t in atTop, ∀ᶠ t' in atTop, ∀ le : t ≤ t',
    Card T Y d q r (β d) w t t' le

abbrev tower (Y : Yard A p I) (g : ∀ d, Link m (slots T Y d) Δ) :
    LinkTower m p Δ Y.J :=
  ⟨Y.shelf, g⟩

set_option backward.isDefEq.lazyProjDelta false in -- speed for vial-to-tube defeq
lemma success
    {g : ∀ d, Link m (slots T Y d) Δ} {β}
    (report : Report (g D) β)
    {w : VPlace} {t t' : ℝ≥0} {le : t ≤ t'} {q r : ℕ}
    {e : ∀ n, Y.Judgments n D}
    (pay : Card T Y D q r β w t t' le) :
    let s : (tower Y g).Series D := fun n => Y.stamp D w t t' le n (e n)
    let f := (tower Y g).sample s
    (slots T Y D).IncK f →
    Sensible (T := T) (Y := Y) f →
    (tower Y g).Success (Y.b.ribbon K) q r s := by
  intro s f inc hf
  have pay' : Payout (slots T Y D).bill ((slots T Y D).test f) q r β := pay
  obtain ⟨measure, compares⟩ := pay'.compare report.equation
  exact ⟨inc,measure,report.respects _ hf,compares⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
