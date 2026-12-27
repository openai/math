module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Datum.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Estimates
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Records

/-!
# Long-window bounds uniformly in invariant coefficients, pre Euler comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency

open _root_.CategoryTheory CategoryTheory Limits MeasureTheory
open Common P4 Invariant Relative OpenPort P3 Germ
open scoped TensorProduct

open Windows Filter

theorem both (B : Basin) {X : Primary} (hl : X.Low) {a : ℝ} (ha : 0 < a) :
    ∃ t, ∀ᶠ T in atTop, ∀ S, Window T S →
      Guarded S ∧ Entry S X ∧
      ∀ (d : Datum B) (b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)), tcomp b b = b →
        ∃ μ, Measured a t T (d.phi X b S) μ := by
  obtain ⟨t, h⟩ := measured_window B hl ha
  refine ⟨t, ?_⟩
  filter_upwards [h] with T hT S hw
  obtain ⟨hs,hx,h⟩ := hT S hw
  exact ⟨hs,hx, fun d b hb => h d b hb _ (d.plots hs hx hb _)⟩

theorem decay {B : Basin} (d : Datum B) {X : Primary} (hl : X.Low)
    {b : ℂ ⊗[ℤ] (X.obj ⟶ X.obj)} (hb : tcomp b b = b) :
    Decay (d.phi X b) := by
  intro a ha
  obtain ⟨t,h⟩ := both B hl ha
  exact ⟨t,h.mono fun _ hT S hw => (hT S hw).2.2 d b hb⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Currency
