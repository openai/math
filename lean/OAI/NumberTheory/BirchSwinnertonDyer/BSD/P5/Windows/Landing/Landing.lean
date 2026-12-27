module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Measures
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Select
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Ticket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Action
import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Original.Coach

/-!
# Long versus short recurrence

Recovery through comparison in the pro-category.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped TensorProduct

namespace BSD.P5.Windows.Landing
open P4 Relative OpenPort Invariant Common P3 Germ Vol Depth SharedCat

lemma compare {B : Basin} (d : Datum B) (p : Port)
    (i : Precision.Index) (D : Disk) (n : ℤ) :
    Nonempty (View (diskH i D n) (analyticY d p.S p.guarded) (longY d p)) := by
  obtain ⟨v⟩ := longY_compare d p (diskRealization i D ⋙ Pro.const) n
  exact ⟨v.pull Pro.const (cohoThrough _ _ _)⟩

lemma plots_long {B : Basin} (d : Datum B) (p : Port) (Y : Entries p.S)
    (b : ℂ ⊗[ℤ] (Y.obj.obj ⟶ Y.obj.obj)) (i : Precision.Index) (φ : ℂ → ℝ)
    (h : Plots i (act (analyticY d p.S p.guarded) Y Y b) φ) :
    Plots i (act (longY d p) Y Y b) φ := by
  let v D n := (compare d p i D n).some
  exact h.of_iso (fun D n => (v D n).atObj _) (fun D n => (v D n).act_natural Y Y b)

/-- Whole parameter family. -/
structure Request (B : Basin) (V : Primary) where
  datum : Datum B
  port : Ports V
  proj : ℂ ⊗[ℤ] (V.obj ⟶ V.obj)
  idem : tcomp proj proj = proj

def allPorts (B : Basin) (V : Primary) : Caravan B.R.P.up (Request B V) where
  T i := i.port.1.T
  Q i := (longY i.datum i.port.1).obj i.port.entry
  b i := act _ _ _ i.proj
  idem i := act_sq _ _ i.idem

lemma ticket (B : Basin) {V : Primary} (low : V.Low) : (allPorts B V).Ticket := by
  refine ⟨itinerary low (fun i : Request B V × ℤ => i.1.datum)
    (fun i => i.1.port) Prod.snd (fun i => i.1.proj) (fun i => i.1.idem), ?_⟩
  exact Original.longY_freight (fun i : Request B V × ℤ => i.1.datum) (fun i => i.1.port) Prod.snd

public section

theorem measured_window (B : Basin) {V : Primary} (low : V.Low) {a : ℝ} (ha : 0 < a) :
    ∃ d, ∀ᶠ T in atTop, ∀ S, Window T S →
    ∃ (hs : Guarded S) (hv : Entry S V), ∀ (D : Datum B) (b : ℂ ⊗[ℤ] (V.obj ⟶ V.obj)),
      tcomp b b = b → ∀ φ,
      Plots default (act (analyticY D S hs) ⟨V,hv⟩ ⟨V,hv⟩ b) φ →
      ∃ μ, Measured a d T φ μ := by
  obtain ⟨τ,t,ht⟩ := (allPorts B V).estimates (ticket B low) ha
  obtain ⟨U,hu⟩ := (eventually_entry V).exists
  refine ⟨τ, ?_⟩
  filter_upwards [eventually_ge_atTop t, eventually_ge_atTop Long.threshold,
    eventually_ge_atTop (T₀^2), window_subset U] with T hT hge hbig hU S hS
  obtain ⟨g,hg,hg'⟩ := hS.large
  let p : Port := {
    T := T
    ge := hge
    big := hbig
    S := S
    spaced := fun q hq => lt_of_not_ge fun h => hq (hS.small q h)
    cost := hS.bound
    giant := g
    giant_mem := hg
    giant_large := hg'
  }
  have hv : Entry S V := hu.subset (hU S hS)
  refine ⟨p.guarded, hv, fun d b hb φ hφ => ?_⟩
  exact ht ⟨d,⟨p,hv⟩,b,hb⟩ hT φ (plots_long d p ⟨V,hv⟩ b _ _ hφ)

end

end BSD.P5.Windows.Landing

end OAI.NumberTheory.BirchSwinnertonDyer
