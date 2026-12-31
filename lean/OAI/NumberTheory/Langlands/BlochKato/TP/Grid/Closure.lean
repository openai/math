module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Theory
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Produce
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Restrict
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Masks
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge.Extend
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.System.OK.Chart
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Rows
import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Sums

/-!
# Supplying the Grid theorem
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open scoped ENNReal


theorem theory : Theory := by
  constructor
  intro P S _ _ _ _ _ _ _ X
  constructor
  · intro A ok g hg
    obtain ⟨h,e⟩ := Gauge.lift_closed ok hg
    exact ⟨e,h.rule,h.restrict ok,
      fun hd he hf hb _ _ ne ↦ h.rule.contact ok hd he.high hf.high hb.high ne⟩
  · exact fun ok _ _ hd ↦ ok.chart hd
  · exact fun ok ok' _ _ hg hh _ _ h ↦ Gauge.lift_rows ok ok' hg hh h
  · exact fun ok _ _ hg hh _ h ↦ Gauge.lift_sums ok hg hh h
  · exact fun ok _ _ hg hh _ _ h ↦ Gauge.two_masks ok hg hh h

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
