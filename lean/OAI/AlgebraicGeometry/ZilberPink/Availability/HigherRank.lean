module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MeasurementFamily

/-! Higher-rank markers. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

open ValuedLattice Matrix
variable {T : Type*} {k : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
variable {i j : Type} [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

open PeriodBounds.MarkedSystems.FormalFlags

omit [BandRules M] in
lemma Case.carries_marker {f : Matrix j i (★ℝ)} (c : MaxEntry (Subpower k) f) :
    (marker i).Carries k (marker j) f := by
  refine ⟨?_,?_,ComparisonGauge.unit.mpr c⟩ <;> intro p x hx <;>
    exact ModuleFlag.mem_jump.mpr fun h => by rw [ModuleFlag.mem_jump.mp hx h, Matrix.mulVec_zero]

variable [FrameIx i] {J : Band}

lemma BandSelector.marker {β b} (d : BandSelector k β v N b) (w : Valid k J) :
    d.run J (Case.marker i) = rack (fun _ => d.run J (Case.marker Unit)) := by
  have := d.giant
  refine le_antisymm ((le_rack ..).mpr fun a =>
    d.arr w Case.good_marker Case.good_marker (Case.carries_marker ?_))
    ((rack_le ..).mpr fun a => d.arr w Case.good_marker Case.good_marker
      (Case.carries_marker ?_))
  · rw [map_eye,eye]; exact (max_basisMap _).transpose
  · rw [map_pin]; exact max_basisMap _

lemma MeasurementSystem.marker {s : MeasurementSystem k v N T}
    (h : s.Heard (fun _ => Case.marker Unit) (fun _ => 1))
    (w : Valid k J) :
    s.traffic.Sync (fun t => (s.d t).run J (Case.marker i)) :=
  (SynchronizedClass.Sync.rack (w.line i) (fun _ => h.sync w)).congr fun t => by
    simp only [signals,untwist_one]
    exact ((s.d t).marker w).symm

end OAI.AlgebraicGeometry.ZilberPink.Availability
