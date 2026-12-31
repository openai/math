module

import Mathlib.Topology.Semicontinuity.Basic
public import OAI.NumberTheory.Langlands.CutLimit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space
public import OAI.NumberTheory.Langlands.CutObs
import OAI.NumberTheory.Langlands.CutGauge

/-!
# Spans of constants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter
open scoped Topology

namespace Space.Gauge

variable {S : Space} (h : S.Gauge)

theorem closed_flat : IsClosed {X | h.Flat X} := by
  simpa [RawPP.Height.Flat, preimage] using (h.lsc_cut.isClosed_preimage 0)

variable {ι : Type*} {f : ι → Cut S}

theorem flat_limit {l : Filter ι} [l.NeBot] {X}
    (e : Tendsto f l (𝓝 X)) (k : ∀ᶠ i in l, h.Flat (f i)) : h.Flat X :=
  h.closed_flat.mem_of_tendsto e k

theorem flat_span (b : BddAbove (range f)) (k : ∀ i, h.Flat (f i)) : h.Flat (Cut.span f) :=
  Cut.span_induction b h.flat_bot (fun _ _ hu hv => hu.sup hv) h.closed_flat k

theorem flat_finset_sup {a : Finset ι} (k : ∀ i ∈ a, h.Flat (f i)) : h.Flat (a.sup f) := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | insert i a _ ih =>
    rw [Finset.sup_insert]
    exact (k _ (Finset.mem_insert_self ..)).sup (ih fun _ hi => k _ (Finset.mem_insert_of_mem hi))

end Space.Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
