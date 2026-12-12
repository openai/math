module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measure
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleComparison

/-! Some helpers for measurements and widths. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups
open Nonstandard Grid

variable [M : World] [Arith M] [BandRules M]

variable {k β : ★ℝ} {v n m : ℕ} {N : ℕ → ℕ} {J K : Band}
variable {b : ValuedLattice (sLog k)}

lemma Wide.valid (h : Wide k n J) : Valid k J := h.1

lemma Wide.mono (h : Wide k n J) (e : m ≤ n) : Wide k m J :=
  ⟨h.1,h.2.mono (Nat.cast_le.mpr e)⟩

lemma exists_wide (h : Huge k) (n : ℕ) : ∃ J, Wide k n J :=
  Band.exists_holds h.log (Limited.natCast n)

lemma Valid.enlarge (v : Valid k J) (h : Huge k) (n : ℕ) :
    ∃ K, Wide k n K ∧ J ≤ K := by
  obtain ⟨K,w⟩ := exists_wide h n
  exact ⟨J ⊔ K, ⟨v.sup w.1 h.log.nonneg,
    Band.holds_sup h.log.nonneg w.2 le_sup_right⟩,le_sup_left⟩

lemma Valid.slide (h : Valid k J) {n : ★ℤ} (e : Limited (level (sLog k) n)) :
    Valid k (J.shift n) :=
  ⟨by rw [Band.left,Band.lo_shift,map_add]; exact h.1.add e,
   by rw [Band.right,Band.hi_shift,map_add]; exact h.2.add e⟩

lemma Valid.line (h : Valid k J) (i : Type) [FrameIx i] [Finite i] :
    (J.line i).Small (sLog k) := by
  have := ixOf_finite i
  exact h.small _

lemma level_lg (k : ★ℝ) (n : ★ℤ) :
    level (sLog k) n = lg k (twoRaised n).val := (lg_twoRaised k n).symm

namespace BandSelector

variable (d : BandSelector k β v N b)

include d

lemma giant : Giant k := ⟨d.huge⟩

lemma gap : Gap k (swell k β) := Gap.exp_rpow d.huge d.limited d.pos

lemma gap_end : Gap (swell k β) (sExp k) := Gap.rpow_end d.huge d.limited d.pos d.upper

lemma swell_giant : Giant (swell k β) := ⟨d.gap.upper⟩

variable {i : Type} [DecidableEq i] [Fintype i] [FrameIx i] {X Y : Case i}
open Matrix ValuedLattice

lemma ordered (w : Valid k J) (a : X.Good k) (c : Y.Good k)
    (f : X.F ≤ Y.F) (g : X.G ≤ Y.G)
    (h : ComparisonGauge (Subpower k) X.D Y.D 1) :
    d.run J X ≤ d.run J Y := by
  rw [← arr_id, ← Band.zMap_one]
  apply d.arr w a c
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨?_,?_,h⟩ <;>
    rwa [Matrix.map_one _ (map_zero _) (map_one _),
      ← PeriodBounds.FlagInterpolation.push_le,PeriodBounds.FlagInterpolation.push_one]

lemma regauge (w : Valid k J) (a : X.Good k) {D} (h : GaugeClose (Subpower k) X.D D) :
    d.run J (X.regauge D) = d.run J X := by
  have := d.giant
  have c : (X.regauge D).Good k := by obtain ⟨_,a⟩ := a; exact (a.regauge h).good
  exact (d.ordered w c a le_rfl le_rfl h.symm.gaze).antisymm
    (d.ordered w a c le_rfl le_rfl h.gaze)

end BandSelector

end OAI.AlgebraicGeometry.ZilberPink.Availability
