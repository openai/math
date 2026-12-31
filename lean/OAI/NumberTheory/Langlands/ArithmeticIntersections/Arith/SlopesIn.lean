module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithBs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Closure for slope bounds
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open MeasureTheory

variable {R : Arith}

namespace Bundle

variable {A B : R.Bundle} {a b c d : ℝ}

section

variable [Coherent R]

theorem slopesIn_iff_inRange : A.SlopesIn a b ↔ A.hn.InRange a b := by
  have e : A.degree.total = A.deg := EReal.coe_eq_coe_iff.mp (A.degree.coe_total.trans A.d_top)
  rw [Score.InRange, hn, Degree.constant_le_hn_iff, Degree.hn_le_constant_iff,
    e, Sb.rk_top]
  exact ⟨fun h => ⟨h.lower, h.upper⟩, fun h => ⟨h.1, h.2⟩⟩

theorem boundedSlopes_iff_bounded : A.BoundedSlopes ↔ A.hn.Bounded :=
  exists_congr fun _ => exists_congr fun _ => slopesIn_iff_inRange

theorem slopesIn_iff_ae : A.SlopesIn a b ↔ ∀ᵐ x ∂A.slope, x ∈ Set.Icc a b :=
  slopesIn_iff_inRange.trans (Score.ae_mem_iff ..).symm

namespace SlopesIn

theorem widen (ha : A.SlopesIn a b) (hl : c ≤ a) (hu : b ≤ d) : A.SlopesIn c d :=
  slopesIn_iff_ae.mpr ((slopesIn_iff_ae.mp ha).mono (fun _ hx => Set.Icc_subset_Icc hl hu hx))

theorem iso (ha : A.SlopesIn a b) (e : IsoA A.obj B.obj) : B.SlopesIn a b := by
  rw [slopesIn_iff_ae, ← A.slope_iso B e]
  exact slopesIn_iff_ae.mp ha

theorem hn_ge_top (ha : A.SlopesIn a b) (h : c ≤ a) : A.hn.ge c = ⊤ := by
  have l := (slopesIn_iff_inRange.mp ha).1 c
  rwa [Score.ge_constant, ite_eq_left h, top_le_iff] at l

theorem hn_ge_bot (ha : A.SlopesIn a b) (h : b < c) : A.hn.ge c = ⊥ := by
  have u := (slopesIn_iff_inRange.mp ha).2 c
  rwa [Score.ge_constant, ite_eq_right h.not_ge, le_bot_iff] at u

theorem mor_zero (ha : A.SlopesIn a b) (hb : B.SlopesIn c d)
    (h : d < a) (f : Mor A.obj B.obj) : f = 0 := by
  have := A.map_hn B f a
  rwa [ha.hn_ge_top le_rfl, hb.hn_ge_bot h, Mor.push_top, ← Mor.ker_aid,
    Mor.range_le_ker_iff, Mor.seq_aid, map_eq_zero] at this

end SlopesIn

theorem slopesIn_bip : (A.bip B).SlopesIn a b ↔ A.SlopesIn a b ∧ B.SlopesIn a b := by
  simp only [slopesIn_iff_ae, slope_bip, ae_add_measure_iff]

theorem SlopesIn.bip (ha : A.SlopesIn a b) (hb : B.SlopesIn a b) :
    (A.bip B).SlopesIn a b :=
  slopesIn_bip.mpr ⟨ha, hb⟩

theorem BoundedSlopes.bip (ha : A.BoundedSlopes) (hb : B.BoundedSlopes) :
    (A.bip B).BoundedSlopes := by
  obtain ⟨a, b, ha⟩ := ha
  obtain ⟨c, d, hb⟩ := hb
  exact ((ha.widen (min_le_left ..) (le_max_left ..)).bip
    (hb.widen (min_le_right ..) (le_max_right ..))).boundedSlopes

end

variable [Compatible R]

theorem SlopesIn.tensor (ha : A.SlopesIn a b) (hb : B.SlopesIn c d) :
    (A.tensor B).SlopesIn (a + c) (b + d) := by
  rw [slopesIn_iff_ae, Compatible.convolution, Measure.conv]
  apply (ae_map_iff measurable_add.aemeasurable measurableSet_Icc).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (slopesIn_iff_ae.mp ha),
    Measure.quasiMeasurePreserving_snd.ae (slopesIn_iff_ae.mp hb)] with x hx hy
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem BoundedSlopes.tensor (ha : A.BoundedSlopes) (hb : B.BoundedSlopes) :
    (A.tensor B).BoundedSlopes := by
  obtain ⟨_, _, ha⟩ := ha
  obtain ⟨_, _, hb⟩ := hb
  exact (ha.tensor hb).boundedSlopes

end Bundle

instance (priority := 100) bsClosed [Compatible R] : BsClosed R where
  zero := (Bundle.Neutral.zero R).boundedSlopes
  unit := NeutralTensor.unit.boundedSlopes
  bip := Bundle.BoundedSlopes.bip
  tensor := Bundle.BoundedSlopes.tensor

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
