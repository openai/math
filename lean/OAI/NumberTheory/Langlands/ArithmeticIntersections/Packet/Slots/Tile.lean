module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GainResults
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Readout

/-!
# Corner rank on literal rectangles; comparing nearby probes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

namespace Slots

variable {ι : Type} {S : Space} {A : Slots G ι S}
  {P Q R : Chart G ι} {F : MP G ι}

variable {f : Profile G}

/-- Compare two probes based at the same packet. -/
theorem Sample.compare {U U' Y : Cut S} {g g' : Chart G ι → Cut S → ℝ}
    (h : A.Sample f P U g) (h' : A.Sample f P U' g')
    (m : A.Mobile) (hy : (A.obj Q).Has Y) :
    g Q Y - g' Q Y ≤ U.gap U' * (A.obj Q).size Y := by
  obtain ⟨s, d⟩ := P.supported.relocate (Q.supported.prod Y.supported)
  have e := Chart.apart_iff.mp d.fst
  have a := (m.apart_obj d.fst).prod d.snd
  have b := (h.sep m a).symm
  rw [h.read s hy e d.snd, h'.read s hy e d.snd, ← Cut.gap_smul s]
  exact Ivl.patch_lip (h.has_smul m _) (h'.has_smul m _) hy
    (A.bare_obj _) b.fst b.snd (h'.sep m a).symm.snd _

abbrev tileGain (A : Slots G ι S) (f : Profile G) (d : ℝ) (i : ι) (X : Profile G) :=
  A.gain f d (.single i X)

variable [T2Space G] [SecondCountableTopology G]
  [Zoom] [ZoomGeometry] [A.DivisorAlgebra]

variable {d : ℝ} {X : Profile G}


/-- Single-epoch slot as divisor. -/
abbrev patchD (A : Slots G ι S) [A.DivisorAlgebra] (i : ι) (X : Profile G) :=
  A.slotDivisor (.single i X)

omit [T2Space G] [SecondCountableTopology G] [Zoom] [ZoomGeometry] in
@[simp] lemma deg_patchD (A : Slots G ι S) [A.DivisorAlgebra] (i : ι) (X : Profile G) :
    (A.patchD i X).deg = X.mass :=
  (A.deg_slotDivisor _).trans (MP.mass_single ..)

abbrev readCell (A : Slots G ι S) (f : Profile G) (i : ι)
    (d e : ℝ) (X : Profile G) (J : A.Divisor) :=
  A.corner f d e (A.cell (.single i X)) J

namespace GainReady

variable (h : A.GainReady)

include h

lemma var_cell (f : Profile G) (i : ι) (hd : X.mass ≤ d) :
    A.Variation X.mass (A.tileGain f d i X) := by
  obtain ⟨P, hp⟩ := h.chart d
  have v := h.variation (h.sample_trace (h.inv_cell d (.single i X)) f hp)
  unfold cell at v
  rw [h.mds.size_slot, MP.mass_single, hp, min_eq_right (le_max_of_le_left hd)] at v
  exact v

lemma gain_row (f : Profile G) (i : ι) (hd : X.mass < d) (Q : Chart G ι) :
    A.tileGain f d i X Q (A.obj Q).hi =
      A.number f d Q.width - A.number f (d - X.mass) Q.width := by
  rw [← h.edge_cell f _ _ i _ hd]
  exact (h.corner_trace (h.inv_cell ..) (h.inv_whole _) f (Q := Q) rfl).symm

lemma gain_test [Nonempty ι] {s t : Strip G} (i : ι)
    (hd : X.mass ≤ d) (test : Test f s t) (hx : X ≤ s.profile)
    (ht : t.mass ≤ Q.width) :
    A.tileGain f d i X Q (A.slot Q (.single i t.profile)) = X.mass * t.mass := by
  obtain ⟨P, hp, n⟩ := (Local.singleton Q.wire).exists_width G ι d
  have ne : P.wire ≠ Q.wire := n
  have ik := h.inv_cell Q.width (.single i t.profile)
  have iw := h.inv_cell d (.single i X)
  refine (h.corner_trace iw ik f (Q := Q) rfl).symm.trans ?_
  rw [h.toCorners.readout iw ik f ne hp rfl]
  have pair := h.toGenerated.pair ne
  have incl : A.rect P Q (.single i X) (.single i t.profile) ≤ A.tri P Q f :=
    (pair.rect_mono (Finsupp.single_le_single.mpr hx) le_rfl).trans (A.tile_le_tri P Q i test)
  change (A.box P Q).size (A.tri P Q f ⊓ A.rect P Q _ _) = _
  rw [inf_eq_right.mpr incl, pair.size_rect, hp, MP.mass_single, MP.mass_single,
    min_eq_right (le_max_of_le_left hd)]
  change X.mass * min _ t.mass = _
  rw [min_eq_right (le_max_of_le_left ht)]

lemma readCell_eq (f : Profile G) (i : ι) (d : ℝ) (X : Profile G)
    (Q : Chart G ι) (J : A.Divisor) :
    A.readCell f i d Q.width X J = A.tileGain f d i X Q (J Q) :=
  h.corner_trace (h.inv_cell ..) (J.invariant _) f rfl

lemma test_upper [Nonempty ι] [A.DivisorLaws] (i : ι)
    {s t : Strip G} {Z : Profile G} {e : ℝ} {J : A.Divisor}
    (hd : X.mass < d) (he : J.deg + Z.mass ≤ e)
    (test : Test f s t) (hx : X ≤ s.profile) (ht : t.profile ≤ Z) :
    A.readCell f i d e X J ≤
      X.mass * ((J ⊓ A.patchD i Z).deg - t.mass)
        + (A.number f d e - A.number f (d-X.mass) e) := by
  obtain ⟨Q, rfl⟩ := h.chart e
  let D := A.patchD i Z
  have dz : D.deg = Z.mass := deg_patchD ..
  have hj : J.deg ≤ Q.width := by linarith [D.nonneg]
  have hz : Z.mass ≤ Q.width := by linarith [J.nonneg]
  have mt : t.mass ≤ Q.width := (Profile.mass_le_mass ht).trans hz
  have dj := (J.invariant _).has (P := Q) rfl
  have dd := (D.invariant _).has (P := Q) rfl
  have v := h.var_cell f i hd.le
  have lower : X.mass * t.mass ≤ A.tileGain f d i X Q (D Q) := by
    rw [← h.gain_test i hd.le test hx mt]
    refine v.mono (h.mds.has_slot ..) dd ?_
    rw [show D Q = _ from A.slotDivisor_apply _ Q]
    exact h.mds.slot_mono Q (Finsupp.single_le_single.mpr ht)
  have lp : A.tileGain f d i X Q (J Q ⊓ D Q) ≤ X.mass * (J ⊓ D).deg := by
    have l := v.lip (dj.inf dd) (A.obj Q).has_lo
    rw [v.lo, sub_zero, Cut.gap_of_ge (dj.inf dd).1] at l
    have E := Divisor.size_inf h.toScene hj (dz.trans_le hz)
    rw [max_eq_left ((sub_nonpos.mpr (dz.symm ▸ he)).trans (J ⊓ D).nonneg)] at E
    rw [← E]
    exact l
  rw [h.readCell_eq, ← h.gain_row f i hd Q]
  linarith only [lower, lp, v.supermod dj dd,
    v.mono (dj.sup dd) (A.obj Q).has_hi (dj.sup dd).2]

end GainReady
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
