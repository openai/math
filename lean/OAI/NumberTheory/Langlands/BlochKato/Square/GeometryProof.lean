module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.Square.RelativeExists
public import OAI.NumberTheory.Langlands.BlochKato.Square.Ramp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps

/-!
# Relative cutter theory via playback, forks and single-axis projections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Analysis.Langlands

open Section ArithmeticIntersections.Packet

section

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {A : Slots G ι S} {P Q R : Post G ι} {a b : Cut S}
variable {M : Age.Score G} {f : Age G}

open _root_.Filter

theorem Post.smul_triAge (P : Post G ι) (h : A.Seams) (g : Sym) (f) :
    g • P.triAge A f = (g • P).triAge A f := by
  refine tendsto_nhds_unique ?_ ((g • P).tendsto_trunc A f)
  exact ((P.tendsto_trunc A f).const_smul g).congr (fun _ => h.mobile.smul_tri ..)

variable [T2Space G] [SecondCountableTopology G]
variable [Uncountable ι] [DivisorTheory] (h : Payload A M)
include h

theorem Cutter.axis_eq (hf : 0 ≤ f) (hn : M.Null f)
    (ha : Cutter A f P Q a) (i) (D : A.Divisor) :
    a.image (P.axis i D) = Q.axis i D := by
  by_cases hw : P.w i ≤ D.deg
  · apply le_antisymm (ha.toEpic.toArrow.axis h.toScene i D)
    rw [P.axis_full _ hw,ha.toEpic.epic.image_hi]
    exact (Q.has_axis i D).2
  obtain ⟨R,b,r⟩ := exists_ramp h.toScene (lt_of_not_ge hw)
  have e : (Q.box A).hi.gap (a.image (P.axis i D)) =
      (Q.box A).hi.gap (Q.axis i D) := by
    rw [← residual ha.toEpic.epic (P.has_axis i D),ha.ker,sup_comm,
      ← r.ker,residual r.toEpic.epic (P.has_triAge ..),r.tri,
      Ivl.gap_hi_eq (R.has_triAge ..),h.triAge_size_null R hf hn,
      R.rk_box h.toSeams,sub_sub_cancel,axis_residual h.toScene,r.width,ha.width]
    congr 1
    abel
  rw [Ivl.gap_hi_eq (ha.hom.rel.has_image _),Ivl.gap_hi_eq (Q.has_axis ..)] at e
  exact Ivl.eq_of_le_of_size_ge (ha.toArrow.axis h.toScene i D) (sub_right_inj.mp e).ge


theorem Payload.hasTwins : HasTwins A := fun _ _ => twin_exists h.toScene

variable [SectionTheory]
theorem geometryProof : Geometry A M where
  triAge_has _ _ := Post.has_triAge ..
  triAge_smul g P := P.smul_triAge h.toSeams g
  triAge_compact P := P.triAge_compact A
  tri_le_triAge P _ _ hr := P.tri_le_triAge A (fun z => (hr z).trans (le_max_left ..))
  triAge_swap _ _ := Post.swap_triAge ..
  triAge_zero _ := Post.triAge_zero ..
  triAge_sup := Post.triAge_sup h h.hasTwins
  triAge_cut P := P.triAge_cut h.toSeams
  triAge_lower := h.triAge_lower
  triAge_upper := h.triAge_upper
  arrow_triAge ha := ha.triAge h.toSeams
  exists_twin e := h.hasTwins e
  exists_cutter hf hn _ _ hw := h.hasCutters h.hasTwins hf hn hw
  cutter_add hf hn _ _ _ ha _ hg := ha.add h hf (h.hasCutters h.hasTwins hf hn) h.hasTwins hg
  cutter_restrict hf _ _ _ _ ha _ := ha.cut h hf
  cutter_slot hf _ _ _ _ ha := ha.slot_eq h hf
  cutter_divisor hf hn _ _ _ ha := ha.axis_eq h hf hn

end

theorem geometryTheory [DivisorTheory] [SectionTheory] : GeometryTheory where
  geometry h := geometryProof h

end OAI.NumberTheory.Langlands.BlochKato.Square
