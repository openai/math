module

public import OAI.NumberTheory.Langlands.BlochKato.Inset.Crest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Horizontal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic

/-!
# Epi lower bound for inset lamps

Lower bound suffices since we want an upper bound on intersection
with the kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Inset

open Analysis.Langlands

open ArithmeticIntersections.Packet _root_.Filter
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {J : Type} {S : Space} (A : Slots G J S) (k : J) (Q : Pack)

open Topology

variable {A}

theorem image_badge_low {X Y E R : Cut S} (e : E ≤ Cut.unit)
    (d : Apart E R) (a : Apart E X)
    (I J : Ivl S) (b : J.lo ≤ R.image I.lo) (y : Y ≤ R.image X) :
    J.badge Y E ≤ R.image (I.badge X E) := by
  refine sup_le ((Cut.tensor_mono y le_rfl).trans ?_)
    (b.trans (Cut.image_mono_right le_sup_right))
  rw [Cut.image_tensor (Cut.bare_unit.of_le e) d a]
  exact Cut.image_mono (Cut.tensor_le_of_le_unit e R) le_sup_left


variable {P P' : Chart G J} (h : A.MDS)
include h

theorem reflect (d : P.wire ≠ Q.wire) {X Y : Cut S}
    (x : (A.obj P).Has X) (y : (A.obj P).Has Y)
    (le : X ⊗ᵤ Cut.axis Q.keys ≤ Y ⊗ᵤ Cut.axis Q.keys) : X ≤ Y := by
  suffices (X ⊔ Y) = Y from sup_eq_right.mp this
  have a := size_repeat h d (x.sup y)
  rw [Cut.sup_tensor_axis, sup_eq_right.mpr le, size_repeat h d y] at a
  have e := mul_left_cancel₀ Q.size_pos.ne' a
  exact (Ivl.eq_of_le_of_size_ge le_sup_right e.ge).symm

omit h
variable (m : A.Mobile) (g : A.Generated)
include g m

theorem image_triangle_low {R : Cut S} (e : A.Good P P' R)
    (d : P.wire ≠ Q.wire) (d' : P'.wire ≠ Q.wire) (r : Apart R Q.wire)
    (f : Age G) :
    triangle A P' Q f ≤ R.image (triangle A P Q f) := by
  have h := g.mds
  have y := e.horizontal.hom.rel.has_image (triangle A P Q f)
  have b := e.horizontal.hom.image_lo.ge
  apply reflect Q h d' (has_triangle P' Q h f) y
  rw [triangle_repeat h d']
  refine Cut.span_le fun n => ?_
  rw [← g.generate (Q := Q.chart) d' _ e.infinite]
  refine A.triOn_le_of _ _ ?_ (fun i hi s t test => ?_)
  · rw [← lo_repeat _ _ h]
    exact Cut.tensor_mono y.1 le_rfl
  rw [← tile_repeat h d']
  apply Cut.tensor_mono _ le_rfl
  have all : BddAbove (Set.range (fun n : ℕ => tri A P Q (f.trunc n).toProfile)) :=
    ⟨_, Set.forall_mem_range.mpr fun _ => (has_tri _ _ h _).2⟩
  apply le_trans _ (Cut.image_mono_right ((tile_le_tri Q P h i test).trans (Cut.le_span all n)))
  change A.OntoAt P P' R i at hi
  refine image_badge_low (unit_le ..) ?_ ?_ _ _ b (hi _).ge
  · exact ((apart_singleton.mpr r).of_support
      (Local.singleton _) (supports_unit Q m _)).symm
  · refine m.apart_slot ?_ _
    have x := apart_singleton.mpr (Chart.apart_left.mpr (apart_wire_wire.mpr d))
    exact (x.of_support (Local.singleton _) (supports_unit Q m _)).symm

end Inset
end OAI.NumberTheory.Langlands.BlochKato
