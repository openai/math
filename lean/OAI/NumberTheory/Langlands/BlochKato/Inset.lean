module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitPlate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.AxisCopyRank
public import OAI.NumberTheory.Langlands.PostBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Horizontal compression

Keep just one copy at a horizontal parent packet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Inset

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} {S : Space} (A : Slots G ι S)
  (P : Chart G ι) (Q : Pack)

def unit (X : MP G ι) : Cut S :=
  Cut.place (.single 0) (A.core Q X)

def tile (j : ι) (s t : Strip G) : Cut S :=
  (A.obj P).badge (A.slot P (.single j s.profile)) (unit A Q (.single j t.profile))

abbrev Idx (ι : Type) (f : Profile G) :=
  (↥(Set.univ : Set ι)) × {p : Strip G × Strip G // Test f p.1 p.2}

def tri (f : Profile G) : Cut S :=
  (A.obj P).lo ⊔ Cut.span (fun w : Idx ι f => tile A P Q w.1 w.2.val.1 w.2.val.2)

def triangle (f : Age G) : Cut S :=
  Cut.span (fun n : ℕ => tri A P Q (f.trunc n).toProfile)

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem unit_le (X) : unit A Q X ≤ Cut.unit := Cut.place_le_place.mpr le_top

theorem pack_direct {P Q : Pack} (d : P.wire ≠ Q.wire) : DirectKeys P.keys Q.keys := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨a',b'⟩ ⟨ha',hb'⟩ (e : a + b = a' + b')
  obtain ⟨i,_,rfl⟩ := P.mem_keys.mp ha
  obtain ⟨i',_,rfl⟩ := P.mem_keys.mp ha'
  obtain ⟨_,_,rfl⟩ := Q.mem_keys.mp hb
  obtain ⟨_,_,rfl⟩ := Q.mem_keys.mp hb'
  have : i = i' := by
    simpa [d,d.symm] using congrArg (fun x => x.1 P.wire) e
  subst i'
  exact Prod.ext rfl (add_left_cancel e)

variable {A}
variable (h : A.MDS)
include h

theorem has_tile (j s t) : (A.obj P).Has (tile A P Q j s t) :=
  Ivl.badge_has (h.has_slot ..) (unit_le ..)

theorem has_tri (f) : (A.obj P).Has (tri A P Q f) :=
  ⟨le_sup_left, sup_le (A.obj P).le (Cut.span_le fun _ => (has_tile P Q h ..).2)⟩

theorem lo_repeat :
    (A.obj P).lo ⊗ᵤ Cut.axis Q.keys = (A.box P Q.chart).lo := by
  simp [Slots.box, h.obj_chart, Ivl.tensor_lo]

theorem has_triangle (f) : (A.obj P).Has (triangle A P Q f) := by
  let g := fun n : ℕ => tri A P Q (f.trunc n).toProfile
  have b : BddAbove (Set.range g) :=
    ⟨(A.obj P).hi, by rintro _ ⟨_,rfl⟩; exact (has_tri P Q h _).2⟩
  exact ⟨(has_tri P Q h _).1.trans (Cut.le_span b 0),
    Cut.span_le fun _ => (has_tri P Q h _).2⟩

variable {P Q} (d : P.wire ≠ Q.wire)
include d

theorem tile_repeat (j s t) :
    tile A P Q j s t ⊗ᵤ Cut.axis Q.keys = A.tile P Q.chart j s t := by
  have dk : DirectKeys P.pack.keys Q.keys := pack_direct d
  unfold tile unit Slots.tile Slots.rect
  rw [Ivl.badge_axis_copies (Cut.le_axis.mp (A.slot_le ..)) dk, h.obj_chart, A.slot_chart]
  rfl

theorem tri_repeat (f) :
    tri A P Q f ⊗ᵤ Cut.axis Q.keys = A.tri P Q.chart f := by
  rw [tri, Cut.sup_tensor_axis, Cut.span_tensor_axis, lo_repeat P Q h]
  · simp only [tile_repeat h d]
    rfl
  · exact ⟨(A.obj P).hi, by rintro _ ⟨_,rfl⟩; exact (has_tile P Q h ..).2⟩

theorem triangle_repeat (f) :
    triangle A P Q f ⊗ᵤ Cut.axis Q.keys =
      Cut.span (fun n : ℕ => A.tri P Q.chart (f.trunc n).toProfile) := by
  rw [triangle, Cut.span_tensor_axis]
  · simp only [tri_repeat h d]
  · exact ⟨(A.obj P).hi, by rintro _ ⟨_,rfl⟩; exact (has_tri P Q h _).2⟩

theorem size_repeat {X} (x : (A.obj P).Has X) :
    (A.box P Q.chart).size (X ⊗ᵤ Cut.axis Q.keys) = Q.size * (A.obj P).size X := by
  have dk : DirectKeys P.pack.keys Q.keys := pack_direct d
  rw [Ivl.size, Ivl.size, ← lo_repeat P Q h,
      Cut.rk_tensor_axis (Cut.le_axis.mp x.2) dk,
      Cut.rk_tensor_axis (Cut.le_axis.mp (A.obj P).le) dk,
      Q.card_keys, ← mul_sub]
  rfl

end Inset
end OAI.NumberTheory.Langlands.BlochKato
