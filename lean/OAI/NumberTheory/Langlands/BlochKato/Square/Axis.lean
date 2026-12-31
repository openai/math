module

public import OAI.NumberTheory.Langlands.BlochKato.Square.ArrowBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheory
import OAI.NumberTheory.Langlands.BlochKato.Square.Slice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replicate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh

/-!
# Unary divisor constraints on a pair
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

open scoped Pointwise

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {S : Space}
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {A : Slots G ι S}

namespace Post

variable (P : Post G ι) (i : Bool)

/-- A unary constraint on one axis. -/
def axis (d : A.Divisor) : Cut S :=
  P.cyl A i (d (P.get i))

theorem has_axis (d : A.Divisor) : (P.box A).Has (P.axis i d) :=
  P.has_cyl A (d.has _)

theorem axis_mono : Monotone (P.axis (A := A) i) :=
  fun _ _ h => P.cyl_mono A i (h.2 _)

theorem axis_full {d : A.Divisor} (hw : P.w i ≤ d.deg) :
    P.axis i d = (P.box A).hi := by
  rw [axis,d.full hw,cyl_hi]

theorem smul_axis (h : A.Seams) (g : Sym) (d : A.Divisor) :
    g • P.axis i d = (g • P).axis i d := by
  unfold axis cyl
  rw [← Ivl.rect_hi_right,Cut.smul_rect,← Ivl.smul_hi,Ivl.rect_hi_right,
    h.mobile.smul_obj,h.mobile.smul_obj,d.smul]
  rfl

theorem supports_axis (h : A.Seams) (d : A.Divisor) :
    Supports P.wires (P.axis i d) := by
  intro g hg
  rw [P.smul_axis i h,P.supports g hg]

theorem axis_zero [A.DivisorAlgebra] :
    P.axis (A := A) i 0 = (P.box A).lo := by
  rw [axis,Slots.Divisor.zero_apply,cyl_lo]

theorem axis_slot [A.DivisorAlgebra] (X) :
    P.axis i (A.slotDivisor X) = P.slot A i X := by
  rw [axis,A.slotDivisor_apply]; rfl

theorem apart_axis_value (h : A.Seams) (d : A.Divisor) :
    Apart (A.obj (P.get (!i))) (d (P.get i)) :=
  d.apart (h.mobile.apart_obj (Chart.apart_iff.mpr (P.wire_ne i))).symm

theorem axis_sup [A.DivisorLaws] (h : A.Scene) (d e : A.Divisor) :
    P.axis i (d ⊔ e) = P.axis i d ⊔ P.axis i e := by
  unfold axis cyl
  rw [d.sup_apply e h]
  exact Ivl.cyl_sup _ (A.bare_obj _) (P.apart_axis_value i h.toSeams _)
    (P.apart_axis_value i h.toSeams _)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
private theorem apart_spigot : Apart ({(P.get (!i)).wire} : Set Wire) (P.get i) :=
  Chart.apart_right.mpr ((apart_singleton.mpr (apart_wire_wire.mpr (P.wire_ne i))).symm)

variable [T2Space G] [Infinite ι]

private theorem port (h : A.Seams) :
    Port (A.obj (P.get i)) (A.obj (P.get (!i))) {(P.get (!i)).wire} where
  bare := A.bare_obj _
  local_s := Local.singleton _
  supports := h.mobile.supports_obj _
  cover := ⟨_,h.freeCover _⟩
  apart := (h.mobile.apart_obj (P.apart_spigot i)).symm

end Post

variable [T2Space G] [Infinite ι] [A.DivisorLaws]
variable {P Q : Post G ι} {a : Cut S}

theorem Arrow.axis (h : A.Scene) (ha : Arrow A P Q a) (i) (d : A.Divisor) :
    a.image (P.axis i d) ≤ Q.axis i d := by
  have p := P.port i h.toSeams
  have q := Q.port i h.toSeams
  have r := ha.hom
  rw [P.box_eq A i,Q.box_eq A i] at r
  apply (p.slice_iff (d.has _) (d.apart (P.apart_spigot i)).symm q
    (d.has _) (d.apart (Q.apart_spigot i)).symm r).mpr
  intro u hu su v hv sv
  apply d.natural h
  refine ⟨(p.enter_hom hu su).seq (r.seq (q.leave_hom hv sv)),fun X => ?_⟩
  exact (p.slice_iff (h.mds.has_slot ..) (h.mobile.apart_slot (P.apart_spigot i) X).symm q
    (h.mds.has_slot ..) (h.mobile.apart_slot (Q.apart_spigot i) X).symm r).mp
    (ha.slot i X) u hu su v hv sv

theorem Twin.axis_eq (h : A.Scene) (ha : Twin A P Q a) (i) (d : A.Divisor) :
    a.image (P.axis i d) = Q.axis i d :=
  le_antisymm (ha.toArrow.axis h i d)
    (((ha.rev_arrow.hom.image_le_iff (Q.has_axis i d) (P.has_axis i d)).mp
      (ha.rev_arrow.axis h i d)))

end OAI.NumberTheory.Langlands.BlochKato.Square
