module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Session.Fellow

/-!
# Transfer of compatibility

Given two sessions for testing comparison compatibility, recover
via the first to get compatibility in the second. This needs
wires arranged so the first twin can serve as a passenger in the
second test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology
open scoped Pointwise

variable {S : Space}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {A : Slots G ι S}
variable {h : A.Seams} {p : Leaf A} {g : Sym} {l : Filter α} {b : α → Strip G}

namespace Session

/-- Right gauge slot description of a lifted predicate. -/
theorem lift (s : Session h p g l b) (i) {x} (hx : (A.obj p.P).Has x) :
    (s.mirror i).lift .one x =
      (A.obj p.P).corect (A.obj (g • p.P)) x (A.slot (g • p.P) (s.W i)) := by
  rw [(s.mirror i).lift_one hx]
  change (A.obj p.P).corect _ x (g • A.slot p.P (s.W i)) = _
  rw [h.mobile.smul_slot,← h.mobile.smul_obj]
  rfl

variable {β : Type} {e : Sym} {u : Filter β} {c : β → Strip G}
variable (s : Session h p g l b) (r : Session h p e u c)
variable (k : Passenger g {p.P.wire} {(e • p.P).wire} (A.obj (e • p.P)))

include k

/-- Using r to try to recover gives a fair predicate by s. -/
theorem fair_recover (j) {x} (hx : (A.obj p.P).Has x) (sx : Supports {p.P.wire} x) :
    s.Fair (e • p.P) ((r.mirror j).recover x) := by
  unfold Mirror.recover
  apply s.sup k
  · apply s.inf k (s.fair_tri k _)
    rw [(r.mirror j).twin_lift hx]

    change s.Fair _ ((A.obj p.P).corect (e • A.obj p.P) (A.slot p.P _) _)
    rw [h.mobile.smul_obj]
    apply s.fair_corect k
    · rw [← h.mobile.smul_obj]
      exact hx.smul e
    · simpa using sx.smul e
  · rw [r.left,Slots.box,Ivl.tensor_lo]
    change s.Fair _ ((A.obj p.P).corect (A.obj (e • p.P))
      (A.obj p.P).lo (A.slot (e • p.P) _))
    rw [← A.slot_zero p.P]
    exact s.fair_corect k 0 (h.mds.has_slot ..) (h.mobile.supports_slot _ _)

variable {x : Cut S} (hx : (A.obj p.P).Has x) (sx : Supports {p.P.wire} x)
include hx sx

theorem toll_transfer (i j) :
    (s.mirror i).toll .one x * (r.mirror j).mass ≤
      (s.mirror i).bill (A.obj (e • p.P)) ((r.mirror j).recover x) +
      dist ((r.mirror j).lift .one x) ((r.mirror j).recover x) * (s.mirror i).mass := by
  have f := s.fair_recover r k j hx sx
  have hy := h.mds.has_slot (e • p.P) (r.W j)
  have sy := h.mobile.supports_slot (e • p.P) (r.W j)
  have gap : (A.obj (e • p.P)).hi.gap (A.slot (e • p.P) (r.W j)) = (r.mirror j).mass := by
    rw [← h.mobile.smul_slot,← h.mobile.smul_obj,Ivl.smul_hi,gap_smul,
      Mirror.mass,Ivl.rk_eq_gap]
    rfl
  rw [← gap,r.lift _ hx,← (s.mirror i).bill_corect k hx hy sx sy]
  exact (s.mirror i).bill_lip k
    ⟨hx.corect hy, ((h.mobile.supports_obj p.P).mono Set.subset_union_left).corectK
      (k.supp.mono Set.subset_union_right)
      (sx.mono Set.subset_union_left) (sy.mono Set.subset_union_right)⟩ f.toLoad

theorem transfer [NeBot u] (easy : r.Reads x) : s.Reads x := by
  intro ε he
  obtain ⟨j,d,pos⟩ := ((r.recovery hx easy _ (half_pos he)).and r.mass_pos).exists
  filter_upwards [(s.fair_recover r k j hx sx).cheap _
    (mul_pos (half_pos he) pos)] with i a
  apply le_of_mul_le_mul_right _ pos
  refine (s.toll_transfer r k hx sx i j).trans ?_
  refine (add_le_add a (mul_le_mul_of_nonneg_right d (s.mirror i).mass_nonneg)).trans ?_
  exact le_of_eq (by ring)

end Session
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
