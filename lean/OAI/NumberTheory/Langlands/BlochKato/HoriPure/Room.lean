module

public import OAI.NumberTheory.Langlands.PostBox
public import OAI.NumberTheory.Langlands.BlochKato.HoriPure.Passive
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotPack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Room for horizontal purity

Two square evaluation posts side by side (`P` and `Q`), with a common
horizontal chart and two different vertical unit charts. The boxes at `P`
and `Q` are equal as intervals to the horizontal chart's box.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.HoriPure

open Section Square ArithmeticIntersections.Packet

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G] {S : Space}
  {α : Type*} [MulAction Sym α] {x : α}

/-! Auxiliary post constructor. -/

def post (i : Bool) (H p : Chart G ι) (d : Apart H p) : Post G ι where
  get j := if i == j then H else p
  ne := by
    cases i
    · exact Chart.apart_iff.mp d
    · exact (Chart.apart_iff.mp d).symm

theorem apart_post (i) {H p : Chart G ι} (h : Apart x H) (v : Apart x p) (d) :
    Apart x (post i H p d) :=
  (h.prod v).imp fun g e => by
    have eh : g • H = H := congrArg Prod.fst e
    have ev : g • p = p := congrArg Prod.snd e
    refine Post.ext (funext fun j => ?_)
    rw [Post.get_smul, post]
    dsimp
    split <;> assumption

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

structure UnitChart (A : Slots G ι S) (q : Chart G ι) : Prop where
  obj : A.obj q = Ivl.unit
  width : q.width = 1

variable {A : Slots G ι S}

theorem UnitChart.has {q} (hq : UnitChart A q) (h : A.Seams) (X) :
    Ivl.unit.Has (A.slot q X) := by
  rw [← hq.obj]
  exact h.mds.has_slot ..

theorem fresh_unit (h : A.Seams) (hx : Supported x) :
    ∃ q, UnitChart A q ∧ Apart q x := by
  obtain ⟨⟨tag,c⟩, rfl, d⟩ := hx.fresh (.inl 0)
  let p : Pack := ⟨0,c⟩
  refine ⟨p.chart, ⟨?_, ?_⟩, Chart.apart_left.mpr d.symm⟩
  · have k : p.keys = {0} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr p.zero_mem_keys)
        (by rw [p.card_keys, Finset.card_singleton]; exact le_rfl)).symm
    rw [h.mds.obj_chart, k, Cut.axis_singleton_zero]
  · rw [Chart.width_chart]
    exact Nat.cast_one

/-- Pair of unit vertical packets together with one horizontal packet. -/
structure Room (A : Slots G ι S) (i : Bool) (q : Chart G ι) where
  H : Chart G ι
  p : Chart G ι
  hp : Apart H p
  hq : Apart H q
  pq : Apart p q
  up : UnitChart A p
  uq : UnitChart A q
  seams : A.Seams

namespace Room

variable {i : Bool} {q : Chart G ι} (r : Room A i q)

def P : Post G ι := post i r.H r.p r.hp
def Q : Post G ι := post i r.H q r.hq

theorem apart (hh : Apart x r.H) (p : Apart x r.p) :
    Apart x r.P := apart_post i hh p _

theorem p_q : Apart r.P q := (r.apart r.hq.symm r.pq.symm).symm

@[simp] theorem P_h : r.P.get i = r.H := by simp [P, post]
@[simp] theorem Q_h : r.Q.get i = r.H := by simp [Q, post]
@[simp] theorem P_v : r.P.get (!i) = r.p := by cases i <;> rfl
@[simp] theorem Q_v : r.Q.get (!i) = q := by cases i <;> rfl

theorem apart_H (dx : Apart r.P x) : Apart r.H x :=
  r.P_h ▸ (dx.symm.getP i).symm

theorem apart_p (dx : Apart r.P x) : Apart r.p x :=
  r.P_v ▸ (dx.symm.getP (!i)).symm

theorem apart_Q (dx : Apart r.P x) (dq : Apart q x) : Apart r.Q x :=
  (apart_post i (r.apart_H dx).symm dq.symm r.hq).symm

abbrev I : Ivl S := A.obj r.H

theorem box : r.P.box A = r.I := by
  rw [r.P.box_eq A i, P_h, P_v, r.up.obj, Ivl.tensor_unit]

theorem box_Q : r.Q.box A = r.I := by
  rw [r.Q.box_eq A i, Q_h, Q_v, r.uq.obj, Ivl.tensor_unit]

theorem width : r.P.w = wp i r.H.width 1 := by
  apply width_ext i <;> simp [Post.w, r.up.width]

theorem width_Q : r.Q.w = wp i r.H.width 1 := by
  apply width_ext i <;> simp [Post.w, r.uq.width]

theorem slot_h (X) : r.P.slot A i X = A.slot r.H X := by
  rw [Post.slot, Post.cyl, P_h, P_v, r.up.obj]
  exact Ivl.cyl_unit (r.seams.mds.has_slot ..)

theorem slot_h_Q (X) : r.Q.slot A i X = A.slot r.H X := by
  rw [Post.slot, Post.cyl, Q_h, Q_v, r.uq.obj]
  exact Ivl.cyl_unit (r.seams.mds.has_slot ..)

theorem slot_v (X) : r.P.slot A (!i) X = amp r.I (A.slot r.p X) := by
  rw [Post.slot, Post.cyl, Bool.not_not, P_h, P_v, r.up.obj]
  rfl

theorem slot_v_Q (X) : r.Q.slot A (!i) X = amp r.I (A.slot q X) := by
  rw [Post.slot, Post.cyl, Bool.not_not, Q_h, Q_v, r.uq.obj]
  rfl

theorem passive_p (X) : Passive r.I (A.slot r.p X) :=
  ⟨r.up.has r.seams X,
    r.seams.mobile.apart_slot (r.seams.mobile.apart_obj r.hp.symm).symm X⟩

theorem passive_q (X) : Passive r.I (A.slot q X) :=
  ⟨r.uq.has r.seams X,
    r.seams.mobile.apart_slot (r.seams.mobile.apart_obj r.hq.symm).symm X⟩

theorem fresh [Nonempty ι] (i) (a) (h : A.Seams) (hq : UnitChart A q) (hx : Supported x) :
    ∃ r : Room A i q, r.H.width = a ∧ Apart r.P x := by
  obtain ⟨p, up, dp⟩ := fresh_unit h (q.supported.prod hx)
  obtain ⟨T, hw⟩ := Chart.exists_width G ι a
  obtain ⟨g, d⟩ := T.supported.relocate
    (p.supported.prod (q.supported.prod hx))
  let s : Room A i q :=
    ⟨g • T, p, d.fst, d.snd.fst, dp.fst, up, hq, h⟩
  exact ⟨s, hw, (s.apart d.snd.snd.symm dp.snd.symm).symm⟩

end Room

end OAI.NumberTheory.Langlands.BlochKato.HoriPure
