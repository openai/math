module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn
import OAI.NumberTheory.Langlands.CutMetric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.PassiveShuffle
public import OAI.NumberTheory.Langlands.CutCylinderMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall

/-!
# Packets with a passive passenger
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable {P Q R T : Chart G ι} {a b : Cut S}

/-- A packet with a passive passenger. -/
structure Deck (A : Slots G ι S) where
  gen : A.Generated
  P : Chart G ι
  I : Ivl S
  bare : I.Bare
  apart : Apart I P

namespace MDS

variable (h : A.MDS) (P)
include h

lemma gap_slot (X Y) : (A.slot P X).gap (A.slot P Y) ≤ (X - Y).mass := by
  rw [Ivl.gap_eq_size_sup_sub (I := A.obj P),← h.slot_sup,h.size_slot,h.size_slot]
  have e : (X ⊔ Y).mass = (X - Y).mass + Y.mass := by
    rw [← MP.mass_add,MP.sub_add_eq_sup]
  have := (X-Y).mass_nonneg
  rw [e]
  exact sub_le_iff_le_add.mpr (by rw [add_min]; apply min_le_min <;> linarith)

lemma lipschitz_slot : LipschitzWith 1 (A.slot P) :=
  lipschitzWith_iff_dist_le_mul.mpr fun X Y => by
    rw [Cut.dist_eq_gap,MP.dist_eq_mass_sub_add,NNReal.coe_one,one_mul]
    exact add_le_add (h.gap_slot ..) (h.gap_slot ..)

end MDS

namespace Deck

variable (D : A.Deck)

abbrev obj := A.obj D.P ⊗ᵥ D.I
abbrev flag (X) := A.slotIn D.P D.I X

lemma has (X) : D.obj.Has (D.flag X) := (D.gen.mds.has_slot ..).cyl _
lemma d : Apart D.I (A.obj D.P) := D.gen.mobile.apart_obj D.apart
lemma dslot (X) : Apart D.I (A.slot D.P X) := D.gen.mobile.apart_slot D.apart X

lemma flag_sup (X Y) : D.flag (X ⊔ Y) = D.flag X ⊔ D.flag Y := by
  unfold flag slotIn
  rw [D.gen.mds.slot_sup,Ivl.cyl_sup _ D.bare (D.dslot X) (D.dslot Y)]

lemma flag_zero : D.flag 0 = D.obj.lo := by
  unfold flag slotIn
  rw [A.slot_zero,Ivl.cyl_lo]

lemma flag_full {X : MP G ι} (hx : D.P.width ≤ X.mass) : D.flag X = D.obj.hi := by
  unfold flag slotIn
  rw [(D.gen.mds.slot_full ..).mpr hx,Ivl.cyl_hi]

lemma continuous_flag : Continuous D.flag :=
  continuous_iff_continuousAt.mpr fun _ => Ivl.tendsto_cyl (D.gen.mds.has_slot ..)
    D.bare D.d (D.dslot _) ((D.gen.mds.lipschitz_slot D.P).continuous.tendsto _)
    (.of_forall fun _ => ⟨D.gen.mds.has_slot ..,D.dslot _⟩)

/-- Pass is the condition on a map of carrying one flag into the other. -/
def Pass (D L : A.Deck) (a : Cut S) (X : MP G ι) : Prop :=
  a.image (D.flag X) ≤ L.flag X

variable {D L : A.Deck} (ha : a.Hom D.obj L.obj)
include ha

lemma pass_sup {X Y} (hx : D.Pass L a X) (hy : D.Pass L a Y) : D.Pass L a (X ⊔ Y) := by
  rw [Pass,flag_sup,flag_sup,ha.image_sup (D.has _)]
  exact sup_le_sup hx hy

lemma pass_all [Nonempty ι]
    (h : 0 < D.P.width → 0 < L.P.width →
      ∀ X : MP G ι, X.mass < min D.P.width L.P.width / 3 → D.Pass L a X) :
    ∀ X, D.Pass L a X := by
  rcases le_or_gt D.P.width 0 with d|d
  · have e : D.obj.lo = D.obj.hi :=
      D.flag_zero.symm.trans (D.flag_full (d.trans (MP.mass_nonneg 0)))
    intro X
    rw [Pass,D.flag_full (d.trans X.mass_nonneg),← e,ha.image_lo]
    exact (L.has _).1
  rcases le_or_gt L.P.width 0 with l|l
  · intro X
    rw [Pass,L.flag_full (l.trans X.mass_nonneg)]
    exact (ha.rel.has_image _).2
  refine MP.single_induction (div_pos (lt_min d l) (by norm_num : (0:ℝ)<3))
    (fun {_ _} => pass_sup ha) ?_
  intro i f hf
  exact h d l _ (by simpa using hf)

omit ha in
lemma closed_pass (D L : A.Deck) (a : Cut S) : IsClosed {X | D.Pass L a X} :=
  isClosed_le ((Cut.continuous_image).comp (continuous_const.prodMk D.continuous_flag)) L.continuous_flag

structure Flank (D : A.Deck) (Q : Chart G ι) : Prop where
  dp : Apart Q D.P
  di : Apart Q D.I

omit ha

namespace Flank

variable (d : D.Flank Q)
include d

lemma dp' : Apart (A.obj Q) (A.obj D.P) :=
  D.gen.mobile.apart_obj (D.gen.mobile.apart_obj d.dp.symm).symm

lemma di' : Apart (A.obj Q) D.I := (D.gen.mobile.apart_obj d.di.symm).symm

lemma apart : Apart Q D.obj := (D.gen.mobile.apart_obj d.dp).tensorI d.di

lemma apart_flag (X) : Apart Q (D.flag X) :=
  (D.gen.mobile.apart_obj d.dp).cylK d.di (D.gen.mobile.apart_slot d.dp X)

lemma apart_box : Apart D.I (A.box D.P Q) := D.d.tensorI d.di'.symm

lemma shuffle : A.box D.P Q ⊗ᵥ D.I = D.obj ⊗ᵥ A.obj Q :=
  Ivl.tensor_right_comm (A.bare_obj _) D.bare d.dp'.symm D.d.symm d.di'

lemma shuffle_rect (X Y) :
    (A.box D.P Q).cyl D.I (A.rect D.P Q X Y) =
      D.obj.rect (A.obj Q) (D.flag X) (A.slot Q Y) := by
  let m := D.gen.mobile
  have h := ((m.apart_obj d.dp).prod (m.apart_slot d.dp X)).symm
  exact Ivl.rect_shuffle (D.gen.mds.has_slot ..) (D.gen.mds.has_slot ..) (A.bare_obj _) D.bare
    ((m.apart_obj h).prod (m.apart_slot h Y)) (D.d.prod (D.dslot X))
    (d.di'.symm.prod (m.apart_slot d.di.symm Y))

lemma shuffle_right (Y) :
    (A.box D.P Q).cyl D.I ((A.obj Q).cyl (A.obj D.P) (A.slot Q Y)) =
      (A.obj Q).cyl D.obj (A.slot Q Y) := by
  unfold box
  rw [Ivl.tensor_comm,Ivl.cyl_cyl (D.gen.mds.has_slot ..) (A.bare_obj _) D.bare d.dp'.symm
    d.di'.symm (D.gen.mobile.apart_slot (D.gen.mobile.apart_obj d.dp).symm Y)
    (D.gen.mobile.apart_slot d.di.symm Y) D.d.symm]

end Flank
end Deck
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
