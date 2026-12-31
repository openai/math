module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaTheory
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalMDS
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Amplifying packets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Pointwise

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}

variable {P Q R R' : Chart G ι} {F F' : MP G ι}

/-- Setup for replay with amplifications of packets. -/
structure Stations (A : Slots G ι S) : Prop extends A.Scene where
  foils {Q : Chart G ι} {F : MP G ι} (hq : 0 < Q.width) (hf : F.mass = Q.width) :
    Foil 1 {Q.wire} (A.tab Q F)
  smallTests {E : Set ι} (he : E.Infinite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, A.Detects T ∧ T.Countable ∧
      ∀ X ∈ T, X.mass < δ ∧ ∃ i ∈ E, ∃ f, Finsupp.single i f = X

/-- A pair of charts for amplifying the first using a trim of the second. -/
structure Port (A : Slots G ι S) (P R : Chart G ι) (F : MP G ι) : Prop extends A.Stations where
  ne : P.wire ≠ R.wire
  pos : 0 < R.width
  eqn : F.mass = R.width

namespace Port

def side (p : A.Port P R F) : Side S 1 where
  r := {R.wire}
  B := A.tab R F
  foil := p.foils p.pos p.eqn
  I := A.obj P
  bare := A.bare_obj P
  apart := by
    apply p.mobile.apart_obj
    rw [apart_comm,apart_singleton,←Chart.apart_right,Chart.apart_iff]
    exact p.ne

lemma apart_side (p : A.Port P R F) {V : Type*} [MulAction Sym V] {v : V}
    (hv : Apart v R) : Apart p.side.r v := by
  rw [apart_comm]
  exact apart_singleton.mpr (Chart.apart_right.mp hv)

variable [Zoom] [Replay S 1]

abbrev upSlot (p : A.Port P R F) (X : MP G ι) : Cut (zoom S 1) := p.side.payload (A.slot P X)

lemma ev_sub (p : A.Port P R F) (l : PlayFilter S) {x}
    (hx : (A.obj P).Has x) (hd : Apart x R) :
    ∀ᶠ z in l.f, z.ReSub p.side ((A.obj P).ampSub (A.zTab 1 R F) x) x :=
  l.ev_payload p.side hx (p.apart_side hd)

lemma ev_rel (p : A.Port P R F) (q : A.Port Q R F)
    (l : PlayFilter S) {a : Cut S} (ha : a.Rel (A.obj P) (A.obj Q)) (hd : Apart a R) :
    ∀ᶠ z in l.f, z.ReRel p.side q.side ((A.obj P).ampRel (A.obj Q) (A.zTab 1 R F) a) a :=
  l.ev_carry p.side q.side rfl rfl ha (p.apart_side hd)

lemma ev_slot (p : A.Port P R F) (l : PlayFilter S) (X) :
    ∀ᶠ z in l.f, z.ReSub p.side (p.upSlot X) (A.slot P X) :=
  p.ev_sub l (p.mds.has_slot ..)
    (p.mobile.apart_slot (Chart.apart_iff.mpr p.ne.symm) X).symm

variable {a : Cut (zoom S 1)} {δ : ℝ}

lemma ev_horizontal_aux (p : A.Port P R F) (q : A.Port Q R' F') (l : PlayFilter S)
    (ha : a.Hom p.side.up q.side.up)
    {E : Set ι} (he : E.Infinite) (hδ : 0 < δ)
    (ht : ∀ (X : MP G ι), X.mass < δ → (∃ i ∈ E, ∃ f, Finsupp.single i f = X) →
      a.image (p.upSlot X) ≤ q.upSlot X) :
    ∀ᶠ z in l.f, ∃ b, z.ReRel p.side q.side a b ∧ A.Horizontal P Q b := by
  obtain ⟨T,hd,hc,hT⟩ := p.smallTests he hδ
  filter_upwards [l.ev_replay p.side q.side ha.rel,
    (eventually_countable_ball hc).mpr fun X _ => p.ev_slot l X,
    (eventually_countable_ball hc).mpr fun X _ => q.ev_slot l X] with z hb hX hY
  obtain ⟨b,hb⟩ := hb
  exact ⟨b,hb,hd.horizontal (hb.hom ha) fun X hx =>
    ((hb.image (hX X hx)).le_iff (hY X hx)).mp (ht X (hT X hx).1 (hT X hx).2)⟩

lemma ev_horizontal (p : A.Port P R F) (q : A.Port Q R' F') (l : PlayFilter S) [Infinite ι]
    (ha : a.Hom p.side.up q.side.up)
    (hδ : 0 < δ) (ht : ∀ (X : MP G ι), X.mass < δ → a.image (p.upSlot X) ≤ q.upSlot X) :
    ∀ᶠ z in l.f, ∃ b, z.ReRel p.side q.side a b ∧ A.Horizontal P Q b :=
  p.ev_horizontal_aux q l ha Set.infinite_univ hδ fun X hx _ => ht X hx

lemma ev_hiso (p : A.Port P R F) (q : A.Port Q R' F') (l : PlayFilter S) [Infinite ι]
    (ha : a.Iso p.side.up q.side.up)
    (hδ : 0 < δ) (ht : ∀ (X : MP G ι), X.mass < δ → a.image (p.upSlot X) ≤ q.upSlot X) :
    ∀ᶠ z in l.f, ∃ b, z.ReRel p.side q.side a b ∧ A.HIso P Q b :=
  (p.ev_horizontal q l ha.hom hδ ht).mono fun _ =>
    Exists.imp fun _ ⟨hb,h⟩ => ⟨hb,p.mds.hiso_of_iso h (hb.iso ha)⟩

end Port

lemma MDS.horizontal_zero (h : A.MDS) (P Q) :
    A.Horizontal P Q ((A.obj P).zero (A.obj Q)) where
  hom := Ivl.hom_zero ..
  slot_le X := by rw [Ivl.image_zero]; exact (h.has_slot ..).1

lemma MDS.hiso_zero (h : A.MDS) (hp : P.width ≤ 0) (hq : Q.width ≤ 0) :
    A.HIso P Q ((A.obj P).zero (A.obj Q)) := by
  have eq : ((A.obj P).zero (A.obj Q)).rev = (A.obj Q).zero (A.obj P) := by
    rw [Ivl.zero,Ivl.zero,Cut.rev_prod,(h.obj_zero _).mpr hp,(h.obj_zero _).mpr hq]
  exact ⟨h.horizontal_zero .., eq.symm ▸ h.horizontal_zero ..⟩

namespace Stations

variable [Infinite ι] [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry] [Replay S 1] [DeltaTheory]

lemma iso_apart (h : A.Stations) (hne : P.wire ≠ Q.wire) (he : P.width = Q.width) :
    ∃ a, A.HIso P Q a := by
  rcases le_or_gt P.width 0 with hp|hp
  · exact ⟨_,h.mds.hiso_zero hp (he ▸ hp)⟩
  obtain ⟨F,hf⟩ := MP.exists_mass G ι hp.le
  have hq := hp.trans_eq he
  have p : A.Port P Q F := ⟨h,hne,hq,hf.trans he⟩
  have q : A.Port Q P F := ⟨h,hne.symm,hp,hf⟩
  have d := (h.toSeams.deltaLaws hne hp hq).theta p.eqn q.eqn
  obtain ⟨_,a,-,ha⟩ := (p.ev_hiso q h.sat.play d.iso hp fun X _ => (d.slot X).le).exists
  exact ⟨_,ha⟩

lemma exists_iso (h : A.Stations) (he : P.width = Q.width) :
    ∃ a, A.HIso P Q a := by
  by_cases hne : P.wire ≠ Q.wire
  · exact h.iso_apart hne he
  obtain ⟨g,hg⟩ := (Local.singleton P.wire).exists_fresh_chart P
  have hne' : (g • P).wire ≠ P.wire := hg
  obtain ⟨a,ha⟩ := h.iso_apart hne'.symm rfl
  obtain ⟨b,hb⟩ := h.iso_apart (P:=g • P) (Q:=Q)
    (fun h' => hne' (h'.trans (not_ne_iff.mp hne).symm)) he
  exact ⟨_,ha.seq hb⟩

end Stations
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
