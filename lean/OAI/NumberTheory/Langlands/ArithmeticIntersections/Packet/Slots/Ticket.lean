module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Trim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpRules
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.FoilRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replicate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SlotIn

/-!
# Trim tickets for one-sided amplification
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

open Langlands.TimeGroup _root_.Filter
open scoped Topology Pointwise

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y : MP G ι} {x y : Cut S}

/-- Gauge cut of full mass with a moving trim leaving exactly zMass. -/
structure Ticket (Q : Chart G ι) where
  G₀ : MP G ι
  trim : ZIdx → MP G ι
  mass : G₀.mass = Q.width
  lim : Tendsto trim thinU.f (𝓝 G₀)
  width : ∀ᶠ i in thinU.f, (Q.cut (trim i)).width = zMass i

def ticket (hp : 0 < Q.width) (hm : X.mass = Q.width) : Ticket Q :=
  ⟨X,trim X,hm,tendsto_trim X,ev_width_trim hp hm⟩

namespace Ticket

variable (t : Ticket Q)

lemma half : HalfKnee Q.width t.trim t.G₀ :=
  ⟨t.lim,t.width.mono fun i hi => by rw [Chart.width_cut] at hi; exact hi.ge⟩

variable (A)

def tab (i) := A.obj (Q.cut (t.trim i))

abbrev coeff [Zoom] := zIvl 1 (t.tab A)

end Ticket

/-- The zoomed box on standard inputs. -/
abbrev aboard [Zoom] (A : Slots G ι S) (P Q : Chart G ι) :=
  (A.obj P).amp ((A.obj Q).map (zStd 1))

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma rep_aboard [Zoom] (A : Slots G ι S) (P Q : Chart G ι) :
    (A.aboard P Q).ZRep (fun _ => A.box P Q) :=
  (Ivl.ZRep.std _ _).amp _

namespace Pair

variable (p : A.Pair P Q) (t : Ticket Q)
variable [Infinite ι] [T2Space G]
include p

lemma foil : Foil 1 {Q.wire} (t.tab A) := by
  refine ⟨.singleton _,Framed.const (A.obj Q).hi,
    fun i => p.mobile.supports_obj (Q.cut (t.trim i)),?_⟩
  filter_upwards [t.width] with i hi
  refine ⟨A.bare_obj _,p.mds.replication p.mobile ?_⟩
  rw [pow_one,hi,zMass,mul_inv_cancel₀]
  exact_mod_cast (zCount_pos i).ne'

def side : Side S 1 where
  r := {Q.wire}
  B := t.tab A
  foil := p.foil t
  I := A.obj P
  bare := A.bare_obj _
  apart := (apart_singleton.mpr (Chart.apart_right.mp
    (p.mobile.apart_obj p.apart.symm).symm)).symm

variable [Zoom]

omit [Zoom] in
lemma apart_side (d : Apart Q x) : Apart (p.side t).r x :=
  (apart_singleton.mpr (Chart.apart_right.mp d.symm)).symm

lemma apart_coeff {α : Type*} [MulAction Sym α] {x : α} (d : Apart Q x) :
    Apart (t.coeff A) x :=
  ((apart_singleton.mpr (Chart.apart_right.mp d.symm)).of_support
    (.singleton _) (p.foil t).supports_z).symm

lemma ok : (A.obj P).AmpOK (t.coeff A) :=
  ⟨(p.foil t).bare,p.apart_coeff t (p.mobile.apart_obj p.apart.symm)⟩

lemma up_rank (hp : 0 < P.width) :
    (p.side t).up.rk = ZRank.lead 1 P.width := by
  change ((A.obj P).amp (t.coeff A)).rk = _
  rw [(p.ok t).rk,(p.foil t).rank,ZRank.std_mul_lead,mul_one,
    p.mds.rk_obj,max_eq_left hp.le]

lemma up_rep : (p.side t).up.ZRep (fun i => A.box P (Q.cut (t.trim i))) :=
  (p.foil t).zRep.amp _

lemma payload_rep (x) :
    ((p.side t).payload x).ZRep (fun i => (A.obj P).cyl (t.tab A i) x) :=
  (p.foil t).zRep.ampSub _ x

lemma up_quot : (p.side t).up.IsQuot (A.aboard P Q) := by
  apply (Ivl.IsQuot.refl _).tensor
  have a := Ivl.ZRep.std 1 (A.obj Q)
  have b := (p.foil t).zRep
  have q i := p.mds.isQuot Q (t.trim i)
  exact ⟨a.lo.le b.lo (.of_forall fun i => (q i).lo_le), b.hi.eq a.hi
    (.of_forall fun i => (q i).hi_eq)⟩

abbrev flag (X : MP G ι) := (p.side t).payload (A.slot P X)

lemma has_flag (X) : (p.side t).up.Has (p.flag t X) :=
  (p.mds.has_slot ..).ampSub _

lemma flag_rep (X) :
    (p.flag t X).ZRep (fun i => (A.box (P.cut X) (Q.cut (t.trim i))).lo) :=
  (p.payload_rep t _).congr (.of_forall fun i => p.mds.slotIn_eq P (t.tab A i) X)

lemma flag_sup (X Y) : p.flag t (X ⊔ Y) = p.flag t X ⊔ p.flag t Y := by
  unfold flag Side.payload
  rw [p.mds.slot_sup]
  exact Ivl.ampSub_sup _ (p.ok t).bare
    (p.apart_coeff t (p.mobile.apart_slot p.apart.symm _))
    (p.apart_coeff t (p.mobile.apart_slot p.apart.symm _))

lemma flag_zero : p.flag t 0 = (p.side t).up.lo := by
  unfold flag Side.payload
  rw [A.slot_zero]
  exact Ivl.ampSub_lo (p.side t).I _

lemma ev_flag [Replay S 1] (l : PlayFilter S) {E : Set (MP G ι)} (he : E.Countable) :
    ∀ᶠ v in l.f, ∀ X ∈ E, v.ReSub (p.side t) (p.flag t X) (A.slot P X) :=
  (eventually_countable_ball he).mpr (fun X _ =>
    l.ev_payload (p.side t) (p.mds.has_slot ..)
      (p.apart_side t (p.mobile.apart_slot p.apart.symm X)))

end Pair

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
