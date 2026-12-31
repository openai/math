module

public import OAI.NumberTheory.Langlands.SlotPeriod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SoftExchange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Coast.Alternate
import OAI.NumberTheory.Langlands.CutCylinderMap

/-!
# First crossing for soft optimizers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open TimeGroup _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space} {A : Slots G ι S} {P Q R : Chart G ι} {z : TimeGroup G}
variable {X Y : MP G ι} {x y : Cut S}
variable {h : S.Gauge} {a b δ : ℝ}

/-- Supported optimum for a slot. -/
structure Prize (A : Slots G ι S) (P : Chart G ι) (h : S.Gauge)
    (a b : ℝ) (X : MP G ι) (x : Cut S) : Prop where
  has : (A.obj P).Has x
  support : Supports {P.wire} x
  opt : h.Opt a b (A.slot P X) x

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma Prize.apart (u : A.Prize P h a b X x) {α : Type*} [MulAction Sym α] {z : α}
    (d : Apart z P) : Apart z x :=
  (apart_singleton.mpr (Chart.apart_right.mp d)).of_support (.singleton _) u.support

variable [LinearOrder ι] {j : ι} [NoMinOrder ι]

lemma Prize.cyl (u : A.Prize P h a b X x)
    (r : A.Period h j) (hp : P.Fresh j) (hq : Q.Fresh j) (d : Apart Q P) :
    h.Opt a b ((A.obj P).cyl (A.obj Q) (A.slot P X)) ((A.obj P).cyl (A.obj Q) x) := by
  have w := (r.mobile.apart_obj d.symm).symm
  exact u.opt.cyl (r.split_obj hq) (A.bare_obj _) (r.flat_obj hp).2
    (r.mds.has_slot ..) u.has (r.mobile.apart_obj w) (r.mobile.apart_slot w _) (u.apart w)

namespace Coast

open Langlands

variable (c : A.Coast P Q z)
private lemma first (j : ι) (hp : P.Fresh j) (hq : Q.Fresh j) :
    ∃ t, (c.west t).Fresh j ∧ ∀ i, (Q.cut (t.trim i)).Fresh j := by
  obtain ⟨W,m,w,_⟩ := MP.exists_fresh_mass_sup j (0 : MP G ι) c.hq.le
  refine ⟨ticket c.hq m,hp.cut ?_, fun i => hq.cut ?_⟩
  · change (W.zoom _).Fresh j
    unfold Finsupp.Fresh
    rw [MP.support_zoom]
    exact w
  · intro k hk
    apply w
    exact Finsupp.support_mono (trim_le W i) hk

variable [Zoom] [T2Space G]
-- nonempty follows from j but easier to keep

lemma primary [Nonempty ι] (r : A.Period h j) (hp : P.Fresh j) (hq : Q.Fresh j)
    (flat : ∀ᶠ i in thinU.f, h.Flat (c.D i))
    (u : A.Prize P h a b X x) (n : A.Prize Q h (a - δ) (b + δ) Y y) (d : 0 < δ)
    (hx : X.mass < P.width) (hy : Y.mass < Q.width) (le : X.zoom z ≤ Y) :
    ∃ t, c.Carries t x y := by
  obtain ⟨t,w,f⟩ := c.first j hp hq
  have bay := Ivl.ZRep.std 1 (c.bay t)
  let R i := ((A.box P Q).sub (c.D i)).mirror (A.box P (Q.cut (t.trim i))) (c.bay t)
  have rep : (c.ship t).ZRep R :=
    (c.net_rep.ident.seq (c.p.up_rep t).ident).rev.seq (c.net_rep.ident.seq bay.ident)
  have image := c.carries_slot t hx hy le
  have rev := ((c.hom t).image_le_iff (c.p.has_flag t X)
    ((c.has_hold t (c.p.mds.has_slot Q Y)).map _)).mp image
  refine ⟨t,Space.Gauge.zopt (a := a) (b := b) (h := h)
    (c.p.payload_rep ..) (.std ..) (c.p.payload_rep ..) (.std ..) rep d ?_ image rev⟩
  filter_upwards [flat] with i hi
  have net := (r.flat_box hp hq).sub hi
  exact ⟨u.cyl r hp (f i) ((Chart.cut_apart _).mpr c.p.apart.symm),
    n.cyl r hq w (c.pair t).apart,
    (net.step (r.flat_box hp (f i))).rev.seq (net.step (r.flat_box w hq))⟩

lemma awarded [Nonempty ι] [Replay S 1] (sat : Sat S)
    (mf : c.Manifest) (rep : A.Replacements)
    (r : A.Period h j) (hp : P.Fresh j) (hq : Q.Fresh j)
    (flat : ∀ᶠ i in thinU.f, h.Flat (c.D i))
    (u : A.Prize P h a b X x) (n : A.Prize Q h (a - δ) (b + δ) Y y) (d : 0 < δ)
    (hx : X.mass < P.width) (hy : Y.mass < Q.width) (le : X.zoom z ≤ Y) :
    ∀ t, c.Carries t x y := by
  obtain ⟨t,w⟩ := c.primary r hp hq flat u n d hx hy le
  exact fun _ => c.alternate t _ sat mf rep n.has n.support u.has (u.apart c.p.apart.symm) w

end Coast
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
