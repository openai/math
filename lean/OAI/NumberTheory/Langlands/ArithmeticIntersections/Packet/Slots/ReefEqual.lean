module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Reef
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Survey
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore

/-!
# Survey supplies comparisons between equal-width packets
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

variable [T2Space G] [Infinite ι] [Zoom]

namespace Reef

open Langlands

variable (r : Reef A P Q 1) (u : Ticket P) (t : Ticket Q)

lemma cast_swap (hx : X.mass < Q.width) :
    r.Cast (X + u.G₀) (r.net.hi ⊓ r.p.symm.flag u X) := by
  refine ⟨_,_,_,_,⟨u.half.knee (.const hx),False.elim,False.elim⟩,
    by simpa using add_comm X u.G₀,
    (r.rep.inf (r.p.symm.flag_rep ..)).congr (.of_forall fun i => ?_)⟩
  dsimp only [lost]
  rw [A.box_comm]

lemma cast_swap_root : r.Cast u.G₀ (r.net.hi ⊓ (r.p.symm.side u).up.lo) := by
  simpa only [zero_add,Pair.flag_zero] using r.cast_swap u (X := 0) (by simpa using r.hq)

lemma fwd_swap : r.net.Fwd (r.p.symm.side u).up := by
  refine r.sub_net.fwd.trans ?_
  unfold aboard Ivl.amp
  rw [Ivl.tensor_comm]
  exact (r.p.symm.up_quot u).fwd

lemma onto_swap : r.net.hi ⊔ (r.p.symm.side u).up.lo = (r.p.symm.side u).up.hi := by
  apply Ivl.fills (r.fwd_swap u)
  rw [(r.cast_swap_root u).gap,u.mass,scale_one,one_mul,
    add_sub_cancel_left,r.p.symm.up_rank u r.hq]

lemma amplify_equal (e : u.G₀ = t.G₀) :
    ∃ a : Cut (zoom S 1), a.Iso (r.p.side t).up (r.p.symm.side u).up ∧
      ∀ X, a.image (r.p.flag t X) = r.p.symm.flag u X := by
  have h : r.net.Facet (r.p.side t).up (r.p.symm.side u).up :=
    ⟨r.fwd t,r.fwd_swap u,r.onto t,(r.cast_root t).eq (by simpa [e] using r.cast_swap_root u)⟩
  have iso := h.iso (r.onto_swap u)
  refine ⟨_,iso, MP.single_induction r.hp ?_ ?_⟩
  · intro X Y hx hy
    rw [Pair.flag_sup,iso.image_sup (r.p.has_flag ..),hx,hy,Pair.flag_sup]
  · intro i f hf
    have hx : (Finsupp.single i f).mass < P.width := by simpa
    have hy : (Finsupp.single i f).mass < Q.width := by
      rwa [← t.mass, ← e,u.mass]
    rw [h.sym_image (r.p.has_flag ..) (r.p.symm.has_flag ..)
         ((r.cast_flag t hx).eq (by simpa [e] using r.cast_swap u hy)),
      iso.ran,inf_eq_left.mpr (r.p.symm.has_flag ..).2]

include r in
lemma compare [Replay S 1] (sat : Sat S) (e : P.width = Q.width)
    {E : Set (MP G ι)} (he : E.Countable) :
    ∃ a : Cut S, a.Iso (A.obj P) (A.obj Q) ∧
      ∀ X ∈ E, a.image (A.slot P X) = A.slot Q X := by
  obtain ⟨F,hf⟩ := MP.exists_mass G ι r.hp.le
  let u := ticket r.hp hf
  let t := ticket r.hq (hf.trans e)
  obtain ⟨a,h,m⟩ := r.amplify_equal u t rfl
  obtain ⟨_,⟨b,w⟩,x,y⟩ := ((sat.play.ev_replay _ _ h.rel).and
    ((r.p.ev_flag t sat.play he).and (r.p.symm.ev_flag u sat.play he))).exists
  exact ⟨_,w.iso h,fun X hx => ((w.image (x X hx)).eq_iff (y X hx)).mp (m X)⟩

end Reef

/-- Countable slot comparisons. -/
def Replacements (A : Slots G ι S) : Prop :=
  ∀ ⦃P Q R : Chart G ι⦄, 0 < P.width → P.width = R.width →
    Apart Q P → Apart Q R → ∀ ⦃E : Set (MP G ι)⦄, E.Countable →
      ∃ a : Cut S, a.Iso (A.obj P) (A.obj R) ∧ Apart Q a ∧
        ∀ X ∈ E, a.image (A.slot P X) = A.slot R X

lemma Survey.replacements [Replay S 1] [SecondCountableTopology G] [LinearOrder ι]
    [ZoomGeometry] (h : A.Survey) (sat : Sat S)
    {σ : ZIdx → ι} (escape : Tendsto σ thinU.f atBot) :
    A.Replacements := by
  intro P Q R hp e dp dr E he
  have compare {U V : Chart G ι} (hu : 0 < U.width)
      (e' : U.width = V.width) (d : Apart U V) :
      ∃ a : Cut S, a.Iso (A.obj U) (A.obj V) ∧
        ∀ X ∈ E, a.image (A.slot U X) = A.slot V X := by
    have ne := Chart.apart_iff.mp d
    obtain ⟨b⟩ := h.ballot ne (lens G).band escape
    let r : Reef A U V 1 :=
      ⟨⟨h.mds,h.mobile,ne⟩,hu,e' ▸ hu,_,(lens G).band,_,b.lace⟩
    exact r.compare sat e' he
  obtain ⟨g,d⟩ := P.supported.relocate (P.supported.prod R.supported)
  obtain ⟨a,ha,ma⟩ := compare hp (P.width_smul g).symm d.fst.symm
  obtain ⟨b,hb,mb⟩ := compare (show 0 < (g • P).width from hp) e d.snd
  obtain ⟨k,dk,kk⟩ := (a ≫ₖ b).supported.relocate_fix (dp.prod dr)
  have kp : k • P = P := congrArg Prod.fst kk
  have kr : k • R = R := congrArg Prod.snd kk
  refine ⟨_,?_,dk.symm,?_⟩
  · simpa only [h.mobile.smul_obj,kp,kr] using (ha.seq hb).smul k
  intro X hX
  have m : (a ≫ₖ b).image (A.slot P X) = A.slot R X := by
    rw [Cut.image_seq,ma X hX,mb X hX]
  simpa only [Cut.smul_image,h.mobile.smul_slot,kp,kr] using congrArg (k • ·) m

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
