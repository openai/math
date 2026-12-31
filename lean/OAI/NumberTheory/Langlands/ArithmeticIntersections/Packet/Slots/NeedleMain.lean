module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CarrierPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.NeedleSweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ForgeTwin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.RiseAction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeltaPitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.HorizontalFresh
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaSymmetry

/-!
# Unary secant synthesis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open _root_.Filter
open scoped Topology

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable {A : Slots G ι S}
variable {P Q R : Chart G ι} {F : MP G ι}
variable {W : Chart G ι → Cut S} {x y a : Cut S}

open Forge

lemma MDS.theta_reach (h : A.MDS) (P Q : Chart G ι) (F) :
    (A.delta 1 P Q).hi.diag ≤ A.theta P Q F := by
  have a := (h.fwd_pitch P Q 1 F).diag_le_step
  have b := (h.fwd_pitch Q P 1 F).diag_le_step
  rw [theta,h.pitch_eq,h.pitch_eq]
  rw [Cut.le_pair]
  intro x y hxy
  obtain ⟨_,rfl⟩ := Cut.pair_mem_diag.mp hxy
  refine Cut.pair_mem_seq.mpr ⟨x,Cut.pair_mem_rev.mpr (a hxy),b ?_⟩
  rw [A.delta_comm]; exact hxy

namespace Stations

open Langlands

variable (h : A.Stations) [Replay S 1]
include h

lemma furnace [Infinite ι] (hp : 0 < P.width) (hf : F.mass = P.width) :
    ∃ Λ, Anvil (A.forge P F) Λ ∧ ∀ x, A.Inv P x → x ∈ Λ := by
  obtain ⟨g,d⟩ := P.supported.relocate P.supported
  let Q := g • P
  have ne := Chart.apart_iff.mp d
  have q : A.Port Q P F := ⟨h,ne,hp,hf⟩
  have p : A.Port P Q F := ⟨h,ne.symm,hp,hf⟩
  have t := p.thetaLaws q
  have send {x : Cut S} (s : Supports {P.wire} x) :
      Supports {Q.wire} (g • x) := by
    have v := s.smul g
    rw [Set.smul_set_singleton] at v
    exact v
  let b : Forge.Twin (A.forge P F) :=
    { ready := h.ready hp hf
      J := A.obj Q
      C := A.tab Q F
      D := fun i => A.tri P Q ((lens G).f i)
      r := {Q.wire}
      link := h.link p.ne F
      foil := h.foils p.pos p.eqn
      quot := h.mds.quot_tab Q 1 F
      g := g
      moved := h.mobile.smul_obj ..
      send := send
      θ := A.theta P Q F
      hom := t.iso.hom
      reach := by rw [(A.zRep_hi_delta ..).zCut_eq]; exact h.mds.theta_reach .. }
  have eq x (hx : A.Inv P x) : b.Equipped x := by
    have s := hx.supports h.mds
    refine ⟨hx.has,s,?_⟩
    have sy := send s
    have dy : Apart (g • x) P :=
      ((apart_singleton.mpr (Chart.apart_right.mp d.symm)).of_support (.singleton _) sy).symm
    obtain ⟨_,⟨a,r,ha⟩,rx,ry⟩ :=
      ((p.ev_hiso q h.sat.play t.iso hp (fun X _ => (t.slot X).le)).and
       ((p.ev_sub _ hx.has (hx.apart h.mds d).symm).and
       (q.ev_sub _ (b.moved_has hx.has) dy))).exists
    exact (((r.image rx).eq_iff ry).mpr (hx.image g ha)).le
  exact ⟨_,b.anvil (fun i e => eq _ (h.inv_slot ..)),eq⟩

theorem synth [Uncountable ι] [A.DetectionLaws] (c : A.CLayer) : A.Synth := by
  intro e W hw t ht he X sx P hp
  subst e
  obtain ⟨Q,hq,n⟩ := (Local.singleton P.wire).exists_width G ι t
  subst t
  obtain ⟨F,hf⟩ := MP.exists_mass G ι ht.le
  have p : A.Berth P Q F := ⟨⟨h,Ne.symm n,ht,hf⟩, hf.trans_lt he⟩
  have d := c.grid hw ht he
  obtain ⟨k,hk,kle,Y,hy,gap,inc⟩ := h.floating d hw hf p.apart.symm
  have ix := h.inv_slot Q X
  have small : k ⊔ A.slot Q X ≠ (A.obj Q).hi := by
    obtain ⟨z,hz,sz⟩ := d.exists_small h.toScene (Q := Q) rfl
      (d := Q.width - X.mass) (by linarith)
    intro eq
    have a := (A.obj Q).size_sup k (A.slot Q X)
    rw [eq,Ivl.size_hi,h.mds.rk_obj,h.mds.size_slot,max_eq_left ht.le] at a
    have b := Cut.gap_mono (kle z hz) ix.has.1
    rw [← hz.has.size_eq_gap] at b
    linarith only [a,b,sz,min_le_right Q.width X.mass]
  have g : Tendsto (fun i => (Y i ⊔ A.slot Q X).gap (k ⊔ A.slot Q X)) thinU.f (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds gap
      (fun i => Cut.gap_nonneg ..) (fun i => ?_)
    simpa only [Cut.gap_self,add_zero] using Cut.gap_sup (Y i) k (A.slot Q X) (A.slot Q X)
  obtain ⟨Λ,l,equip⟩ := h.furnace ht hf
  obtain ⟨ψ,s,kill⟩ := l.solve (fun i => Y i ⊔ A.slot Q X)
    (.of_forall fun i => equip _ ((hy i).sup ix)) (equip _ (hk.sup ix)) small g
  have v := (A.zRep_zObj 1 Q).hi.of_le (.of_forall fun i => (hy i).has.2)
  rw [(v.sup (Cut.ZRep.std _ _)).zCut_eq] at kill
  obtain ⟨a,ha⟩ := p.synthesize s (hw.has rfl) (hw.apart rfl p.apart).symm inc
    (le_sup_left.trans kill) (le_sup_right.trans kill)
  exact ⟨_,a,by rw [Chart.width_cut,hf],ha⟩

end Stations

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
