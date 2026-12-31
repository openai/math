module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeFair
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.KBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Splice.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeRealize
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeEscape
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeValidation

/-!
# Bridge: results for VI assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## Abstract chart criterion gives the auxiliary spacetime
-/

section
namespace Pulse.Ferry

variable [KBoundAPI] [KAPI] [Lor.PathTheory] [Lor.LimitAPI] [Lor.PushAPI]

private lemma yes {b : Ferry} {X : Glue.Tab} {r : Foot b X} {d} (h : r.Harbor d) :
    r.Yes where
  toFit := h.fit
  closedS := h.closedS
  closedD := h.closedD
  compactB := h.compactB
  compactT := h.compactT
  closedM := h.closedM
  compactCH := h.compactCH
  subB := h.subB
  subT := h.subT
  subM := h.subM
  BD := h.BD
  MD := h.MD
  interD := h.interD
  sides := h.sides
  omegaS := h.omegaS
  omegaM := h.omegaM
  omegaCH := h.omegaCH
  scri := h.scri
  clockB := h.clockB
  clockT := h.clockT
  clockCH := h.clockCH
  clockM := h.clockM
  sP := h.sP
  sF := h.sF
  shape := h.shape
  future := h.future
  receive := h.receive
  curvature := h.curvature
  edge := h.ch_interD
  deck := h.near_deck
  past := h.minus_past
  subCH := by
    rintro _ ⟨z, hz, rfl⟩
    exact Foot.pp_mem hz.1

public lemma fairResult [CurvatureAPI] : FairAPI where
  available hh := by
    obtain ⟨X, r, h⟩ := hh.harbor
    exact ⟨X, r, h.ok, h.reg, yes h, fun _ _ he hok hr => yes (h.map he hok hr)⟩

end Pulse.Ferry
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Ferry.fairResult
end Assembly.Main
end

/-!
## The bridge

Conclusion of the pulse-to-auxiliary-spacetime construction.
Also imports the Route result built from it. The output instances
are scoped to VI assembly.
-/

section
namespace Pulse.Shipment

open AP AP.Scri Edge Physical Ferry Handoff

variable [PhysicalAPI] [Tank.PerturbAPI] [Seeley.Theory]
    [GeometryAPI] [Splice.API] [KBoundAPI] [FairAPI]

public theorem makeAPI : API where
  cross := by
    obtain ⟨K, A, hd⟩ := Splice.API.splice
    obtain ⟨B, hB⟩ := eventually_atTop.mp eventually_goodSize
    refine ⟨_, hd, max 2 (max A B), le_max_left .., ?_⟩
    intro s gs hi U g d ht
    obtain ⟨hA, hbig⟩ := max_le_iff.mp (max_le_iff.mp hi).2
    obtain ⟨k, ha⟩ := gs.cost K
    have ex (p) (hp : p ∈ U) : ∃ h, s.Hook p h K (g p) (d p) := by
      have t := ht p hp
      obtain ⟨_, hl, f⟩ := t.far
      obtain ⟨h, hh⟩ := t.backdrop _ hA _ _ _ hl f (gs.anchor t.param t.compact) t.slab
      exact ⟨h, gs, hB _ hbig, t.param, t.compact, hh⟩
    choose! H hk using ex
    refine ⟨fun p => s.ship p (H p) k, fun p hp => (hk p hp).deliver ha, ?_,
      series (fun p hp => (hk p hp).trim) H k⟩
    intro p hp
    obtain ⟨_, _, f⟩ := (ht p hp).far
    exact (hk p hp).room ((hk p hp).deliver ha).available f

end Pulse.Shipment
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Shipment.makeAPI
end Assembly.Main
end

/-!
Finish the Route using the seam agreement across the departure cut.
-/

section
namespace Pulse.Shipment
open Physical AP
open Kerr (x ang rad_ang continuous_x)

variable [PhysicalAPI]

lemma Delivery.toMatch {s : Shipment} {p : Param} {d : Backdrop} {b : Ferry} {a : Hearth}
    (h : s.Delivery p d b) (hs : s.Good)
    (hR : a.R = s.R) (hv : a.b.v = s.t.a)
    (he : ∀ n, rad n = 1 → a.b.edge n = s.e.edge n)
    (ha : ∃ r > 0, ∀ q ∈ s.e.ribbon s.t.a r, a.f.a (event q) = gmat 1 (s.e.u q) q) :
    b.Match a where
  length := h.length.trans hR.symm
  seam := h.v0.trans hv.symm
  height n hn := (h.height n hn).trans (he n hn).symm
  metric z hz := by
    have hz₂ : x z < 2 := hz.2.1
    have hz₀ : z 0 = s.t.a := hz.1.trans hv
    have hn := rad_ang hz₂
    have hw : x z ∈ Icc 0 (s.e.edge (ang z)) := by
      rw [← he _ hn]; exact hz.2.2
    have hb : z ∈ b.bottom := by
      refine ⟨hz₀.trans h.v0.symm, hz₂, ?_⟩
      rw [h.height _ hn]
      exact hw
    obtain ⟨_, he', -⟩ := hs.embarks
    obtain ⟨r, hr, ha⟩ := ha
    have hc : ContinuousAt (fun y => s.e.edge (ang y)) z :=
      (he'.cargo.edge hn).continuousAt.comp
        (Kerr.contDiffAt_ang (k := 0) hz₂).continuousAt
    have hnear : ∀ᶠ y in 𝓝 z, y 0 ∈ Embark.band s.t.a r :=
      (continuous_apply 0).continuousAt (hz₀.symm ▸
        Icc_mem_nhds (sub_lt_self _ hr) (lt_add_of_pos_right _ hr))
    have hlt : ∀ᶠ y in 𝓝 z, x y < s.e.edge (ang y) + r :=
      continuous_x.continuousAt.eventually_lt (hc.add continuousAt_const)
        (hw.2.trans_lt (lt_add_of_pos_right _ hr))
    filter_upwards [h.seam z hb, hnear, hlt,
      continuous_x.continuousAt.eventually (eventually_lt_nhds hz₂)]
      with y hm ha' hw' hy₂
    intro hy₀
    rw [hm hy₀]
    have hrib : liftPt y ∈ s.e.ribbon s.t.a r := by
      have hu := liftPt_ne hy₂
      refine ⟨ha', ⟨hy₀, ?_⟩, hu⟩
      rw [← ang_event hu hy₂, event_liftPt hy₂]
      exact hw'.le
    have := ha _ hrib
    rw [event_liftPt hy₂] at this
    exact this.symm

public theorem makeRouteAPI [API] : RouteAPI where
  build := by
    obtain ⟨D, d, A, hA, k⟩ := API.cross
    refine ⟨D, d, A, hA, ?_⟩
    intro s hs hA' l disk g d ht a f hr hv he hm hread
    obtain ⟨B, hB, room, hs'⟩ := k s hs hA' (Ioo l 1 ×ˢ disk) g d ht
    refine ⟨B, {
      available := fun p hp => (hB p hp).available
      matchAP := fun p hp => (hB p hp).toMatch hs hr hv he hm
      reads := fun p hp => hread p hp _ (hB p hp).reads
      finale := fun p hp => ?_
      edge := fun p hp => (hB p hp).edge
      addr := fun p hp n _ => congrFun (hB p hp).addr n
      series := fun y hy => ?_
    }, room⟩
    · rw [(hB p hp).length]
      exact (hB p hp).finale
    · have eq : {x | (x, y) ∈ Ioo l 1 ×ˢ disk} = Ioo l 1 := by ext; simp [hy]
      rw [← eq]
      exact hs' y

end Pulse.Shipment
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Shipment.makeRouteAPI
end Assembly.Main
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
