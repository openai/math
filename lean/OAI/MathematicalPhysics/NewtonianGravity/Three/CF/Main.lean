module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Rig
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Compression.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Run
import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.Stage
import OAI.MathematicalPhysics.NewtonianGravity.Three.CF.SlotHarm

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CF

open Filter CE Cal Mech Compression
open scoped FastCore

noncomputable section

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A} {k : Knobs}

namespace Rig

variable (I : Rig E k)

private def bottom (H : NHam D I.calls) : CG.Bottom D I.l I.code where
  H := H
  cost := I.budget
  src := I.start
  arrived := I.arrival

private theorem port_eq (H : NHam D I.calls) (side : Side) :
    Plug.spot (S := I.setup) (c := I.ctrl) (I.bottom H) side = I.spot side := by
  cases side <;> rfl

private theorem bottom_good {d : Drive D (Call D)} (hd : Mid.Good I d) (hs : I.SlotGood)
    {b : Batch D (Tick.Row D)}
    (he : b.flow I.Mc = d.flow I.Mc * LMap.vprod I.len I.turn)
    {H} (h : b.Compressed I.C I.code I.M H) :
    (I.bottom H).Good I.C k I.M := by
  refine ⟨h.tick, h.mark, h.deg, h.sparse, h.pred,
    .of_forall fun _ => Real.rpow_nonneg (scaleL.pos _).le _, ?_, ?_⟩
  · filter_upwards [ADom.tendsto_local_fst.eventually I.glue] with _ hg hx
    exact congrFun (hg hx) _
  · have hr := I.run hd.gives hs
    rw [← he] at hr
    exact (hr.replace ((LMap.Near.refl _ _).mul h.near) :)

private theorem socket {P : CC.Packet} {rom : ℕ}
    (h : Tick.Hatches I.lab k I.setup P rom I.code I.ticks) {H}
    (hb : (I.bottom H).Good I.C k I.M) :
    Plug.Socket I.setup k I.lab.j I.ctrl (I.station P rom) I.M (I.bottom H) := by
  refine ⟨I.accurate, I.precise, rfl, ?_, hb, .of_forall fun _ => le_rfl, ?_, ?_, ?_⟩
  · have := I.strong
    change I.rad =Θ[I.l] _
    rates I.large [I.rad_wt]
  · intro side
    rw [I.port_eq]
    exact I.dock h side
  · intro side
    rw [I.port_eq]
    exact I.port side
  · intro side
    rw [I.port_eq]
    exact I.smooth side

end Rig

end

public theorem contract : Mid.Spec → Compression.Spec → Contract := by
  intro mid compress D A E
  filter_upwards [eventually_regime D, mid E, slot_good E,
    staging E, compress D (Tick.Row D)] with k hk hm hs ht hc S l p c T P rom hp hctrl hrat hatch
  let I : Rig E k := ⟨S, l, p, hp, c, hctrl, T, hrat, hk⟩
  obtain ⟨d, hd⟩ := hm I
  obtain ⟨b, hb, he⟩ := ht I (hs I) d hd
  obtain ⟨H, hH⟩ := hc I.C I.M I.code b I.accurate hb
  exact ⟨I.M, I.bottom H, I.socket hatch (I.bottom_good hd (hs I) he hH)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CF
