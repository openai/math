module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelRelayData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelJunction

-- internal

/-!
# Microlocal relay

Collects the kernel results used for emission, zoom and contact
in [V] I.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false

public section
noncomputable section

variable {c : Source.Config} {s : Station c} {R : ℝ}

theorem relay [c.Ready] (hs : s.Good) (hl : s.Lobby R) : s.Relay R := /-impl-/
  {
    finite := hs.host.dynamics.finite
    coeff := Console.coeff hs
    prin := fun _ => Console.principal _
    frozen := fun _ _ hx => Console.frozen hs (clear_subset_tube hx)
    beam := fun x _ ht => (Door.route x ht).beam
    beamOpen := fun x _ ht => (Door.route x ht).near.mono (fun _ h => h.beam)
    finish := Door.outlet hs hl
    exit_near := Door.near hs
    past := fun h _ => Console.past hs hl h
    pw := Console.pw hs hl _
    action := Console.action hs hl _
    tends := Console.tends hs hl _
    transpose := Console.transpose hs hl
    wave_test := Console.test hs
    zero := fun h _ => Console.zero hs hl _ h
    front := Face.front hs hl
    start := Latch.start hs hl
    obstruction := Latch.obstruction hs hl
    tap_regular := fun h p c x w hw hz => (Latch.tap_regular hs hl h p c x w hw hz).self_of_nhds
    tap_kernel := fun h p _ x _ => Junction.kernel hs hl h p x
  }

open Kernel Veil Set Filter Topology MeasureTheory

/-- In the regular regime, K is smooth and the limit identifies it locally. -/
theorem pin [c.Ready] (hs : s.Good) (hl : s.Lobby R) {p q : Port} {T : ℝ}
    (hp : s.Outlet R p) (hq : s.Inlet R q) (hc : Cyl.Ch (s.G .inner) p.1 q.1)
    (hn : ¬ s.Contact p q) (hx : s.Exit p T) :
    CAt ⊤ (Function.uncurry s.K) (p, q) ∧ ∀ᶠ z in 𝓝 (p, q),
      Tendsto (Weak.seq (s.tap (s.direct.field z.2) z.1 T 1)) atTop (𝓝 (s.K z.1 z.2)) ∧
      ∀ [Weak.Tick], IntegrableOn (fun t => s.direct.field z.2 (z.1.hit s.glass t) ⬝ᵥ s.beam z.1 t)
        (Icc z.1.time T) := /-impl-/
  Junction.smooth_pin hs hl (m := s.direct) hp (fun _ => ⟨hq, hc, hn⟩) hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
