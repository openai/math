module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.ABI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet

/-!
# Playback supplies

PRS III.E, IV.C. Local singular subtractions and long phase readings,
for use in the chamber feedback problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open Set Replay Stab.Laser Stab.Port.Control Ultra
open scoped ContDiff FastInstances

/-- Local contribution of one emitting node. For an outgoing source
the singular subtraction `p` leaves a smooth source `g`. Reading the
tapered response to this one flash is then the kernel reading, exactly.
On the self edge it includes the short reading of the pole.
-/
structure Fragment (F : Form) (i : UnitID) (Z : Desk → ℝ) (p g : Wave) : Prop where
  watch : Signal.Watch 0 g
  outside (x) : x ∉ F.way.hole i → g x = F.way.emission i Z x
  «local» (ξ) : Polar.punct (15 * Way.L) ξ →
    let x := F.way.chart i ξ
    g x + Shard.act F.P p x = F.way.emission i Z x
  read {u : Wave} : Signal.Watch 0 u → Shard.act F.P u = g →
    ∀ {j}, F.way.has j → F.side = j.origin →
    ∀ {r K reflex},
      Signal.Sends (F.way.met F.side) F.P (F.way.node i) (F.way.node j) reflex
        (fun t => F.taper i t ^ 2) r K →
      duty (F.r i) (F.r i) ⊆ Metric.ball 0 r →
      ∀ l ∈ F.way.labels j, l ∈ Metric.ball 0 r →
      F.way.long j (fun x => F.taper i (x 0) ^ 2 • u x) l +
        (if i = j then F.way.short i p l else 0) =
        ∫ s in (if reflex then Iio l.1 else univ), ∫ p, K (l, s, p) * Z (s, p)

/-- Packet supply, including bounds through twice the required age. -/
structure Frag (Ω : Scale) (F : Hy Form) (i : Hy UnitID)
    (Z : Hy (Desk → ℝ)) (p g : Hy Wave) : Prop where
  fragment : Ev (Fragment F i Z p g)
  pole : Way.Pole F.way i Ω.sub p
  jets (n : ℕ) (x : Hy (V 4)) :
    Ev (i.age (x 0) ≤ 2 * Cyl.shift (F.wait i)) → jnorm n g x ≲[Ω.sub] 1

/-- Masked long reading; global smooth profile for smooth inputs. -/
def masked (W : Way) (i : UnitID) (u : Wave) : Desk → ℝ := fun l =>
  Real.smoothTransition (2 - W.size i l) * W.long i u l

/-- Supplies for this playback problem. -/
structure Arsenal (Ω : Scale) (F : Hy Form) : Prop where
  edible : Ev (∀ i, F.way.has i → ∀ l ∈ F.way.labels i, ∀ u : Wave, Continuous u →
    F.way.Edible i u l (F.way.kick i.origin i) (F.way.clock i l.1))
  duty : Ev (∀ i, F.way.has i → F.side = i.origin →
    ∀ l ∈ duty (F.r i) (F.r i), F.way.size i l < 1)
  mask (i : Hy UnitID) (u : Hy Wave) : Ev (i ∈ F.fund) → Ev (ContDiff ℝ ∞ u) →
    (∀ n (x : Hy (V 4)), Ev (x 0 ≤ F.d) → jnorm n u x ≲[Ω.sub] 1) →
    Tame Ω.sub (masked F.way i u)
  splinter : ∃ p g : Hy (UnitID → (Desk → ℝ) → Wave),
    ∀ (i : Hy UnitID) (Z : Hy (Desk → ℝ)), Ev (i ∈ F.fund) →
    Emits Ω.sub (F.r i) (F.r i) Z → Frag Ω F i Z (p i Z) (g i Z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Payload
