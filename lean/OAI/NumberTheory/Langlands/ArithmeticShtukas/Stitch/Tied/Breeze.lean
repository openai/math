module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Tied
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.SquareMiss

/-!
# Wind and routing of a tied cable
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch


open DG _root_.CategoryTheory LatticeModifications Sweep Replay ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable [Probe.PricingAPI]
  {G : Sweep.Grid} {n : ℕ} {X Y : Inn} {U V : RatSlot}
  {s : Sonar G.d X.dial} {t : Sonar G.d Y.dial}
  {x : Foot G U X.slot} {y : Foot G V Y.slot}
  {c : Cable G.d X.dial Y.dial}
  {E : Edge G X.slot Y.slot n} {a : Bow X.slot.Act}
  {f : X.dial.C ⟶ X.dial.C} {g : Y.dial.C ⟶ Y.dial.C}
  {D : Edge G U V n} {b : Bow U.Act}

namespace Tied

variable (tie : Tied (G := G) (X := X) (Y := Y) c E a f g)

include tie

omit [Probe.PricingAPI] in
lemma routed (left : X.TruePrice) :
    Cable.Routed (X := X.toBerth) (Y := Y.toBerth) c a.β := by
  intro p v
  change miss (X.slot.P I) p (a.β.app v) = _
  rw [← miss_display (left I), (tie.box v).missed, miss_shows (tie.source I)]

variable {r : Rigging} {ξ : ℝ}

lemma edge_wind (taut : c.Taut t r X.home ξ)
    (left : X.TruePrice) (right : Y.TruePrice) :
    Wind r.meter c.a 0 E.S := by
  intro z δ sm v
  refine Drift.pull (left z) (right z) ?_
  obtain ⟨_, j, _⟩ := tie.badge v
  have wind : r.meter.Clutches X.dial Y.dial
      (fun u => g.obj (c.shuttle u)) c.a 0 1 :=
    taut.motion.dress tie.dest (fun _ => ⟨.refl _⟩)
  exact (wind z δ sm (X.enter.obj v)).iso (.refl _) j.symm

lemma box_wind (taut : c.Taut t r X.home ξ)
    (left : X.TruePrice) :
    Wind r.meter c.a c.offset a.T := by
  intro z δ sm v
  refine Drift.pull (left z) (left z) ?_
  obtain ⟨_, j, _⟩ := tie.box v
  have wind : r.meter.Clutches X.dial X.dial
      (fun u => f.obj (c.U.obj u)) c.a c.offset 1 :=
    taut.steady.dress tie.source (fun _ => ⟨.refl _⟩)
  exact (wind z δ sm (X.enter.obj v)).iso (.refl _) j.symm

end Tied

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
