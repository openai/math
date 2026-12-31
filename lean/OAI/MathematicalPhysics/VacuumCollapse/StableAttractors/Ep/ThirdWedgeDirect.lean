module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeForward
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeWeft -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SkeinRoom.ThirdWedgeInstallation

-- internal

/-!
# The forward estimate
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- ESlow.4 mapping estimates and station facts. See `Forward`
(and there `Spool.Direct` for the main estimate).

Proof: `Weft` for assembly; the 100 ppm reserve in plot perturbations
is enough for sharp estimates. -/
theorem slowForward : Usually Forward := /-impl-/
  SkeinRoom.Setup.usually.mono fun _ ↦ SkeinRoom.forward

open ER

/-- Further station estimates useful for the packet argument. -/
theorem stationSlotsHigh : Usually (∀ t : ℋ ℝ, K.g.Sym ⊤ station.slots t 1 1) := /-impl-/
  SkeinRoom.Setup.usually.mono fun h ↦ h.clear.slots

theorem stationData : Usually (∀ x : ℋ (X 4), Ev (x ∈ Cyl.tube 1) →
    ordinary.Sym ⊤ (station.law .inner).base.data x 1 1) := /-impl-/
  SkeinRoom.Setup.usually.mono fun _ _ hx ↦ SkeinRoom.data_low hx

/-- Extra estimate for later use in the packet argument:
frozen linear term on the non-cusp part of the tail, estimated
in the same boxes as for the acceleration. Everything after trim,
linearizing at the host's regular witness (itself the witness also
for the remainder), using the base law (no feedback). -/
structure LinCTail [Epoch] : Prop where
  est {S : Spool} {n : ℕ} {pc : ℋ (ℝ → X n)} {p : ℋ (X n)}
      {x : ℋ (X n → Draft)} {B : ℋ (X n → TenF)} (y : ℋ (X 4)) :
    S.Ok → S.Plot pc p x B → Ev (y ∈ S.slow.active ∩ S.slow.punct) →
    K.g.Sym ⊤
      (fun z : X n × X 4 ↦
        let d := (x z.1).trim
        let b := (x z.1).trimPart (B z.1)
        (station.law .inner).base.linF (b ∘ d.back) ((d.rem - b) ∘ d.back)
          (d.chart (S.slow.boxMap y z.2)))
      (p, S.slow.boxPt y)
      (Sum.elim (pc (y 0)) (S.slow.cap y))
      (S.slow.ρ y ^ (nTail - 1))

/-- This term was needed at deep spots to estimate the acceleration;
across the rest of the box tests we can get by with more elementary
estimates. As above, the reserve lets us have the result with no loss. -/
theorem slowLinCTail : Usually LinCTail := /-impl-/
  SkeinRoom.Setup.usually.mono fun _ ↦ {
    est := fun {S n pc p x B} _ hs h hy ↦
      have h' : (SkeinRoom.Swatch.mk (S := S) n pc p x B).Body 100 := .of_plot hs h
      h'.lin hy }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
