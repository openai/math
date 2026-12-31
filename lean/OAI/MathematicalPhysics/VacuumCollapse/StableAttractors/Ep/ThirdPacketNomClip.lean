module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketSplice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts

/-!
# Raw nominal estimates

See EClip, EResolver and ECouple. `NomClip` gives the properties of
the base metric with pulses spliced in. `forcing` means the
total forecast slot acceleration, before Deck comparison (it will
be the `flare` of `Burst.Spark`). Among the properties is a deep
structure criterion `Shade`, for use also on variations (EDrop).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge Fourth.Drop

variable [Epoch]

/-- Level 95 wedge, raw tuned chart. -/
def spliceV : View K (X 4) :=
  View.of K {x | chartInv x ∈ (drum 95).wedge}

/-- Agrees lower with regular extension; comoving tail is slow in time
at great depth. Eulerian fields; tests in the aligned chart. -/
structure Shade (charge : ℝ) (f B : ℋ TenF) : Prop where
  regular (x : ℋ (X 4)) : Ev (x ∈ Spool.plain.slow.zone) →
    K.g.Sym ⊤ (B ∘ chart) x (fun _ => K.val ^ Region.interior.soft) (K.val ^ charge)
  under : Ev (∀ x ∈ Spool.plain.slow.under, f (chart x) = B (chart x))
  inner : Ev (∀ x : X 4, Splice.size x ≤ K.val ^ (-1.1*p) → f (chart x) = B (chart x))
  deep (x : ℋ (X 4)) :
    Ev (x ∈ Spool.plain.slow.zone ∩ (drum 95).wedge) →
    Ev (-0.7 * rimWidth * (drum 95).ρ x ≤ (drum 95).v x) →
    Ev (K.val ^ (-1.4*p) ≤ (drum 95).ρ x ∧ (drum 95).ρ x ≤ H.val ^ (-Tip.L')) →
    K.g.Sym ⊤ ((f - B) ∘ chart ∘ (drum 95).boxMap x)
      ((drum 95).boxPt x) Tip.cap (K.val ^ charge * (drum 95).ρ x ^ ((root : ℝ) - 100))

/-- Properties of the base clip. -/
structure NomClip (g forcing : ℋ TenF) : Prop where
  shade : Shade 0 g (gPartOn tuned)
  band : spliceV.Band (root+500) (2*p) 0.00001 g
  better : spliceV.Band (root-120) (2*p) (a * Epoch.big 47_060_000) g
  low : spliceV.Low (root/6) (-300*theta) (g - gU)
  error : spliceV.Band (root+500) (2*p) (-300*theta) ((station.law .inner).F g - forcing)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
