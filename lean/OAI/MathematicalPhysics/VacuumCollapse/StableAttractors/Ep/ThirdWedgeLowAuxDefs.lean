module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# Auxiliary (constraint wave) slow estimates

EAux. On drum100 wedge: station exact solver with StepEnv.
At a nearby aligned host: estimates for Neumann transfer (the
iteration itself can be fused into the ribbon iteration).

On drum95 in lab: periodic uniqueness modulo negligible,
requiring global extension of the nearby metric at low regularity
only.

Proved in `LowAux`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Wedge ER Cyl

@[expose] public section

namespace Draft
variable [Epoch] [Cur] (x : Draft)

/-- Constraint in current chart. -/
def con := (station.law .inner).C x.lab ∘ x.chart

/-- Constraint wave operator on inputs given in current chart. -/
def testC (h : VecF) : VecF :=
  (station.law .inner).cF x.lab (h ∘ x.back) ∘ x.chart

/-- Wedge image in lab. -/
def bay (a : ℝ) := x.chart '' (drum a).wedge

end Draft

/-- Room for transfer. -/
structure Spool.AuxAt [Epoch] (S : Spool) (x : ℋ Draft) : Prop where
  ok : S.Ok
  aligned : Ev x.Aligned
  periodic : Ev x.Periodic
  small : S.Small (fun _ ↦ H.val ^ (-0.60 : ℝ)) (x - still)

/-- Low-order estimates for auxiliary constraint wave. -/
structure LowAux [Epoch] : Prop where
  /-- Right inverse in still coordinates; analogous to metric inversion. -/
  station_solve {S : Spool} {w : ℋ (ℝ → ℝ)} {f : ℋ VecF} :
    S.Ok → K.g.StepEnv w → S.AuxForce w f →
    ∃ h : ℋ VecF,
      S.Aux (fun t ↦ H.val ^ (0.0001 : ℝ) * w t) h ∧
      Ev (Set.EqOn (still.testC h) f (drum 100).wedge) ∧
      Ev (Periodic f Δ → Periodic h Δ)
  /-- Starting constraint bound (before using its wave equation). -/
  initial {S : Spool} {x : ℋ Draft} :
    S.AuxAt x → S.Aux (fun _ ↦ H.val ^ (0.0001 : ℝ)) x.con ∧ Ev (Periodic x.con Δ)
  /-- Small cost to change operators at fixed aligned coordinates. -/
  transfer {S : Spool} {x : ℋ Draft} {w : ℋ (ℝ → ℝ)} {h : ℋ VecF} :
    S.AuxAt x → K.g.StepEnv w → S.Aux w h →
    S.AuxForce (fun t ↦ H.val ^ (-0.5 : ℝ) * w t) (x.testC h - still.testC h) ∧
    Ev (Periodic h Δ → Periodic (x.testC h - still.testC h) Δ)
  /-- In lab: periodic uniqueness modulo negligible terms on `bay`,
  for a periodic extension of the metric close on the tube. -/
  unique {S : Spool} {x : ℋ Draft} {g : ℋ TenF} {h : ℋ VecF} :
    S.AuxAt x →
    Ev (Periodic g Δ ∧ Set.EqOn g x.lab (x.bay 95)) →
    (∀ y : ℋ (X 4), Ev (y ∈ tube 1) →
      K.g.Sym 500 (g - station.g .inner) y 1 (H.val ^ (-0.55 : ℝ))) →
    Ev (Periodic h Δ ∧ COn 300 h (x.bay 95)) →
    (∀ y : ℋ (X 4), Ev (y ∈ x.bay 95) →
      ∀ b : ℝ, K.g.Sym 300 ((station.law .inner).cF g h) y 1 (K.val ^ b)) →
    ∀ y : ℋ (X 4), Ev (y ∈ x.bay 95) → K.Negl (h y)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
