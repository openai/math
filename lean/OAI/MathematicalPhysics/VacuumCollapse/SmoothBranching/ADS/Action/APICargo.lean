module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APITail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISpine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Action data

The tapered field fits the action framework. See ADS ysetup for the
construction, in particular the untapered equation away from the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years Micro RM Set
open scoped FastInstances FastInstances.Normed ContDiff

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet]
  [Stage] [RawKit] [Kit] [Strip.Seed] [Vessel] [Cargo]

section
variable [Voyage] [Shot] [Span]

/-- Properties of the reversal fields `rawV rawF` on the given trajectory. -/
class CargoOn : Prop where
  v_eq : Ev (rawV = tailData actual)
  f_eq : Ev (rawF = tailForce actual)
  v_wall : Ev (reflectState .wall rawV = rawV)
  v_bar : Ev (cbar rawV = rawV)
  f_wall : Ev (reflectState .wall rawF = rawF)
  f_bar : Ev (cbar rawF = rawF)

  /-- Representation as the tapered state. -/
  rep : Ev (CRep rawV (Pack.enc Pack.state ∘ tailState actual))
  /-- Values before the terminal taper. -/
  physical : Ev (EqOn (tailState actual) (doubleState phV)
    (Slab (Icc (-L) (tT + 1.4 * L))))
  strip : Ev (EqOn (tailState actual) (doubleState (paper (Strip.seed control)))
    (Slab (Icc (-L) (Strip.time 4))))

  taper : Ev (Cm ESU ∞ (tailPert actual) ∧ Per (tailPert actual))
  jets (l : List (Fin 4)) (hl : l.length ≤ D - 8) (p : Hy ESU) (hp : Ev (0 ≤ S3.z p.2)) :
    ‖Ederivs l (tailPert actual) p‖ ≲[coarse] 1
  phase : Ev (CRep (projectPhase rawV) (tailValues actual))
  pointwise : Ev (∀ p,
    ‖tailValues actual p‖ ≤ N ^ (-0.9 * kap) * P p.1 ∧
    ∀ i, ‖tailValues actual p (.inl i)‖ ≤ N ^ (-0.9 * kap))

  v : Motif D rawV
  wide (i : HPane) :
    MotifOver D faint (mu (mark i) * P (mark i) ^ (D + 110)) (Wide i rawV)
  moot {i : HPane} (hi : Ev (mark i ∉ history)) : Moot (Wide i rawV)

  f : Motif 8 rawF
  /-- Variation vanishes against every L² test. -/
  var : Ev (∀ w, Fits 1 w → rawVar rawF rawV w = 0)
  /-- Away from the terminal taper, the force agrees locally with the clipped defect. -/
  tile_eq : Ev (∀ i : Pane, mark i ∉ Icc (tT + 1.4 * L) (tT + 1.7 * L) →
    tile i rawF = tile i (clipError (trailError actual)))
  clip : OBall coarse (temp ((D : ℝ) + 2)) (clipError (trailError actual)) 1
  /-- At significant windows this force agrees, modulo negligible error, with the input. -/
  agree {i : HPane} (hi : 1 ≲[coarse] W (mark i)) : Agree rawF incoming i

end

/-- Contract for data and estimates, under the classical bootstrap. -/
class CargoOK : Prop where
  holds [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Primed] : CargoOn

attribute [instance] CargoOK.holds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
