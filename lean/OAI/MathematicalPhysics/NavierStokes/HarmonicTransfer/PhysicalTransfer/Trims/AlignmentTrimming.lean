module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.OneHarmonicField

/-!
# Alignment trim kit

Chosen with nominal data. This supplies two command windows,
one at placement and one at registration. It also supplies
the recoding of the return function diagnostic to actuator
settings. For the effect on the diagnosis itself see
`Passage` and `Law.traverse`.

Time windows in terms of the original CW schedule. In particular,
in the later-issue solution, the registration trim will fall
**before** slot start.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.PhysicalTransfer.Trims

open Analysis.AsymptoticField Set Metric TwoRegionControl Program Return Transfer
open Real (exp)
open scoped FastCol FastVJet

variable [Scale] [p : Params]

/-!
## Exact alignment in the original frames

After choosing a commission using trims and solving the Col problem.
We haven't moved the issue time yet. Through both trims we have good
trajectory charts, and the resulting inverse return is **exactly**
the desired diagonal, in a neighborhood of zero.
-/

def goal (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![Rc⁻¹ * x 0, Rc⁻¹ * x 1, (Rc ^ 2 / Nscl ^ 3) * x 2]

abbrev labels : Set AsymptoticVector3 := closedBall 0 (fee 330)⁻¹

lemma open_labels : IsOpen labels :=
  IsUltrametricDist.isOpen_closedBall _ (inv_ne_zero (Real.exp_pos _).ne')

structure Passage (v w : Wind) (c : Chart) : Prop where
  parent : Rides (Icc tPlace 1) labels (fee 316) v c.parent
  child : Rides (Icc 0 0.021) labels (fee 316) w c.child
  parent_loc : ∀ s ∈ Icc tPlace 1, ∀ x ∈ labels, ‖c.parent s x‖ ≤ ‖rSide‖
  child_loc : ∀ s ∈ Icc 0 0.021, ∀ x ∈ labels, ‖c.child s x‖ ≤ ‖rSide‖
  issue : ∀ x ∈ labels, c.parent 1 x = Nscl⁻¹ • c.child 0 x
  arrival : ∀ x ∈ labels, c.child 0.021 x = rSide • x
  inverse : ∀ x ∈ labels, toSide (c.parent tPlace x) = goal x

class Aligned [Capacity] [Slot.Stress] [Event] : Prop where
  passage : ∃ c, Passage (combo + regular) regular c

/-! ## Kit -/

variable [Capacity]

class TrimOperators where
  recode : ReturnData → Anchor
  place : Wind → Anchor → Wave degree
  enter : Wind → Anchor → Wave degree

structure Trim (l r : 𝓡) (f : Wind → Anchor → Wave degree) : Prop where
  active {b a} : Breeze b → a ∈ anchorBox → Active l r (f b a) (e 140)
  lip {b b' a a' δ} : Breeze b → Breeze b' → a ∈ anchorBox → a' ∈ anchorBox →
    BreezeDist b b' δ → ‖a - a'‖ ≤ δ →
    ∀ t, ‖f b a t - f b' a' t‖ ≤ e 140 * δ

variable [TrimOperators]

class Law [Nominal] : Prop where
  recodes : Recodes TrimOperators.recode Nominal.shore
  place : Trim tPlace tBack TrimOperators.place
  enter : Trim tEnter tUnpack TrimOperators.enter
  near {b a} : Breeze b → a ∈ anchorBox →
    ∀ t, ‖TrimOperators.place b a t - TrimOperators.place 0 0 t‖ ≤ exp (-1e38)
  suppress {b a} : Breeze b → a ∈ anchorBox →
    ∀ t x, ‖x‖ ≤ scalePowerNorm (0.75 * Ex.ap) → JetBound (closedBall 0 (e 140)⁻¹)
      (fun s => VJet.ceval (TrimOperators.place b a s) (Rc⁻¹ • x)) t (exp (-p.B 1030))
  /-- Given the old diagnosis and trimmed velocity fields (in the regions
  of interest), with consistent recoding, get an aligned passage. -/
  traverse {v w c b a} :
    Diagnoses (fee 266) Nominal.shore v w c →
    Breeze b → a ∈ anchorBox → TrimOperators.recode c.inverse = a →
    (∀ t ∈ Icc tPlace tBack, EqOn (v t) (blown (TrimOperators.place b a) b t) (toSide ⁻¹' swBall)) →
    EqOn w (command (TrimOperators.enter b a)) (Icc tEnter 0.021) →
    ∃ d, Passage v w d

/-- The commission includes the requested trims. -/
class Filled [Commission] : Prop where
  recode : Commission.rule.recode = TrimOperators.recode
  place {b a} : Breeze b → a ∈ anchorBox →
    EqOn (Commission.rule.respond b a) (TrimOperators.place b a) (Icc tPlace tBack)
  /-- Allowing us to continue the stationary portion. -/
  enter {b a} : Breeze b → a ∈ anchorBox →
    EqOn (Commission.rule.respond b a) (TrimOperators.enter b a) (Icc tEnter 0.021)

end HarmonicTransfer.PhysicalTransfer.Trims

end

end OAI.MathematicalPhysics.NavierStokes
