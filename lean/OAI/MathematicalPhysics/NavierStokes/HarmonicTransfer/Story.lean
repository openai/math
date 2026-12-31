module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Garden
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Page
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Late
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar

/-!
# Through a day

On the assembled solution, first obtain a `Story`: stable seed
trajectories and coarse Eulerian budgets. Then, if given an anchor
chart at parking, obtain a `Farm`: straight material labels for the
whole day.

We charge high rates, suitable even before parking, to traverse the
entire day. We get a second budget with much better prices (independent
of depth), starting at parking (including a little before). The
straight-label markings, made at parking, are cheap. The whole-day
motion of these labels too is cheap on that suffix — this crucially
lets us obtain precise stage-dependent bounds via separate schedules
for the earlier parts.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Function
open JoinedLayer Material BufferedCylinder Day

variable [Scale]

namespace JoinedLayer

variable [p : Params] [Page]

export Slot (spanWidth spanWidth_pos spanWidth_le)

/-- The bills for the Eulerian fields, including the incident on seeds. -/
structure Writeup (A : ℝ) (s : 𝓡) : Prop
    extends Statements A (spanWidth s) Page.layer.base Page.layer.omega1 Page.layer.b1 s where
  ambient : ∀ x, Page.layer.Seed s x →
    Bill A (spanWidth s) (uncurry Page.v) s x

/-- Budget on a part of the day. A: cost for carrying. B: billing rate.
We keep B fixed when combining successive parts. -/
structure Chronicle (A B : ℝ) (I : Set 𝓡) : Prop where
  large : 1 ≤ A
  openI : IsOpen I
  ord : I.OrdConnected
  sub : I ⊆ Page.day
  carries : Page.layer.Carries A Page.v I
  write : ∀ s ∈ I, Writeup (B ^ 30) s

abbrev lateRate := Real.exp (p.B 265)
abbrev dayRate := Real.exp (p.B 902)

variable [Day]

def lateDay : Set 𝓡 :=
  Page.day ∩ {s | park ≤ s ∨ ‖s - park‖ < Slot.tiny}

class Story : Prop where
  full : Chronicle dayRate dayRate Page.day
  late : Chronicle lateRate lateRate lateDay
  passage : Page.layer.Passage Page.v Page.day
  parked : park ∈ lateDay
  last : Slot.last ∈ lateDay
  duration : ∀ s ∈ Page.day, ∀ t ∈ Page.day, ‖t - s‖ ≤ 1
  bounds : ∀ s ∈ Page.day, ∀ x, Page.layer.Seed s x → ‖x‖ ≤ 1

/-- Cheap rates on a closed interval starting before parking. -/
theorem Story.cirrus [Story] : ∃ p₀ < park, Icc p₀ Slot.last ⊆ lateDay := by
  obtain ⟨p₀, h₀, l⟩ := (frequently_lt_nhds park).and_eventually
    (late.openI.eventually_mem parked) |>.exists
  exact ⟨_, h₀, late.ord.out l Story.last⟩

end JoinedLayer

namespace Material

open Slot in
/-- Coarse incident bill (A17), on the unit ball with clearance. -/
class Air [p : Params] [Page] : Prop where
  bill : ∀ s ∈ Page.day, ∀ x : AsymptoticVector3, ‖x‖ ≤ 1 →
    (1 ≤ s → ‖Nscl‖⁻¹ < ‖x - center s‖) →
    Bill (Real.exp (p.B 265)) (spanWidth s) (uncurry Page.v) s x

/-- Anchor chart. -/
class Ground where
  S : Set AsymptoticVector3
  Y₀ : AsymptoticVector3 → AsymptoticVector3

/-- The recovered bands, straight-label torus chart and motion. -/
class Farm where
  garden : Garden
  thread : Thread
  chart : AsymptoticVector3 → AsymptoticVector3
  Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3

variable [p : Params] [Day] [Page]

class GroundLaw [Ground] : Prop where
  straight : Straight (Real.exp (p.B 270)) Ground.S Ground.Y₀
    (Page.layer.base park)

abbrev fieldCost : ℝ := Real.exp (p.B 280)

/-- Allowance used elsewhere; includes a large power of remaining depth. -/
abbrev roadCost (i : ℕ) : ℝ := fieldCost * (Day.rest i) ^ 10000000

variable [Farm]

open Farm

structure Settled (A : ℝ) (s : 𝓡) : Prop
    extends Statements A (spanWidth s) Page.layer.base Page.layer.omega1 Page.layer.b1 s where
  ambient : ∀ x ∈ garden.band 9,
    Bill A (spanWidth s) (uncurry Page.v) s (Farm.Y (s, x))
  motion : ∀ x ∈ garden.band 9, Bill A (spanWidth s) Farm.Y s x

variable [Ground]

class FarmLaw : Prop where
  bands : GardenLaw fieldCost garden
  layout : Layout fieldCost garden thread chart
  motion : Motion garden Page.day Page.layer Page.v Farm.Y
  anchor : ∀ x ∈ garden.band 9, x ∈ Ground.S ∧ Farm.Y (park, x) = Ground.Y₀ x
  late : ∀ s ∈ lateDay, Settled fieldCost s

theorem FarmLaw.painted [FarmLaw] (s) (hs : s ∈ Page.day) :
    ∀ x ∈ garden.band 9, (Page.layer.base s).W (Farm.Y (s, x)) ≠ 0 :=
  (FarmLaw.motion.slice s hs).live

end Material
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
