module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Display
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Shell
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery
public import OAI.Analysis.AsymptoticField.Flow.Chart
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Vector

/-!
# Stages of the exterior comparison

Intermediate claims (in Col) between proofs of cage estimates;
also some flow tools for smooth slabs.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Cage

open Analysis.AsymptoticField Set HarmonicTransfer Guard Transfer BufferedCylinder Material
open ReferenceMotion
open scoped FastCol

/-!
## Through the old motion

Through legacy, the old b velocity derives from the vorticity
in the hearth. We need its motion in the room d seal. We also
use Lipschitz control of the **whole** old velocity just on the
hearth, as a bridge in comparing the b velocities.
-/

section
open Day

variable [Scale] [Params] [Capacity] [Event] [Day] [Hall] [Farm] [Plate]

/-- Old velocity (on the patch). -/
abbrev old := Guard.baseBody + Event.ambient

abbrev oldVort (t) := (Event.body t).ω

/-- II legacy transferred onto the yard. -/
class Legacy : Prop where
  support {t} : t ∈ legacy → Function.support (oldVort t) ⊆ hearth t
  smooth {t} : t ∈ legacy →
    Regular (oldVort t) ∧ Regular (Guard.baseBody t)
  safe {t x} : t ∈ legacy → x ∈ hearth t → ‖x‖ ≤ 1 ∧ Guard.Unoccluded t x
  ride {x} : x ∈ yard 8 →
    (⟨Plate.parcel x, fun t => MovingDomain.dot (Plate.y 0)
      (t, x)⟩ : CCurve AsymptoticVector3).Tracks legacy 0 old
  buffer {t x y} : t ∈ legacy → x ∈ hearth t → ‖y - x‖ ≤ moat t → y ∈ hearth t
  lip {t x y} : t ∈ legacy → x ∈ hearth t → y ∈ hearth t →
    ‖old t x - old t y‖ ≤ Guard.large 296 * ‖x - y‖
  moat_pos (t) : 0 < moat t
  moat_small (t) : moat t ≤ 1

end

/-!
## Two scales of exterior self estimates

Through onset, self speed is truly minute; later (until parking)
it still fits the winding budget. After parking we only have a
global coarse bound. We record these prices for the reference
motion of II and its slot exterior model.
-/

section
open Day

variable [Scale] [Params] [Capacity] [Nominal] [Event] [Slot.Stress] [Day] [Hall]

/-- Legacy velocity prices with the stress comparison. -/
class Ledger : Prop where
  dark {t} : t ≤ launch → source t = 0
  faint {t x} : t ∈ Icc launch onset → 1 < ‖x‖ →
    VGap source 0 (Guard.micro 296) t x
  compare {t x} : t ∈ late → (park ≤ t ∨ 1 < ‖x‖) →
    VGap Guard.baseBody source (Guard.micro 296) t x
  bound {t} : t ∈ late → ∀ x, VGap Guard.baseBody 0 (Guard.large 273) t x
  small {t} : t ∈ Icc onset park → ∀ x, VGap Guard.baseBody 0 (Guard.micro 240) t x

end

/-!
## The canopy in the main chamber

* The nominal ambient looks like the ambient in the Guard velocity,
  on the region in which this comparison is possible.
* Through parking it looks like the actual commands.

The other comparison is on the whole hearth. Small oscillation
there, not only small discrepancy, will be helpful in pushing the
comparison out to the exterior flow.
-/

section
open Day NominalLaunch

variable [Scale] [Params] [Cloud] [Day] [Capacity] [Event]

abbrev command [Main] [Signal] (t) := VJet.ceval (ideal t)

/-- Guard canopy and command approximation. -/
class Arch [Guard.Rooms] [Main] [Signal] [Guard.Keel] [Nominal] [Slot.Stress] : Prop where
  roof {t x} : t ∈ Guard.dSpan → 0 < Guard.Rooms.d t x →
    (Guard.Rooms.d t x < 1 ∨ park ≤ t) →
    RegularAt (source t) x ∧ RegularAt ((Guard.Keel.v - source) t) x ∧
      VGap Cloud.H (Guard.Keel.v - source) (Guard.micro 299) t x
  low {t x} : t ∈ Icc Guard.dStart park → 0 < Guard.Rooms.d t x →
    ‖x‖ ≤ ‖Guard.dRad‖ ∧ RegularAt (command t) x ∧ VGap Cloud.H command (Guard.micro 299) t x

/-- Small oscillation on the patch, not necessarily the whole canopy. -/
class Ripple [Plate] [Farm] : Prop where
  bound {t x} : t ∈ legacy → x ∈ hearth t →
    ‖(Cloud.H - Event.ambient) t x‖ ≤ Guard.micro 299
  lip {t x y} : t ∈ legacy → x ∈ hearth t → y ∈ hearth t →
    ‖(Cloud.H - Event.ambient) t x - (Cloud.H - Event.ambient) t y‖ ≤
      Guard.micro 299 * ‖x - y‖

end

/-!
## Hearth contact

The hearth, by the new labels, is a tube of trajectories.
Those that hit are stable throughout. Moreover pointwise velocity
there is close to the reference motion.
-/

section
open MovingDomain ChamberPackets

variable [Scale] [Params] [Capacity] [Event] [Day] [Hall]
  [Farm] [Plate] [Sites] [Cloud] [Basin] [ReelClock]

/-- Contact estimate and trajectory classification. -/
class Contact : Prop where
  close {t x} : t ∈ late → x ∈ hearth t →
    ‖u t x - old t x‖ ≤ Guard.micro 303 * moat t
  hit {a b y t} : uIcc a b ⊆ late → CTraj u y (uIcc a b) →
    t ∈ uIcc a b → y t ∈ hearth t →
      LinStable (clin u y) a b (Guard.large 876.5) ∧
      ∃ x ∈ yard 8, ∀ s ∈ uIcc a b,
        jacobianWithin univ (u s) (y s) = strainY Sites.Y (s, x)

end

/-!
## Velocity comparisons in zones

Away: throughout Deep or, later, off hearth.
Coast: shoulder where the mask value must be preserved.
-/

section
open Day ChamberPackets NominalLaunch

variable [Scale] [Params] [Day] [Hall] [Farm] [Plate] [ReelClock] [Guard.Rooms] [Cloud] [Basin]

def Away (t : 𝓡) (x : AsymptoticVector3) : Prop := t ≤ onset ∨ x ∉ hearth t

def Coast (t : 𝓡) (x : AsymptoticVector3) : Prop := 0 < Guard.Rooms.d t x ∧ Guard.Rooms.d t x ≤ 0.999

/-- Near Guard on the seal shoulder; also in the outer zone `Away`
(after parking); through parking near command instead. -/
class Passages [Guard.Keel] [Main] [Signal] : Prop where
  early {t x} : t ∈ early → Coast t x →
    VGap Cloud.H Guard.Keel.v Guard.toll t x
  post {t x} : t ∈ ReelClock.span → Coast t x →
    VGap u Guard.Keel.v Guard.toll t x
  locked {t x} : t ∈ ReelClock.span → Away t x → 0 < Guard.Rooms.d t x → t ≤ park →
    ‖x‖ ≤ ‖Guard.dRad‖ ∧ VGap u command (Guard.micro 240) t x
  later {t x} : t ∈ ReelClock.span → Away t x → 0 < Guard.Rooms.d t x → park ≤ t →
    VGap u Guard.Keel.v Guard.toll t x

end

end PressureFeedback.Cage

/-! ## Smooth slabs for flow arguments -/

namespace PressureFeedback

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale] {I : Set 𝓡}

namespace RankOneShear.Smooth

lemma cnidiff {v : Field3} (h : Smooth I v) : CNIDiff v I univ :=
  RegOn.toNIDiff h.joint isOpen_univ

lemma slab {v : Field3} {a b : 𝓡} (h : Smooth (Icc a b) v) (hab : a ≤ b) :
    ∃ l r, Icc a b ⊆ Ioo l r ∧ RegularOn (Function.uncurry v) (Ioo l r ×ˢ univ) := by
  obtain ⟨O, o, s, h⟩ := h
  obtain ⟨l, r, hl, hr, sub⟩ := widen_Icc o hab s
  exact ⟨l, r, Icc_subset_Ioo hl hr, h.mono (prod_mono sub .rfl)⟩

end RankOneShear.Smooth
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
