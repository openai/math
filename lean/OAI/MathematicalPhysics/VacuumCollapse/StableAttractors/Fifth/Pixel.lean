module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenAim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Polar

/-!
# Unit signed atom pairs

Profile for computing one term of the spot program, before screening
and payload superposition. One atom on each beam; four carrier
slots (`Canon.Slot`: beam × fast-bit). Signs on fast slots:
positive on B and chosen sign on A. Bias slots get opposite signs.
The contribution of this `Pixel` uses the interaction of these
four slots; the conjugate contribution and other choice of A signs
handled separately.

Signed amplitude convention for slots, positive for atoms:
`Pixel.payload`, `Pixel.atom`, `Pixel.illuminate`.
This is the input format for Incident.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

@[expose] public section
noncomputable section

open Canon
open Ep (K)

structure Pixel where
  /-- Spot geometry (`atoms` field ignored in generating `spot`). -/
  base : Spot
  /-- Charge sign of A fast slot (true = positive). -/
  sign : Bool
  /-- Profile frequencies for atom demodulation,
  positive slot convention. -/
  ω : Bool → ℝ
  /-- Frequency normalization. -/
  L : ℝ
  /-- Fast modulation phase (times L gives physical phase),
  signed slot convention. -/
  beta : Bool → X 3 → ℝ
  /-- Fast modulation coefficient, signed slot convention. -/
  amp : Bool → Glyph

namespace Pixel

variable [Epoch]

section
variable [Cur]

def positive (m : Pixel) : Bool → Bool
  | false => m.sign
  | true => true

def polar (m : Pixel) : Polar where
  eye i := Ep.sight (m.base.loom.beam i)
  positive := m.positive
  L := m.L
  beta := m.beta

/-- Slot payload (without modulation). -/
def payload (m : Pixel) : Payload :=
  fun i => if i.2 then m.amp i.1 else Ep.bias m.base i.1

def atom (m : Pixel) (i : Bool) : FlashAtom where
  ω := m.ω i
  p := turn (m.positive i) (m.polar.program m.payload (i, true))

def spot (m : Pixel) : Spot :=
  { m.base with atoms := fun i => {m.atom i} }

theorem illuminate (m : Pixel) (i : Slot) :
    Ep.illuminate m.spot i.1 i.2 =
      turn (m.polar.pos i) (m.polar.program m.payload i) := by
  rcases i with ⟨i, _ | _⟩
  · have hc : star (Ep.bias m.base i) = Ep.bias m.base i := by
      ext1 y
      exact Complex.conj_ofReal _
    change Ep.bias m.base i = turn _ (Ep.bias m.base i)
    rw [turn, hc, ite_self]
  · simp [Ep.illuminate, Spot.glyph, spot, atom, Polar.pos, polar]

/-- Difference between modulation and the linear phase used for
coarse demodulation. -/
def offset (m : Pixel) (c : Tint) (i : Bool) (x : X 4) : ℝ :=
  m.polar.modPhase i x -
    (if m.positive i then (1 : ℝ) else -1) *
      (m.atom i).phase c (m.base.fastDir i) ((m.polar.eye i).Y x)

end

structure Valid (m : ℋ Pixel) (c : Tint) : Prop where
  ok : Polar.Ok c.x c.h (Ep.nom c.sender) m.polar
  ready : Spot.Ready c m.spot
  cost (i : Bool) (y : ℋ (X 3)) : K.Sym c.h 0 (m.amp i) y
  beta (i : Bool) (x : ℋ (X 4)) (hx : World x) : K.Bd 0 (m.beta i ((m.polar.eye i).Y x))
  coarse (i : Bool) (x : ℋ (X 4)) (hx : World x) :
    K.Sym (c.x - 0.5 * Ep.l) 0 (fun y => Canon.ex (m.offset c i y)) x

/-- Plot conditions; use with validity throughout. -/
structure Path (k : PlotKind) (m : ℋ (ℝ → Pixel)) : Prop where
  polar : Polar.Path k (fun t => (m t).polar)
  same (t : ℋ ℝ) (ht : K.PlotDom k t) :
    Ev ((m t).base = (m 1).base ∧ (m t).sign = (m 1).sign)
  amp (i : Bool) (x : ℋ (X 4)) (hx : World x) :
    K.Plot k (fun t => (m t).amp i (((m t).polar.eye i).Y x))
  beta (i : Bool) (x : ℋ (X 4)) (hx : World x) :
    K.Plot k (fun t => (m t).beta i (((m t).polar.eye i).Y x))

/-- Label support condition at a spacetime point. -/
def Hit (m : ℋ Pixel) (x : ℋ (X 4)) : Prop :=
  ∀ i : Bool, K.Bd (-1.5 * Ep.r) ((m.polar.eye i).Y x - Ep.spotY m.base i)

end Pixel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
