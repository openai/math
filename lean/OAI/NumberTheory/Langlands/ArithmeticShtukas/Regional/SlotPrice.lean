module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Horizon
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Palettes

/-!
# Price before visits

For a donor one needs daylight beyond the coverage threshold, but
only at the cradle rooted at the slot nest. Hence we can charge for
daylight without first knowing the visits, rooms or twins that will
need activation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply Gig Latitude Clearance Anchor

variable {F : Type} [Field F] [NumberField F] (g : Config F)
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

def cradle {p} (l : g.setup.Scope p) : Cradle l (g.slot l) :=
  Cradle.of (g.slotNest l) (g.slotNest_ready l)

variable (L : Daylight g.setup)
variable (scope : (d : Donor K) → d.p ∉ g.S₀ → g.setup.Scope d.p)

def slotPrice : Price g K :=
  fun d D => if h : d.p ∉ g.S₀ then
    L.horizon (cradle g (scope d h)).ref D.K D.σ
  else 0

variable {g L scope} {I : Type}
variable {U : UFrame I} {c : County g K I} {x : Ramp g.clock I}
variable {p : Pass g K I} {s : Sign} {fc : Col → g.clock.Color}

theorem Pass.Hot.day
    (h : p.Hot (slotPrice g L scope) U c x s fc)
    (good : p.v.d.p ∉ g.S₀) :
    L.horizon (cradle g (scope p.v.d good)).ref p.D.K p.D.σ ≤ p.hi := by
  have := h.cost
  unfold slotPrice at this
  rwa [dite_eq_left good] at this

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
