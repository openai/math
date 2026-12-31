module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Payload

/-!
# Frequency geometry

Reflecting proof. An intermediate capsule for `CoverTheory`.

* For broad displacements as in the payload calculation, frequency
  facts for bowl normalization.
* For stops, more: window frequencies tuned to pack and read out
  profiles, and a canopy deck.
* Utility about which labels are pure and positive.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Pack
open scoped Matrix

namespace Seat

variable (s : Seat) (primary : Bool) (r sat p : ℝ)

/-- Bowl facts. -/
structure Staves (x : Vars) : Prop where
  carriers {i} : s.Active i → ∀ h,
    (s.bowl x i h).Fit ((s.venue r sat p).pc i) r ((s.venue r sat p).ec i)
  harmonics {w} : s.board.Positive w → s.board.Pure w →
    (s.bowlH x w).Fit ((s.venue r sat p).pw w) r ((s.venue r sat p).ew w)

variable (z : Vars)

local notation "x" => s.atZ z
local notation "v" => s.venue r sat p
local notation "C" => s.roof primary x

structure Walls : Prop where
  board : DeckOK C primary r ∧ (∀ q, (C).Fits q ↔ r ≤ q ∧ (s.Active 0 → sat ≤ q))
  positive : (C).Positive = s.board.Positive
  freqH {w} : s.board.Positive w → ∀ ψ,
    0 < (s.bowlH x w).f ψ ∧ ExactPrice (2*r-2*(v).ew w) ((s.bowlH x w).f ψ)
  wind (i j) : integralZ circleZ (s.g x i j) / s.ell^2 = s.wind s.base i
  windH {w} : s.board.Positive w → s.board.Pure w → ∀ j,
    integralZ circleZ (s.gH x w j) / s.ell^2 = s.wind s.base ⬝ᵥ w
  staves {q} : p ≤ q → q ≤ 1.1 → s.Staves r sat q x
  tuned {q i} : s.Opening primary r sat p z q → s.Active i →
    TunedPair ((C).row false (Stem.car i)) (((v).reset q).pc i) r ((v).ec i)
      s.ell (s.line i) (s.g x i)
  tunedH {q w} : s.Opening primary r sat p z q → s.board.Positive w → s.board.Pure w →
    TunedPair ((C).row false w) (((v).reset q).pw w) r ((v).ew w)
      s.ell (s.lineH w) (s.gH x w)
  tube {q P ext} : p ≤ q → q ≤ 1.1 → ext ≤ primary → Sheaf.Fits C ext q P →
    ∀ {w}, s.board.Pure w → Tube (((v).reset q).pw w) ((C).row false w) (P w)

end Seat

class WallTheory : Prop where
  staves {s : Seat} {primary r sat p z} : s.Payload primary r sat p z →
    s.Staves r sat p (s.atZ z)
  walls {s : Seat} {primary r sat p z} : s.Stop primary r sat p z →
    s.Walls primary r sat p z
  positive {s s' : Seat} {primary r sat} :
    s.Sound primary r sat → s'.Sound primary r sat →
    s.flag = s'.flag → s.wind s.base = s'.wind s'.base →
    ∀ {w}, s.board.Pure w → (s.board.Positive w ↔ s'.board.Positive w)
  next {s : Seat} {primary r sat} : s.Sound primary r sat → ∀ θ M χ,
    let s' := s.next θ M χ
    s'.board.Valid primary auxTop ∧
    ∀ i, s'.Active i → ExactPrice (-2*(s'.venue r sat r).ec i) (s'.board.f i 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
