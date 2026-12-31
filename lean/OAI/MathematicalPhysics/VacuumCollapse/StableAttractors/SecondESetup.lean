module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEBackground
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStowCompatibility

/-!
# Cylinder settings (V E3)

Interior and exterior FIR support and periodicity conditions, and
compatibility of settings in the two cylinders. The metric-independent
support conditions refer to chosen horizon graphs; in use these are null
horizons for a reference or actual metric.

The stages through Stock have standard scale `Cyl.ell`; the exterior
single-cylinder conditions are also used with adjusted scale in Stow.
All channels are smooth. Some other settings and the fields may have
finite regularity; see `ER.Settings.RegBase`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Cyl ER

/-- Interior stabilization region on a block. -/
def Cyl.room (a L : ℝ) (h : Horizon) : Set (X 4) :=
  {x | x 0 ∈ Set.Ioo a (a+L) ∧ gap h x < 0 ∧ 0 < rad x}

/-- Exterior stabilization region on a block. -/
def Cyl.tailRoom (a L : ℝ) (h : Horizon) : Set (X 4) :=
  {x | x 0 ∈ Set.Ioo a (a+L) ∧ gap h x < 0}

namespace ER.Settings

/-- Interior settings. -/
structure Inner (s : Settings) (a L : ℝ) (h : Horizon) : Prop where
  periodic : s.Periodic L
  scale : s.scale = []
  cap : s.cap = []
  f : s.f = 0
  channels : ∃ d > 0, s.Channels ⊤ (room a L h) d

/-- Exterior settings. -/
structure Cap (s : Settings) (a L : ℝ) (h : Horizon) : Prop where
  periodic : s.Periodic L
  scale : s.scale = []
  gauge : s.gauge = []
  constraint : s.constraint = []
  supported : tsupport s.f ⊆ {x | gap h x < 0}
  channels : ∃ d > 0, s.Channels ⊤ (tailRoom a L h) d

end ER.Settings

/-- Compatibility, support and periodicity of settings through Stock,
for fixed horizon graphs. We use [0,L] blocks on both cylinders. -/
structure Cyl.Setup (L : ℝ) (H : Side → Horizon) (p : Side → Settings) : Prop where
  inner : (p .inner).Inner 0 L (H .inner)
  cap : (p .outer).Cap 0 L (H .outer)
  compatible : Compatible (p .inner) (p .outer)
  ell : ∀ s, (p s).ell = Cyl.ell s
  conn : ∀ s, (p s).conn = fixConn s
  smooth : ∀ s, COn ⊤ (p s).T (tube 1)

/-- Settings regularity on both cylinders. -/
def Background.RegPar (b : Background) (k : ℕ∞) : Prop :=
  ∀ s, (b.par s).RegBase k (tube 1)

/-- Repeated law (for the whole τ or t axis). -/
abbrev Background.law (b : Background) (s : Side) :=
  (b.par s).repeated 0 b.L

/-- Reduced equation on both cylinders. -/
def Background.Solved (b : Background) : Prop :=
  ∀ s, ∀ x ∈ tube 1, (b.law s).F (b.g s) x = 0

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
