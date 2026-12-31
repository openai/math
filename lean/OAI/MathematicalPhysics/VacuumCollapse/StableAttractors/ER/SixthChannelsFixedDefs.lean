module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur

/-!
# Setups for effective law estimates and decoding

`PanelAt`: geometry in ordinary variables. `Panel`: nonstandard
extension, with fixed settings. `Studio`: similar, nonperiodic window
convention, for decoding. In both cases the scale channels are absent;
we study the repeated law.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Set Cyl

/-- Setup, with W the reading patch extended periodically. -/
structure PanelAt (s : Settings) (t P d : ℝ) (W : Set (X 4)) : Prop where
  pos : 0 < P
  delay : 0 ≤ d
  periodic : s.Periodic P
  reg : s.RegBase ⊤ (tube 1)
  scale : s.scale = []
  channels : s.Channels ⊤ (W ∩ {x | x 0 ∈ Ioo t (t + P)}) d
  patch : Periodic (fun x => x ∈ W) P
  subset : W ⊆ tube 1

structure Panel (s : ℋ Settings) (t P d : ℋ ℝ) (W : ℋ (Set (X 4))) : Prop where
  fixed : ∃ s' : Settings, Ev (s = s')
  setup : Ev (PanelAt s t P d W)

/-- Fine stencil in a reading patch: points past the block start and
before (or at) the delayed time. Contains sensor supports that can
affect the output germ at x. Under nonnegative delay the upper seam
is automatically excluded (so we have transitivity at no extra cost). -/
def scan (t P d : ℝ) (W : Set (X 4)) (x : X 4) :=
  {y ∈ W | y 0 ∈ Ioc (t + shiftBlock t P x) (x 0 - d)}

namespace Settings

/-- A more direct non-periodized window assumption for decoding. -/
structure Studio (s : Settings) (t P : ℝ) (W : Set (X 4)) : Prop where
  pos : 0 < P
  periodic : s.Periodic P
  reg : s.RegBase ⊤ (tube 1)
  scale : s.scale = []
  channels : ∃ d, s.Channels ⊤ W d
  window : ∀ x ∈ W, x 0 ∈ Ioo t (t + P)
  subset : W ⊆ tube 1

abbrev knobCount (s : Settings) :=
  s.auxCh.length + (s.cap.length + s.constraint.length)

end Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
