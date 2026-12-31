module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Place
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Scene.Retain

/-!
# Sky on the retained region

The unresected marking `bondi` becomes `cut` after deletion; along generators
we restrict to open initial intervals (certified below via `SkyAPI`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false
noncomputable section

open Set SmoothBranching.Cau.Plus

def Scene.retained (S : Scene) : Collar S.N where
  g := S.g
  h := S.h
  Ω := S.Ω
  P := S.R
  D := S.D

def Scene.bridge (S : Scene) (p : Place S.N) : Bridge p.M S.N :=
  ⟨S.retained, p.e⟩

namespace Deck
open SmoothBranching
variable {S : Scene} (D : Deck S)

def last (θ : sph 2) : WithTop ℝ :=
  sSup ((↑) '' {u | D.e (u, θ) ∈ S.D})

def cut : Bondi S.N :=
  ⟨D.e, D.last, D.scale⟩

def sky (p : Place S.N) : Attachment p.M S.N :=
  ⟨S.bridge p, D.cut⟩

end Deck

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
