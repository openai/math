module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterGain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow

/-!
# Normalized bare steps

The actual bare operations from the full solver; compare the idealized
`central` from `Gain` or more accurate `weighted` from `Weight`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate

set_option autoImplicit false

open Fifth

variable [Epoch] [Cur]

/-- Receipt bare result, still on monochromatic (signed-frequency)
inputs. The factor K/H times wire gain has been divided out.
Multiplying by `g.gain k` gives the rule in priced coordinates. -/
def rawBare (g : Gate) (e : LF) (j : ℤ) (k : Addr) (n : ℤ)
    (u : Addr → Profile) : Profile :=
  let r := g.recipe.row k
  Ep.K.val ^ (-(1 - Ep.a + Ep.delay (g.shift r.out))) •
    Ep.rowStep e g j r n u

/-- Bare receipt with input convention positive-frequency profiles;
last leg automatically conjugated. -/
def bare (g : Gate) (e : LF) (j : ℤ) (k : Addr) (u : Addr → Profile) : Profile :=
  g.rawBare e j k 1 (fun a =>
    if (g.recipe.row k).tone 1 a < 0 then star (u a) else u a)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate
