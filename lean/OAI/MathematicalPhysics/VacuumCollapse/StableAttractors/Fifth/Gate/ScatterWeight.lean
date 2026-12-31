module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterGain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterTruss

-- internal

/-!
# Weighted leading formula

After tune. Operations with the geometry-dependent weight in place of
the constant weight used by `central` and `onScreen`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate

set_option autoImplicit false

/-- Event coefficient (T), including transmission but not gain.
Vanishing prescribed by plane helicity rules. -/
def weight [Epoch] [Cur] (g : Gate) (k : Addr) : X 4 → (Fin (g.recipe.row k).n → Hel) → Hel → ℂ := /-impl-/
  Ep.Truss.Hall.weight ⟨g, 0⟩ (g.recipe.row k)

@[expose] section

variable [Epoch] [Cur] (g : Gate)

def color (k : Addr) (z : X 4) : ℂ :=
  g.weight k z (fun _ => .pos) .pos

def reads (u : Addr → Profile) (a : Addr) : X 3 → Amp :=
  (g.consumes a).read (u a)

def weighted (k : Addr) (u : Addr → X 3 → Amp) : X 3 → Amp :=
  (g.collision k).scatterWith (g.weight k) (g.mismatch k) (u ∘ (g.recipe.row k).leaf)
    ∘ (g.tx (g.recipe.row k).out).back

def weightedScreen (k : Addr) (τ : X 4) (u : Addr → X 3 → Amp) : X 3 → Amp :=
  (g.collision k).screenWith (g.weight k) (g.mismatch k) τ (u ∘ (g.recipe.row k).leaf)
    ∘ (g.tx (g.recipe.row k).out).back

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate
