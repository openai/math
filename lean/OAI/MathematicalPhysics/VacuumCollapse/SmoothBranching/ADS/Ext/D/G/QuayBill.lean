module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayWharf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIWash

/-!
# Transition activation in the larger regime

An existence interface for grammar spaces on reels (here encoded as sheets):
all the transition wave colors available, including the auxiliary bands.
We need the mean coming back down faithfully to cold profiles, while
the marker commands may use new weather allowances. The argument
uses effective kernels on individual colors and the tensor argument
combining them. See ADS dann.

We also need monotonicity on passing between certain stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

open Octave

namespace Wharf
variable [Zoom] [Flute] [E.Size] [Camera]

abbrev Keys (m : Menu) (_ : Fin 1) := Fin (dim m)
abbrev Space (m : Menu) := FieldSpace Unit (Keys m) (Fin 3)
abbrev Desk := Ground Unit (Fin 3)

abbrev stop (m : Menu) : Stop m (Keys m) := ⟨0, rfl⟩

def load (f : Reel m) : Sheet Unit (Keys m) (Fin 3) :=
  fun _ z => f (z.2.1, z.1 0, z.2.2)

variable {i : Issue} (g : Wharf i)

def air (p : Desk) : Prop := g.Cold (p ())

def band (_g : Wharf i) : ℝ := i.y.f * (i.menu.v 242 : ℝ)⁻¹

def console : Console i.menu Unit (Fin 3) := ⟨g.skin, g.air, g.band⟩

def sleeve : Sleeve Unit (Keys i.menu) (Fin 3) :=
  ⟨∅, g.w, g.w, Console.Breeze (stop _) (fun _ => g.yard)⟩

/-- At this wharf, the specifications of spaces on transition profiles. -/
structure Paid (spaces : Wharf i → Space i.menu) : Prop where
  framed : g.console.Framed
  coeffs : Coeffs (spaces g)
  inert (p : Desk) : spaces g p.inert ↔ g.air p
  mild {f} : spaces g f → g.console.Mild g.sleeve f
  mean {f} : spaces g f → spaces g ((stop _).mean f)
  raw {f} : g.idle = false → g.console.Mild g.sleeve f → spaces g f
  blue : g.console.Blue (stop _) 0 (spaces g)
  marker {e I} : g.idle = true → g.Send e I → ∀ j k,
    let f := Console.shoots (stop _) (fun _ => g.yard) i.post e (fun _ => I) j k
    spaces g f ∧ spaces g (star f)
  mono {g' : Wharf i} : g'.Valid → g.idle = true → g'.idle = true → g.Allows g' →
    ∀ {f}, spaces g f → spaces g' f

end Wharf

class Bill [Request] [Design] [Forecast] [Flute] [E.Size] [Camera] : Prop where
  spaces [Zoom] (i : Issue) :
    ∃ V : Wharf i → Wharf.Space i.menu, ∀ g : Wharf i, g.Valid → g.Paid V

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
