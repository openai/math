module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.OpticFilm

/-!
# Row increments and estimates for exterior expansions

The estimates `Level` are on evaluations, not histories:
later we can saturate, keeping them as we increase the accuracy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK
open scoped Real

def spin (v : Duo WaveFn) : Duo Film := fun c => Film.wave (v c)

def raise (n : ℕ) (h : Duo Film) (b : ℝ) : Duo Film := b ^ n • h

def sweep (n : ℕ) {d : ℕ} (p : Fin (d+1) → Duo Film) : ℝ → Duo Film :=
  logmix fun j => raise n (p j)

/-- Singular to plural. Use the plural history interfaces even for a
single nonlinear history, by doubling it. -/
def twice (h : ℝ → Film) : ℝ → Duo Film := fun b _ => h b

variable (w : Theater) (r : Ask)

/-- Bounds for slow fields, which appear with even powers of a. -/
structure EvenFilm (n : ℕ) (h : Hy (Duo Film)) : Prop where
  g : Price w r w.site.exterior (w.scale.a ^ n) (fun i => (h i).g)
  p : Price w r w.site.exterior (w.scale.a ^ n) (fun i => (h i).p)
  β : Price w r Cyl.X (w.scale.a ^ n) (fun i => (h i).β)
  j : Price w r Cyl.X (w.scale.a ^ n) (fun i => (h i).j)
  q : ‖knob h‖ ≲[w.scale.sub] w.scale.a ^ n

abbrev WaveFilm (n : ℕ) (h : Hy (Duo Film)) : Prop :=
  PriceFast w r w.site.exterior (w.scale.a ^ n) (fun i => (h i).v)

abbrev WaveEven (n : ℕ) (h : Hy (Duo Film)) : Prop :=
  PriceFast w r w.site.exterior (w.scale.a ^ n)
    (fun i z => (h i).v z + (h i).v (z.1, z.2 + π))

structure ShiftFilm (n : ℕ) (h : Hy (Duo Film)) : Prop where
  slow : EvenFilm w r (evenUp n) h
  wave : WaveFilm w r n h
  even : WaveEven w r (evenUp n) h

structure Level (Γ : Hy WaveFn) (h : Hy (Duo Film)) : Prop extends SlowRow w r h where
  roll : Roll w r (fun i => (h i).v)
  periodic : Ev (∀ x ∈ w.site.exterior, ∀ i,
    Function.Periodic (fun θ => (h i).v (x, θ)) (2*π) ∧
    circleMean (fun θ => (h i).v (x, θ)) = 0)
  slow : EvenFilm w r (if r.linear then 4 else 2) h
  nonlinear : ¬r.linear → WaveFilm w r 3 (h - kick Γ w.scale.a)
  linear : r.linear → WaveFilm w r (if r.pin then 3 else 4) h
  even : WaveEven w r 4 h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
