module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.RadModel

/-!
# Specification of radiative evolution

`Evolved` collects all conclusions of the scalar solver
(`Scene.Model.solve` in Rad.Solver). The solver takes data d (Inlet) and
forcing f (Radiative) on a window with Model coefficients.

Here and in the proof a "position" is a spatial point (t,Y); a "momentum"
refers to frequency in these variables. The output is a field on the
spacetime torus solving the equation in the window, modulo negligible.
The support/spectral conclusions concern the whole field, even outside the
window.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene

set_option autoImplicit false

open Torus

variable {W : ℋ Window} (s : Scene W)
  (d : ℋ (X 3 → ℂ)) (f : ℋ (X 4 → ℂ))

/-- Spatial frequency p occurs on input. -/
@[expose] def Incoming (p : ℋ (X 3)) : Prop :=
  (∃ k : ℋ (Z 3), s.K.Spec d k ∧ Ev (p = lat k)) ∨
    ∃ k : ℋ (Z 4), s.K.Spec f k ∧ Ev (p = X.tail (lat k))

/-- Allowed positions: stable and containing all input positions. -/
@[expose] def Situated (pos : (ℋ (X 3)) → Prop) : Prop :=
  PosStable s.K s.δ pos ∧
    (∀ x : ℋ (X 3), ¬ s.K.Negl (d x) → pos x) ∧
    (∀ x : ℋ (X 4), ¬ s.K.Negl (f x) → pos (X.tail x))

variable (P : ℋ Principal)

/-- Conclusions of radiative evolution. -/
structure Evolved (u : ℋ (X 4 → ℂ)) : Prop where
  rad : s.Radiative u
  eqn (x : ℋ (X 4)) (hx : Ev (x 0 ∈ W.phases)) :
    s.K.Negl (pd 0 u x - P.gen W u x - f x)
  trace : s.K.VanishT (atU W.start u - d)
  short (x : ℋ (X 4)) (hx : Ev (x ∈ cube 4)) :
    ¬ s.K.Negl (u x) → s.K.Bd (-s.δ) (x 0)
  /-- Energy, with leading constant near 1. -/
  energy (t : ℋ ℝ) : s.K.Negl (max 0
    (n2t (atU t u) -
      ((1 + s.K.val ^ (-0.7 * s.δ)) * n2t d + s.K.val ^ (-0.4 * s.δ) * n2t f)))
  l2 (a : ℝ) : s.K.L2T a d → s.K.L2T a f → s.K.L2T (a-s.δ/2) u
  /-- Positional confinement. -/
  location (pos : (ℋ (X 3)) → Prop) (hp : s.Situated d f pos)
      (x : ℋ (X 4)) : ¬ s.K.Negl (u x) → pos (X.tail x)
  /-- Propagation of longitudinal frequency. -/
  long (k : ℋ (Z 4)) (hk : s.K.Spec u k) :
    ∃ p : ℋ (X 3), s.Incoming d f p ∧
      s.K.Bd (s.m - 0.55 * s.δ) (lat k 1 - p 0)
  /-- Unless near-fan and very high, output momentum is near an input momentum. -/
  momentum (pos : (ℋ (X 3)) → Prop) (hp : s.Situated d f pos)
      (k : ℋ (Z 4)) (hk : s.K.Spec u k) :
    (∃ p : ℋ (X 3), s.Incoming d f p ∧
      s.K.Bd (s.m - 0.55 * s.δ) (X.tail (lat k) - p)) ∨
    (1.32 * s.h < s.m ∧ NearFan s.K W.deck s.m s.δ pos (X.tail (lat k)))
  /-- Input in a single momentum cell away from the fan ⇒ output stays there. -/
  single (pos : (ℋ (X 3)) → Prop) (hp : s.Situated d f pos)
      (p₀ : ℋ (X 3)) (hoff : ¬ NearFan s.K W.deck s.m s.δ pos p₀)
      (hin : ∀ p : ℋ (X 3), s.Incoming d f p →
         s.K.Bd (s.m - 0.35 * s.δ) (p-p₀))
      (k : ℋ (Z 4)) (hk : s.K.Spec u k) :
    s.K.Bd (s.m - 0.35 * s.δ) (X.tail (lat k) - p₀)
  /-- In the Born case, unless near a forcing frequency, output frequency
  satisfies a characteristic-like relation. We allow a compensating factor χ for a possible time
  shutter on the evolution-generator term; in the proof χ=1 suffices. -/
  detune (hb : Ev W.Born) (k : ℋ (Z 4)) (hk : s.K.Spec u k) :
    (∃ l : ℋ (Z 4), s.K.Spec f l ∧ s.K.Bd (s.m-s.δ) (lat k - lat l)) ∨
    (∃ (x : ℋ (X 4)) (χ : ℋ ℝ), Ev (0 ≤ χ ∧ χ ≤ 1) ∧
      s.K.Bd (s.m-s.δ) (lat k 0 - χ * P.freq x (X.tail (lat k))))
  /-- In the dispersive range, an L² saving near the core for the solution
  and its first spatial derivatives. (Test with z allowed a power loss
  near the core.) -/
  disperse (lower : 0.997 * s.h ≤ s.m) (upper : s.m ≤ 1.003 * s.h)
      (a : ℝ) (hd : s.K.L2T a d) (hf : s.K.L2T a f)
      (b : ℝ) (z : ℋ (X 4 → ℂ)) (hz : s.K.SupT (b + 0.02 * s.h) z)
      (loc : ∀ x : ℋ (X 4), Ev (x ∈ cube 4) → ¬ s.K.Bd b (z x) →
        s.K.Bd (-0.89 * s.h) (W.deck.radius x)) :
    s.K.L2T (a + b) (z*u) ∧
    ∀ i : Fin 3, s.K.L2T (a + b + s.m) (z * pd i.succ u)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window.Scene
