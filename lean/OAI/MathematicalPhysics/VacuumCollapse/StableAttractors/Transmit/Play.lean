module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Stair

/-!
# The ideal optical control problem

This module factors out bookkeeping and local bend realizations. `Play`
records a response achievable by abstract composition of free flights
and harmonic lenses, between two spacetime events, in physical Jacobi
coordinates.

The logic:

* `SimpleTask.soluble` solves the task at this level in a limit:
  a sequence of plays, whose probes converge locally smoothly at 0 to
  a "solution with full rank" (the certificate `Soluble`).
* `Play.task` realizes such plays individually (eventually) by blocks
  of ideal legs, still allowing zero flight times.
* In `Planner`, submersion stability and cell technology deduce
  regular ideal cells actually hitting the task, with strict times.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Cache

/-! ## Elementary responses -/

/-- Family of aperture responses, with as many real parameters as the
jet readings. -/
abbrev Response (J : ℕ) := Tests J → Pose → Pose

variable {J : ℕ}

namespace Play

/-- Coefficients of a complex-valued linear form for a lens. -/
def line (α : ℝ) : Fin 3 → ℂ := ![1, Complex.I, α]

def coordinate (α : ℝ) (x : X 3) : ℂ :=
  x 0 + Complex.I * x 1 + (α : ℂ) * x 2

def lensForce (α : ℝ) (j : ℕ) (c : ℂ) (x : X 3) : X 3 :=
  fun i => (c * coordinate α x ^ j * line α i).re

def lensMap (α : ℝ) (j : ℕ) (c : Tests J → ℂ) : Response J :=
  fun a w => (w.1, w.2 + lensForce α j (c a) w.1)

section flight

variable (g : Met) -- physical metric

/-- Jacobi transfer in physical coordinates. -/
def drift (s t : ℝ) (z : Pose) (F : Mat 4) : Op :=
  let z' := Ray.flow g 0 s t z
  let F' := (Ray.transport g 0 s t z).mm F
  (toJac g t z' F').comp ((fly g s t z).comp (fromJac g s z F))

/-- Spatial steering by adjusting outgoing momentum. -/
def steers (s t : ℝ) (z : Pose) (x y : X 3) : Prop :=
  ∃ p, (fly g s t z (x, p)).1 = y

structure Flight (D : District) (span s t : ℝ) (z : Pose) (F : Mat 4) : Prop where
  start : Admitted D s z
  ordered : s ≤ t
  short : t - s < span
  frame : NullFrame (g (Ray.event s z)) F
  det : 0 < F.det
  velocity : F.tp 0 = Ray.velocity g 0 s z
  path (r : ℝ) : r ∈ Set.Icc s t → Admitted D r (Ray.flow g 0 s r z)

end flight

end Play

open Play

/-- Abstract construction of an ideal response (uniform in control
values). It also certifies

* safety: for the indicated control and input aperture variation pairs,
  no vertical through any part, at first order on that variation;
* steering: arbitrary spatial endpoint variations in the indicated
  relation can be joined by admissible pose variations (irrespective
  of endpoint momentum variations).

Intended for realization with arbitrary allowed endpoint frames, responses
in physical Jacobi coordinates. -/
inductive Play (g : Met) (D : District) (span : ℝ) :
    X 4 → X 4 → Response J → (Tests J → Pose → Prop) → (X 3 → X 3 → Prop) → Prop where
  | lens {x : X 4} (hx : x ∈ D.region)
      (α : ℝ) {j : ℕ} (pos : 1 ≤ j) (bound : j ≤ J)
      {c : Tests J → ℂ} (smooth : ∀ a, CAt ⊤ c a) :
      Play g D span x x (lensMap α j c) (fun _ w => w.1 ≠ 0) Eq
  | flight {s t : ℝ} {z : Pose} {F : Mat 4}
      (h : Flight g D span s t z F) :
      Play g D span (Ray.event s z) (Ray.event t (Ray.flow g 0 s t z))
        (fun _ w => drift g s t z F w)
        (fun _ w => ∀ r ∈ Set.Icc s t, (drift g s r z F w).1 ≠ 0)
        (steers g s t z)
  | thenPlay {x y z f₁ f₂ safe₁ safe₂ can₁ can₂}
      (p₁ : Play g D span x y f₁ safe₁ can₁)
      (p₂ : Play g D span y z f₂ safe₂ can₂) :
      Play g D span x z (fun a w => f₂ a (f₁ a w))
        (fun a w => safe₁ a w ∧ safe₂ a (fderiv ℝ (f₁ a) 0 w))
        (fun u w => ∃ v, can₁ u v ∧ can₂ v w)
  | restrict {x y f safe can}
      {safer : Tests J → Pose → Prop} {less : X 3 → X 3 → Prop}
      (p : Play g D span x y f safe can)
      (h : ∀ a w, safer a w → safe a w) (h' : ∀ u v, less u v → can u v) :
      Play g D span x y f safer less

/-! ## Boundary data -/

namespace Endpt

variable (e : Endpt) (G : Met) (τ : ℝ)

/-- At an endpoint carrying an exact raw frame. -/
def physicalFrame (τ : ℝ) : Mat 4 :=
  e.sketch.mm (weight (Real.exp (e.time - τ)))

def toPhysical : Op :=
  toJac (physical G τ) e.time e.z (e.physicalFrame τ)

def ofPhysical : Op :=
  fromJac (physical G τ) e.time e.z (e.physicalFrame τ)

/-- Label aperture coordinates to physical Jacobi coordinates. -/
def changeIn : Op :=
  (e.toPhysical G τ).comp (fromJac G e.time e.z e.sketch)

def changeOut : Op :=
  (toJac G e.time e.z e.sketch).comp (e.ofPhysical G τ)

end Endpt

/-! ## Sufficient certificate -/

/-- A family of the sheet responses in label coordinates. -/
abbrev Probe (J : ℕ) := Tests J × X 3 → Pose

/-- Adapt the response to sections and target label action,
as in `Cell.sheet`. -/
def taskProbe (G : Met) (τ : ℝ) (t : Task) (f : Response J) : Probe J :=
  fun (a, y) => align t.2 <| t.1.2.changeOut G τ <|
    f a (t.1.1.changeIn G τ (horizontal y))

/-- Linearization of the readings at the standard horizontal sheet. -/
def linearTest (J : ℕ) (v : X 3 → Pose) : Tests J :=
  (fun w => pds w.seq (fun y => scr (v y).1) 0,
   fun w => pds w.val.1.seq (fun y => (v y).2 w.val.2) 0)

/-- Intended derivative of the aperture readings wrt. controls,
when `p` at zero controls gives the standard horizontal sheet. -/
def probeRankMap (p : Probe J) (h : Tests J) : Tests J :=
  linearTest J (fun y => fderiv ℝ (fun a => p (a, y)) 0 h)

/-- Task solved by a family of ideal plays, in the limit. -/
structure Solution (G : Met) (D : District) (span : ℝ) (t : Task) (τ : ℝ)
    (f : ℋ (Response J)) (safe : ℋ (Tests J → Pose → Prop)) (p : Probe J) : Prop where
  play : Ev (Play (physical G τ) D span t.1.1.event t.1.2.event f safe (fun _ _ => True))
  clear {a : ℋ (Tests J)} {y : ℋ (X 3)} {z : X 3} : Cv a 0 → Cv y z → z ≠ 0 →
    Ev (safe a (t.1.1.changeIn G τ (horizontal y)))
  cv : Reg ⊤ (lay (taskProbe G τ t f) p) 0
  sheet (y : X 3) : p (0, y) = horizontal y
  full : Function.Surjective (probeRankMap p)

def Soluble (G : Met) (D : District) (span : ℝ) (t : Task) (J : ℕ) : Prop :=
  ∃ (τ : ℝ) (f : ℋ (Response J)) (safe : ℋ (Tests J → Pose → Prop)) (p : Probe J),
    Solution G D span t τ f safe p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
