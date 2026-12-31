module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec

/-!
# Gain and ideal operations on a gate row

Use before tuning. Includes **single-color** operations (positive
helicity channel), with weight as argument: central formulas use
the constant `hue`, more accurate ones use weight supplied by the
actual geometry.

As with `bare`, gain is *not* included in the operations.
Screen approximations correspond to `bare` times `K^(χ/2)`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate

set_option autoImplicit false

variable (g : Gate)

/-- Plane collision at row key k. -/
def collision (k : Addr) : Collision (g.recipe.row k).n :=
  (g.recipe.row k).collision g.label

def mismatch (k : Addr) : X 4 → ℝ :=
  (g.recipe.row k).mismatch g.label g.chirp

/-- Central TT rule through transmission. Arguments on inputs are
positive-frequency amplitudes; the last is automatically conjugated.
No gain. -/
def central (k : Addr) (u : Addr → X 3 → Amp) : X 3 → Amp :=
  (g.tx (g.recipe.row k).out).send
    ((g.collision k).scatter (g.mismatch k) (u ∘ (g.recipe.row k).leaf))

/-- Central screen rule through transmission. -/
def onScreen (k : Addr) (τ : X 4) (u : Addr → X 3 → Amp) : X 3 → Amp :=
  (g.tx (g.recipe.row k).out).send
    ((g.collision k).screen (g.mismatch k) τ (u ∘ (g.recipe.row k).leaf))

/-- Product of input factors on a row. -/
def factors (k : Addr) (f : Addr → X 3 → ℂ) (z : X 4) : ℂ :=
  ∏ i,
    let j := (g.recipe.row k).leaf i
    Far.signAct i (f j ((g.label j).proj.mv z))

def integrand (k : Addr) (w : X 4 → ℂ) (f : Addr → X 3 → ℂ) (z : X 4) : ℂ :=
  w z * Complex.exp (Complex.I * g.mismatch k z) * g.factors k f z

/-- Row integral through receipt. Weight includes wire factor; no gain. -/
def scalar (k : Addr) (w : X 4 → ℂ) (f : Addr → X 3 → ℂ) (y : X 3) : ℂ :=
  let b := (g.recipe.row k).out
  ∫ t, g.integrand k w f ((g.label b).rayAt ((g.tx b).back y) t)

/-- Screen product through receipt. -/
def spot (k : Addr) (τ : X 4) (w : X 4 → ℂ) (f : Addr → X 3 → ℂ) (y : X 3) : ℂ :=
  let b := (g.recipe.row k).out
  (g.label b).screenCoeff τ *
    g.integrand k w f (((g.label b).screen τ).mv ((g.tx b).back y))

/-- Central weight at all-positive helicities. -/
def hue (k : Addr) : ℂ :=
  (g.tx (g.recipe.row k).out).coeff .pos * (g.collision k).coeff (fun _ => .pos) .pos

variable [Epoch] [Cur]

/-- Exponent of K for the gain. -/
def gainExp (k : Addr) : ℝ :=
  let a := (g.recipe.row k).out
  1 - Ep.a + (g.sends a).price + Ep.delay (g.shift a) - g.rowInputs k

/-- Bare step normalization factor in priced coordinates. In screen
applications `gainExp` usually includes `χ/2`, since the interaction
then gains that cost by stationary phase. -/
def gain (k : Addr) : ℝ := Ep.K.val ^ g.gainExp k

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate
