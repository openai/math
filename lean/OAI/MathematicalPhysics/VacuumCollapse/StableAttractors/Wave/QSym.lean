module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Phys
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.PolyAt

/-!
# Paralinearization of a quasilinear equation

Spatial operation at a single time. The symbol `Q` takes data parameters
(*environment* `e`; model/settings/readings/chart jets/etc.) and jets
from a wave state `y`. Think

```
∂₀ y.1 = y.2
∂₀ y.2 = fcrPi (Q.act e y)
```

on real states, in whatever coordinates we are solving. We linearize
in `y` freezing `e`, then use the para version of this linearized
acceleration: it captures the rough part of the RHS, leaving a smoothing
`rest`. See `Wave.RestAPI` (gain, smoothness, growth bounds, etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym

set_option autoImplicit false

open Torus
open scoped Accelerate FastAdditive

/-- Linear example, with all coefficients passed in via the environment. -/
def ofCoeff (ι : Type) [Fintype ι] : QSym ι (Coeff ι) where
  wp z := z.1.p
  low z := z.1.lower z.2

variable {ι P : Type} [Fintype ι]
variable (Q : QSym ι P)

/-- Acceleration in physical space. Only sees the real part of the state. -/
def act (e : X 3 → P) (y : State ι) (x : X 3) : ι → ℝ :=
  Q.rhs (e x) (y.phys.slots x)

/-- Coefficients of its linearization (environment frozen). -/
def lin (e : X 3 → P) (y : State ι) (x : X 3) : Coeff ι :=
  Q.coeff (e x) (y.phys.slots x)

/-- Subtract off the para-generator acceleration with these coefficients. -/
def rest (c : ConeCover 3) (b : ℕ) (e : X 3 → P) (y : State ι) : ι → D 3 :=
  fcrPi (Q.act e y) - (Mode.para c b).acc (Q.lin e y) ((Y ι).re y)

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Global smoothness with polynomial derivative growth (clip if needed; see `Wave.Clip`). -/
structure Nice : Prop where
  reg (p) (z) : Q.Reg ⊤ p z
  wp (K : Scale) ⦃x : ℋ (P × (ι → ℝ))⦄ : K.Modt x → K.PolyAt ⊤ Q.wp x
  low (K : Scale) ⦃x : ℋ (P × (Option (Fin 4) → ι → ℝ))⦄ : K.Modt x → K.PolyAt ⊤ Q.low x

/-- Formal derivative of `act`, varying both environment and state. -/
def dact (e : X 3 → P) (y : State ι) (δe : X 3 → P) (δy : State ι)
    (x : X 3) : ι → ℝ :=
  fderiv ℝ (Function.uncurry Q.rhs) (e x, y.phys.slots x) (δe x, δy.phys.slots x)

/-- Formal derivative of `lin`. -/
def dlin (e : X 3 → P) (y : State ι) (δe : X 3 → P) (δy : State ι)
    (x : X 3) : Coeff ι :=
  fderiv ℝ (Function.uncurry Q.coeff) (e x, y.phys.slots x) (δe x, δy.phys.slots x)

/-- Formal derivative of `rest`. -/
def drest (c : ConeCover 3) (b : ℕ)
    (e : X 3 → P) (y : State ι) (δe : X 3 → P) (δy : State ι) : ι → D 3 :=
  fcrPi (Q.dact e y δe δy) - (Mode.para c b).acc (Q.dlin e y δe δy) ((Y ι).re y) -
    (Mode.para c b).acc (Q.lin e y) ((Y ι).re δy)

variable (ι P) in
/-- Environment and state at spatial regularities `H^h` and `Y_l = (H^l, H^{l-1})`. -/
abbrev Input (h l : ℝ) := Fld 3 h P × (Y ι).Space l

/-- `act` bundled on Sobolev spaces (use `Nice`, `Level`, finite-dimensional `P`). -/
def actMap (h l s : ℝ) (u : Input ι P h l) : Fld 3 s (ι → ℝ) :=
  Fld.bundle s (Q.act u.1.val u.2.val)

/-- `lin` bundled similarly. -/
def linMap (h l s : ℝ) (u : Input ι P h l) : Fld 3 s (Coeff ι) :=
  Fld.bundle s (Q.lin u.1.val u.2.val)

/-- `rest` bundled at enhanced output level (see `Gain`). -/
def restMap (c : ConeCover 3) (b : ℕ) (h l t : ℝ) (u : Input ι P h l) :
    (Acc ι).Space t :=
  (Acc ι).pack t (Q.rest c b u.1.val u.2.val)

/-- Admissible levels for actMap, linMap (output s). -/
structure Level (h l s : ℝ) : Prop where
  low : 5 ≤ s
  env : s ≤ h
  wave : s ≤ l - 2

/-- Admissible levels for restMap (output t). -/
structure Gain (h l s t : ℝ) : Prop extends Level h l s where
  high : t ≤ h
  smoothing : t ≤ 1.8*s - 3

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSym
