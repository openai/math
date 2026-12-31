module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Tint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendThreads
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PS.Defs
public import Mathlib.Analysis.Complex.Exponential

/-!
# The aiming parameters and frequency song

Each `Aim` describes a double or triple of printing spots. The fast
program is also parametric in a `Song`: two-polarization amplitudes at
finitely many modes in the outgoing band. Positions, amplitudes and
phases refer to the centered aligned chart at the printing epoch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open Ep (K)

/-- Target slice spatial phase point (`z`, `ξ`) and spots
(`trip`: triple; otherwise only first two).
Spot parameters: hardware (`loom`), time (`u`, in flight units),
split (`uv`, normalized box parameters; see `Point`). -/
structure Aim where
  tint : Tint
  trip : Bool
  z : X 3
  ξ : X 3
  loom : Fin 3 → Loom
  u : Fin 3 → ℝ
  uv : Fin 3 → X 2
  deriving Inhabited

namespace Aim

def slots (a : Aim) : Finset (Fin 3) :=
  if a.trip then Finset.univ else {0, 1}

def L (a : Aim) : ℝ := -a.ξ 0

def dir (k : X 3) : X 3 := (-k 0)⁻¹ • k

def w (a : Aim) : X 3 := dir a.ξ

end Aim

/-- A mode: spatial frequency and two-polarization amplitude. -/
abbrev Note := X 3 × (Fin 2 → ℂ)
abbrev Song := Multiset Note

/-- Superpose via a left symbol. -/
def Song.play {ι : Type} (s : Song)
    (b : PS.Z3 → Matrix ι (Fin 2) ℂ) (x : X 3) : ι → ℂ :=
  (s.map (fun n => Complex.exp (Complex.I * (x ⬝ᵥ n.1)) •
    ((b (x, n.1)).mulVec n.2))).sum

variable [Epoch]

/-- Nominal frequency exponent of the branch stencil scope. -/
@[price_unfold] def Tint.r : Tint → ℝ
  | .Q => Ep.q
  | _ => Ep.p

/-- Spatial symbol slope. -/
@[price_unfold] def Tint.h (c : Tint) : ℝ :=
  0.001 * Ep.α * c.r

/-- Symbol slopes in outgoing spatial phase space. -/
def Tint.cap (c : Tint) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (fun _ => c.h) (fun _ => c.h - c.x)

/-- Aiming validity. Need all looms valid (can use a duplicate for
unused slot 2). -/
structure Aim.Valid (a : ℋ Aim) (c : Tint) : Prop where
  tint : Ev (a.tint = c)
  trip : Ev (a.trip = true → c = .Q)
  loom : Ev (∀ i, a.loom i ∈ Ep.looms ∧ (a.loom i).sender = c.sender)
  pos : Ev (0 < a.L)
  mag : K.Mag c.x a.L
  where_ : Ep.PrismPos a.z
  dir : Ep.TestDir a.w
  time : Ev (∀ i ∈ a.slots, c.ValidTime (a.u i))
  sep (i j : Fin 3) (hi : Ev (i ∈ a.slots)) (hj : Ev (j ∈ a.slots))
      (ne : i ≠ j) : K.Lo 0 (a.u i - a.u j)
  distinct : c = .act → Ev (a.loom 0 ≠ a.loom 1)
  box : Ev (∀ i ∈ a.slots, ‖a.uv i‖ ≤ 1)

/-- Band of spatial frequencies. -/
structure Aim.Band (a : ℋ Aim) (c : Tint) (k : ℋ (X 3)) : Prop where
  radial : Ev (-k 0 / a.L ∈ Set.Icc (0.79 : ℝ) 1.21)
  angle : K.Bd (-c.h) (Aim.dir k - a.w)

/-- Where the outgoing branch symbol is available. -/
def Aim.Zone (a : ℋ Aim) (c : Tint) (z : ℋ PS.Z3) : Prop :=
  K.Bd (-0.8 * Ep.l) z.1 ∧ Aim.Band a c z.2

/-- Where calibration holds. -/
def Aim.Core (a : ℋ Aim) (c : Tint) (z : ℋ PS.Z3) : Prop :=
  K.Bd (-2 * c.h) (z.1 - a.z) ∧ Aim.Band a c z.2

structure Song.Valid (s : ℋ Song) (a : ℋ Aim) (c : Tint) : Prop where
  card : K.Bd 100 (Nat.cast (R := ℝ) (Multiset.card s))
  band (n : ℋ Note) (hn : Ev (n ∈ s)) : Aim.Band a c n.1
  bound (n : ℋ Note) (hn : Ev (n ∈ s)) : K.Bd 100 n.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
