module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Sheaf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIREnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Canopy.EchoCanopyRow

/-!
# Station packet variables, their labels and tube restrictions

Part of the reflecting proof. See ADS, especially qpackwall, imech and iprice.

Each chamber has one or more species; colors refer to these species. The station
uses phases independently for each color at each site. Correspondingly a packet
row is indexed by a site and a word (a Fourier label there).

* `Sheaf.Tight` is the tube condition on the actual waves in a cell; `Sheaf.Fits`
  is the version with variable aperture used for satellite-divided data.
* `Bank.Tight` and `Bank.Fits` are the same on the whole station. Only the primary
  can have the extended-row enlargement (`ext`).
* Infinitesimal actions for time, rotation, and phase shifts.

Throughout, populations are implemented via packet amplitudes. A condition
at zero population still has content in divided variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Deck parity condition on a word: odd total charge (for integer words). -/
def UnevenWord (w : Word) : Prop :=
  ¬ IntK ((∑ j, w j) / 2)

/-- Possibly blended tube for a positive-frequency packet. If both
rows are used, they are not asserted to be distinct. -/
def Canopy.Tube (C : Canopy) (ext : Bool) (p : ℝ) (w : Word) (a : Rad) : Prop :=
  ∃ a₀ a₁,
    Pack.Tube p (C.row false w) a₀ ∧ Pack.Tube p (C.row ext w) a₁ ∧ a = a₀ + a₁

/-- The satellite parameter (population, amplitude or correction)
can be nonzero only when the canopy has a satellite and fits the tier. -/
def Canopy.Mobile (C : Canopy) (p : ℝ) (lam : K) : Prop :=
  lam ≠ 0 → C.flag 0 ≠ 0 ∧ C.Fits p

/-- Label set with satellite suppressed. -/
def Canopy.drop (C : Canopy) : Canopy :=
  { C with flag := Function.update C.flag 0 0 }

namespace Sheaf

/-- Liftability on integer labels. -/
protected abbrev Lifts (X : Sheaf) : Prop :=
  LiftsOn (fun a : Word × Pack.Sp => X a.1 a.2) {a | IntWord a.1}

/-- Tube and labels, as for physical waves.

Aperture convention: larger p allows wider tubes and more satellite controls. -/
structure Tight (C : Canopy) (ext : Bool) (p : ℝ) (X : Sheaf) : Prop where
  shot {w : Word} : X w ≠ 0 → C.Positive w
  odd {w : Word} : X w ≠ 0 → UnevenWord w
  flip (w : Word) : Pack.rflip (X w) = X w
  tube (w : Word) : C.Tube ext p w (X w)
  lifts : Sheaf.Lifts X

/-- As in `Tight`, but satellite-charged rows use the larger of the current
aperture and the site activation threshold. This is for satellite-*divided*
variables. Typically used together with `Canopy.Mobile`. -/
structure Fits (C : Canopy) (ext : Bool) (p : ℝ) (X : Sheaf) : Prop where
  shot {w : Word} : X w ≠ 0 → C.Positive w
  odd {w : Word} : X w ≠ 0 → UnevenWord w
  flip (w : Word) : Pack.rflip (X w) = X w
  tube (w : Word) (q : ℝ) : p ≤ q → (w 0 = 0 ∨ C.Fits q) → C.Tube ext q w (X w)
  lifts : Sheaf.Lifts X

/-- Infinitesimal retardation (cell units). -/
def rTime (u : K) (X : Sheaf) : Sheaf :=
  fun w => KC.I • Pack.rEnergy u (X w)

/-- Infinitesimal active rotation. -/
def rTurn (a : Fin 3 → K) (X : Sheaf) : Sheaf :=
  fun w => (-KC.I) • Pack.rang a (X w)

/-- Infinitesimal phase shift. -/
def rPhase (α : Word) (X : Sheaf) : Sheaf :=
  fun w => (KC.I * ((α ⬝ᵥ w : K) : KC)) • X w

end Sheaf

namespace Bank

/-- Joint liftability across sites and integer labels. -/
protected abbrev Lifts (X : Bank) : Prop :=
  LiftsOn (fun a : Site × Word × Pack.Sp => X a.1 a.2.1 a.2.2) {a | IntWord a.2.1}

/-- Tube and labels, physical version. -/
structure Tight (c : Tray) (ext : Bool) (p : ℝ) (X : Bank) : Prop where
  site (i : Site) : Sheaf.Tight (c i) (ext && decide (i = 0)) p (X i)
  lifts : Bank.Lifts X

/-- Tube and labels for satellite-divided variables. -/
structure Fits (c : Tray) (ext : Bool) (p : ℝ) (X : Bank) : Prop where
  site (i : Site) : Sheaf.Fits (c i) (ext && decide (i = 0)) p (X i)
  lifts : Bank.Lifts X

end Bank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
