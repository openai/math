module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieResponse

/-!
# Frozen interactions

Torus models of `blockA`, `blockB`, `blockC` in the core;
compare ADS Xflat.

* `formA`, `formB`, `formC` operate on profiles (three or four).
* Display: the pair of state and (frequency × connection).
  `plain`, `tied` give a display, respectively from an ordinary slot
  and a quadratic correction.
* `pre`: a correction before its final band cutoff. We use a
  physical-space formula with the beam kernel. When pairing against
  the correction we can apply the corresponding band cutoff to the
  other factor and use `pre`.
* `Window`: spectral assumptions on a model tile weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra RM Years Action MeasureTheory
open scoped Real Matrix
open scoped FastInstances FastInstances.Normed

abbrev Body := Ix.State → ℂ
abbrev Signal := V 4 → Body
abbrev DisplayIx := Ix.State ⊕ Ix.a
abbrev Display := DisplayIx → ℂ
abbrev PaneView := V 4 → Display
abbrev TorSel (J : Type) := V 4 → Matrix J Ix.State ℂ

def display (s : Signal) (c : V 4 → Ix.a → ℂ) : PaneView :=
  fun X => Sum.elim (s X) (c X)

def state (d : Display) : Body := fun i => d (.inl i)

def conn (d : Display) : Ix.a → ℂ := fun i => d (.inr i)

/-! ## Multipliers -/

def bandFactor (p : ℝ) (ζ : V 4) : ℝ := bumpBand (rad ζ / p)

def stateSel (p : ℝ) : TorSel Ix.State :=
  fun ζ => bandFactor p ζ • (1 : Matrix Ix.State Ix.State ℂ)

def fastSel (p : ℝ) : TorSel Ix.State :=
  fun ζ => (1 - bumpLow (64 * (-ζ 0) / p)) • stateSel p ζ

def connSel [KitSym] (H : Head) (p : ℝ) : TorSel Ix.a :=
  fun ζ => bandFactor p ζ • p • symConn H.q H.e ζ

def kSel [KitSym] (H : Head) (p : ℝ) : TorSel Ix.State :=
  fun ζ => bandFactor p ζ • symK H.q H.e ζ

def bothSel [KitSym] (H : Head) (p q : ℝ) : TorSel Ix.State :=
  fun ζ => bandFactor q ζ • kSel H p ζ

/-! ## Inputs -/

section
variable {J : Type} [KitSym] (H : Head)

/-- State from a unit input at a single frequency. -/
def seed (ζ : V 4) (i : LeafIx) : Body :=
  match i with
  | .inl k => fun j => symU H.q H.e ζ j k
  | .inr k => unit k

def sound (p : ℝ) (a : TorSel J) (x : Clip) (X : V 4) : J → ℂ :=
  ∑ n ∈ notes p,
    let ζ := H.zeta n.1
    osc n.1 X • x n • (a ζ *ᵥ seed H ζ n.2)

def plain (p : ℝ) (x : Clip) : PaneView :=
  display (sound H p (stateSel p) x) (sound H p (connSel H p) x)

end

/-- Apply multiplier to a general torus input. -/
def listen {J : Type} (H : Head) (p : ℝ) (a : TorSel J) (f : Signal) (X : V 4) : J → ℂ :=
  ∑ j ∈ modes p, osc j X •
    (a (H.zeta j) *ᵥ fun i => analyze (fun Y => f Y i) j)

/-! ## Cubic -/

abbrev Shade := V 4 → ℂ

def turn (H : Head) (p : ℝ) (x y z : Display) : ℂ :=
  legTest H.q H.e (p⁻¹ • conn x) (state y) (state z)

def wheel (H : Head) (p q r : ℝ) (x y z : Display) : ℂ :=
  (turn H p x y z + turn H q y z x + turn H r z x y) / 2

def cubic (H : Head) (w : Shade) (p q r : ℝ) (x y z : PaneView) : ℂ :=
  hintegral tvol fun X => w X * wheel H p q r (x X) (y X) (z X)

/-! ## Correction -/

variable [Request] [Design]

section
variable [Moment] [KitSym] [TieSym] (H : Head)

def preKernel (e : Event) (p : ℝ) (X Y Z : V 4) (i : Ix.State) :
    Matrix Ix.State Ix.State ℂ :=
  tieBeam H.q H.e (e.tile.aperture e.k) H.matrix e.k p (X - Y) (Y - Z) i

def preTerm (e : Event) (w : Shade) (p q : ℝ) (x y : Clip) (X : V 4) : Body :=
  fun i => hintegral tvol fun Y => hintegral tvol fun Z =>
    w Y * (sound H q (fastSel q) y Y ⬝ᵥ
      (preKernel H e p X Y Z i *ᵥ sound H p (fastSel p) x Z))

def pre (e : Event) (w : Shade) (p q : ℝ) (x y : Clip) : Signal := by
  classical
  exact if e.tile.Ties e.k p q then
    (2 : ℂ)⁻¹ • (preTerm H e w p q x y + preTerm H e w q p y x)
  else 0

def tied (e : Event) (w : Shade) (p q : ℝ) (x y : Clip) : PaneView :=
  let s := pre H e w p q x y
  display (listen H e.k (stateSel e.k) s) (listen H e.k (connSel H e.k) s)

/-! ## The forms -/

def hears (s t : Signal) : ℂ :=
  hintegral tvol fun X => s X ⬝ᵥ t X

def formA (e : Event) (w : Shade) (p q : ℝ) (x y z : Clip) : ℂ :=
  vote e.k p q • cubic H w e.k p q (plain H e.k x) (plain H p y) (plain H q z) +
    hears (pre H e w p q y z) (sound H e.k (kSel H e.k) x)

def formB (w : Shade) (p q : ℝ) (f : Event) (u : Shade) (r s : ℝ)
    (x y z t : Clip) : ℂ :=
  cubic H w f.k p q (tied H f u r s z t) (plain H p x) (plain H q y)

def formC (e : Event) (w : Shade) (p q : ℝ) (f : Event) (u : Shade) (r s : ℝ)
    (x y z t : Clip) : ℂ :=
  hears (pre H f u r s z t)
    (listen H e.k (bothSel H e.k f.k) (pre H e w p q x y))

end

attribute [irreducible] sound plain listen cubic pre tied

/-! ## Window -/

/-- Model of a tile weight: trigonometric polynomial with frequencies up
to the inverse radius times a subpower. -/
def Window [Scene] (C : Hy Cell) (w : Hy Shade) : Prop :=
  ∃ s : Hy (Finset (Λ 4)), ∃ a : Hy (Λ 4 → ℂ),
    Ev (∀ X, w X = ∑ j ∈ s, a j * osc j X) ∧
    ((∑ j ∈ s, ‖a j‖) ≲[faint] 1) ∧
    (∀ j : Hy (Λ 4), Ev (j ∈ s) → C.R * ‖freq j‖ ≲[faint] 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
