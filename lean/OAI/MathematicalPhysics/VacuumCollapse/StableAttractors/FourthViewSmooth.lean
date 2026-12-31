module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Interp -- internal
import Mathlib.Analysis.Calculus.BumpFunction.Normed -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

-- internal

/-!
# Smoothing and extension operators

See Conv.1 and ETests.2. Public interface: `fog`, `BlurWindow`, `Harbor`,
`K.smoke`, `K.blur`.

Extension from regular domains (harbors) uses the CK extension;
see the module Extension.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory

variable {d : ℕ}

-- begin internal

namespace Paint

def spot (d : ℕ) : ContDiffBump (0 : X d) :=
  ⟨1/8, 1/4, by norm_num, by norm_num⟩

/-- Unit-mass smooth kernel near the origin. -/
def dye (d : ℕ) : X d → ℝ :=
  (spot d).normed volume

def mark (s : Set (X d)) (r : ℝ) : X d → ℝ :=
  (Metric.thickening (3*r/2) s).indicator (fun _ => (1:ℝ))

end Paint

open Paint

-- end internal

/-- Smooth cutoff, equal to one within `r` of `s` and zero outside `2*r`
(assuming `0 < r`). -/
public def fog (s : Set (X d)) (r : ℝ) (x : X d) : ℝ := /-impl-/
  ∫ y, dye d y * mark s r (x + r • y)

@[expose] public section

/-- Where to sample when smoothing on a domain. -/
structure BlurWindow (d : ℕ) where
  v : X d
  a : ℝ
  deriving Inhabited

namespace BlurWindow

def Valid (w : BlurWindow d) : Prop :=
  ‖w.v‖ ≤ 1 ∧ 0 < w.a ∧ w.a ≤ 1

/-- Unscaled shifts at which the kernel samples. -/
def stencil (w : BlurWindow d) : Set (X d) :=
  {y | ∃ t ∈ Set.Icc (1/2:ℝ) 1, ∃ u, dist u w.v ≤ w.a ∧ y = t • u}

/-- Omnidirectional, samples within the unit ball. -/
def omni : BlurWindow d :=
  ⟨0, 1⟩

/-- Samples in the past along the time axis. -/
def back : BlurWindow (d+1) :=
  ⟨X.cons (-1/2) 0, 1/4⟩

end BlurWindow

/-- Valid with subpower aperture loss. -/
def Scale.Blurry (K : Scale) (w : ℋ (BlurWindow d)) : Prop :=
  Ev w.Valid ∧ K.Lo 0 w.a

end

-- begin internal

namespace Paint

/-- Dilation factors in [1/2,1] for extrapolation to 0. -/
def tick {n : ℕ} (i : Fin (n+1)) : ℝ := (1 + Poly.node n i)/2

def charge {n : ℕ} : Fin (n+1) → ℝ := Poly.weight tick 0

def fee (n : ℕ) : ℝ := ∑ i : Fin (n+1), |charge i|

/-- Extrapolate to slowly growing degree to enforce all fixed moments. -/
def degree (K : Scale) [Cur] : ℕ :=
  Nat.findGreatest (fun n => fee n ≤ Real.log K.val) ⌊Real.log K.val⌋₊

/-- Transport the dye to t times (a • y + v). -/
def stamp (w : BlurWindow d) (t : ℝ) (y : X d) : ℝ :=
  ((t*w.a)^d)⁻¹ * dye d (w.a⁻¹ • (t⁻¹ • y - w.v))

end Paint

-- end internal

/-- Smooth kernel of mass 1 extrapolating from the sampling window to
the origin through arbitrarily many moments (for valid windows). -/
public def Scale.smoke (K : Scale) [Cur] (w : BlurWindow d) (y : X d) : ℝ := /-impl-/
  ∑ i : Fin (degree K + 1), charge i * stamp w (tick i) y

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] public section

/-- Smooth at scale `h`, sampling `f` at points `x + h • y` with `y`
in the stencil. -/
def Scale.blur (K : Scale) [Cur] (w : BlurWindow d) (h : ℝ) (f : X d → F)
    (x : X d) : F :=
  ∫ y, K.smoke w y • f (x + h • y)

/-- Domain data for extension. Use `past := some 0` for causal extension. -/
structure Harbor (d : ℕ) where
  D : Set (X d)
  δ : ℝ
  past : Option (Fin d) := none
  deriving Inhabited

namespace Harbor

def Allows (H : Harbor d) (x v : X d) : Prop :=
  InwardAt H.D x v H.δ ∧ ∀ i ∈ H.past, v i ≤ -H.δ

structure Valid (H : Harbor d) : Prop where
  closed : IsClosed H.D
  pos : 0 < H.δ
  le_one : H.δ ≤ 1
  allows (x : X d) : x ∈ H.D → ∃ v : X d, ‖v‖ ≤ 1 ∧ H.Allows x v

/-- Stencil for evaluating the extension at `x`. -/
def picks (H : Harbor d) (x : X d) : Set (X d) :=
  {y | y ∈ H.D ∧ dist y x ≤ H.δ ∧ ∀ i ∈ H.past, y i ≤ x i}

end Harbor

/-- Valid harbor with subpower aperture loss. -/
def Scale.Safe (K : Scale) (H : ℋ (Harbor d)) : Prop :=
  Ev H.Valid ∧ K.Lo 0 H.δ

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
