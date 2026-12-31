module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cor.Rectangle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Obstruct.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Enclosed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchFlipData

/-!
# The diamond with independent radiation

Geometry behind the diagonal input (scope here is
the properties invoked, *not* the rest of PRS VI.A.2).

* `Diamond`: family of diamonds, including unfilled singular examples
  and dense regulars.
* `Diamond.Record`: the properties of the family and the link to a
  `Cor.Canvas`. In particular the canvas metrics are the actual
  two-sided physical diamonds with their marked Bondi news depending
  on each side's label and giving exactly the signals of the canvas.
  Each labeled puncture really is singular. And each regular parameter
  supplies a tangent experiment giving *both* its signals.
* `Capsule`: such a family exists.

Wings use outward time (past = `false`). The full chart on ℝ⁴ uses
*time toward the future*. On each wing we display also a completion
chart as in `CapWing`: smooth through the closed null face and with a
common exact mass-one static end. In those charts the Bondi markings
are pinned as in the tangent theorem. We use unit-mass measurements
throughout. And we display also fields in the closed cylinder
coordinates (including exact end convention, and the maps between
all these coordinate systems).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace ADS
open scoped Topology ContDiff Matrix.Norms.Elementwise

def Subpower {X : Type} (g : X → V 4 → Mat 4 4) : Prop :=
  ∀ j : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, ∀ᶠ z : V 4 in 𝓝[≠] 0, ∀ x,
      ‖z‖ ^ ((j : ℝ) + δ) * ‖iteratedFDeriv ℝ j (g x) z‖ ≤ C ∧
      ‖z‖ ^ ((j : ℝ) + δ) * ‖iteratedFDeriv ℝ j (fun y => (g x y)⁻¹) z‖ ≤ C ∧
      ‖z‖ ^ δ * |((g x z)⁻¹ 0 0)⁻¹| ≤ C

/-- A family, in a common global physical chart, retaining on each
side a closed conformal wing and a smooth identification. -/
structure Diamond (X : Type) where
  regular : Set X
  label : Pair → X
  g : X → V 4 → Mat 4 4
  data : X → Data
  R : ℝ
  cap : Bool → X → CapWing
  psi : Bool → X → V 4 → V 4

namespace Diamond

variable {X : Type} (D : Diamond X)

def box (b : Bool) (x : X) : Box :=
  let w := D.cap b x
  ⟨w.area D.R, D.R, w.c, w.v, 0, 0⟩

/-- Uses extrinsic angular slots. -/
def news (b : Bool) (x : X) := (D.box b x).news

def seed (x : X) : AFSeed :=
  ⟨D.data x, D.R⟩

def resolution (x : X) : Cor.Resolution :=
  { g := Lor.ofSlice (D.g x)
    F := fun b => Tangent.radiation (D.news b x)
    E := (D.seed x).experiment }

/-- Smooth quiet box in direction `b`. -/
def Quiet (b : Bool) (x : X) : Prop :=
  let w := D.cap b x
  Quiet.Past ∞ 1 D.R (if b then D.data x else (D.data x).flipK)
    w.c w.K w.v

structure Record [TopologicalSpace X] (C : Cor.Canvas) : Prop where
  dense : Dense D.regular
  continuous : Continuous D.label
  marking : C.σ = tx 0
  -- Physical diamonds
  metrics (i) : C.g i = Lor.ofSlice (D.g (D.label i))
  singular (i) : ¬ Obstruct.Removable (D.g (D.label i))
  sliced (x z) : z ≠ 0 ∨ x ∈ D.regular → Sliced (D.g x z)
  smooth (x z) : z ≠ 0 ∨ x ∈ D.regular → ContDiffAt ℝ ∞ (D.g x) z
  ricci (x z) : z ≠ 0 ∨ x ∈ D.regular → Coord.ricci (D.g x) z = 0
  tends (x z) : z ≠ 0 → TendsCAt ∞ (𝓝 x) D.g (D.g x) z
  subpower : Subpower D.g
  data (x y) : y ≠ 0 ∨ x ∈ D.regular →
    (Lor.ofSlice (D.g x)).data C.σ y = D.data x y
  static (x) : (D.data x).StaticEnd 1 D.R
  -- Closed wings
  sound (b x) : (D.cap b x).Sound D.R
  sweep (b) : CapWing.Sweep (D.cap b) D.R
  shows (b x) :
    (D.cap b x).Shows D.R (Coord.pullback (orient b) (D.g x)) (D.psi b x)
  smooth_psi (b x) (p : V 4) : 0 ≤ p 0 → Through (D.psi b) x p
  closed : Gauge.Enclosed D.R D.regular D.g D.cap D.psi
  -- Marked radiation
  marked (b x) : Marked (D.box b x)
  finite (b x z) : sp z ≠ 0 →
    TendsCAt ∞ (𝓝 x) (D.news b) (D.news b x) z
  reciprocal (b) : Compactifies (D.news b)
  pair (b : Bool) (i j : Pair) : i b = j b → ∀ z, sp z ≠ 0 →
    D.news b (D.label i) z = D.news b (D.label j) z
  radiation (b) (i : Pair) :
    C.F b (i b) = Tangent.radiation (D.news b (D.label i))
  polynomial (b : Bool) (n : ℕ) : ∃ p : MvPolynomial Dial ℝ, ∀ i,
    p.eval (readout (D.news b (D.label i))) = (i b n).val
  -- Regular diamonds and smooth resolutions
  arrives (b x) :
    x ∈ D.regular → (D.cap b x).Arrives D.R b (D.g x) (D.psi b x)
  quiet (b x) : x ∈ D.regular → D.Quiet b x
  admissible (x) : x ∈ D.regular → (D.seed x).Admissible
  valid (x) : x ∈ D.regular → (D.resolution x).Valid C.σ
  resolves (i) : ∃ u : ℕ → X, (∀ n, u n ∈ D.regular) ∧
    Tendsto u atTop (𝓝 (D.label i)) ∧ C.Resolves i (D.resolution ∘ u)

end Diamond

def Capsule (C : Cor.Canvas) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (_ : MetrizableSpace X) (D : Diamond X), D.Record C

/-- Diamond theorem. -/
class RectangleAPI : Prop where
  result : ∃ C : Cor.Canvas, Capsule C ∧ C.Input

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
