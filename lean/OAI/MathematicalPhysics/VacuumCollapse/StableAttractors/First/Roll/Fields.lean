module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Patch
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

-- end internal

/-!
# Cylinder fields

Characteristic propagation from each launch. We use a terminal cutoff so
that the flow need only be estimated out to time `±1`. Support is inherited
from a tube of characteristics comfortably inside the true region, so we
need not extend the metric globally or through the puncture.

Public definitions (from "Fields" section below): `zone` (cutoffs),
`seed` (support tube), `plateau`, `correct`, `amp`, `damp`, `patchAmp`,
`atPatch`, `term` and `density`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll

open Set
open scoped Accelerate FastAdditive

set_option autoImplicit false

@[expose] public def commutator {ι : Type} [Fintype ι] (K M : ι → ι → ℝ) : ι → ι → ℝ :=
  fun i j => ∑ l, (K i l * M l j - M i l * K l j)

-- begin internal

/-! ## Cutoffs -/

open SmoothStep

def cap (a b x : ℝ) := 1 - step (a^2) (b^2) (x^2)

def inner [Trial] (r : ℝ) := (bank^8)⁻¹ / r

def edge (k : ℕ) : ℝ := 2 - ((k+1 : ℕ) : ℝ)⁻¹

def terminal (t : ℝ) := cap (1/2) (3/4) t

/-! ## Characteristics -/

section

variable [Trial]

def time (p : P) : ℝ := p.1 0

/-- Evaluate characteristic through p at cylinder time t. -/
def along (g : Met) (p : P) (t : ℝ) : P :=
  Ode.flow (fun _ => ham g) (time p) t p

/-- The characteristic from p reaches time t through the regular locus
of the vector field (cf. `Ode.Flows`). -/
def Good (g : Met) (p : P) (t : ℝ) :=
  Ode.Flows (fun _ => ham g) (time p) t p

def weight (p : P) := w p.1

def event (p : P) := pun p.1

def radius (p : P) := len (event p)

def pos (p : P) := y p.1

end

/-! ## Launch clock -/

section

variable [Trial]

def launchT : Chunk → ℝ
  | .center => 0
  | .right => iq (d/4)
  | .left => iq (-(d/4))

def Chunk.sign : Chunk → ℝ
  | .center => 0
  | .right => 1
  | .left => -1

/-- Argument of the ramp: signed asinh-time, or constant on center. -/
def knob (j : Chunk) (t : ℝ) : ℝ :=
  j.sign * (T*t) + (if j = .center then d else 0)

/-- Time mask: in each chunk, combines terminal cutoff with ramp-up.
The center has no ramp-up; the others go out along one time direction only. -/
def hood (j : Chunk) (t : ℝ) := terminal t * step (d*0.25) (d*0.3) (knob j t)

end

/-! ## Propagation plans: launch and track -/

/-- Chunk and target frequency radius. -/
structure Plan where
  chunk : Chunk
  scale : ℝ
  one_le : 1 ≤ scale

namespace Plan

def band (j : Chunk) (r : ℝ) : Plan := ⟨j, max 1 r, le_max_left _ _⟩

/-- Central plan for the radiation tube. -/
def core : Plan := ⟨.center, 1, le_rfl⟩

variable [Trial]

def limit (z : Plan) := bank^100 * z.scale

def start (z : Plan) := launchT z.chunk

def outward (z : Plan) : Set ℝ :=
  match z.chunk with
  | .center => univ
  | .right => Ici z.start
  | .left => Iic z.start

def window (z : Plan) := Icc (-1) 1 ∩ z.outward

/-- Box of launch points. -/
def box (z : Plan) : Set P :=
  {p | time p = z.start ∧ radius p ∈ Icc (d/16) (16*bank) ∧ len p.2 ∈ Icc z.limit⁻¹ z.limit}

/-- Propagate the box across the window. -/
def track (z : Plan) (g : Met) : Set P :=
  {p | time p ∈ z.window ∧ Good g p z.start ∧ along g p z.start ∈ z.box}

end Plan

/-! ## Propagation formula -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Trial] (z : Plan) (g : Met) (A : P → E →L[ℝ] E) (l f : P → E)

def source (p : P) : E := (weight p)⁻¹ • f p

def U (p : P) (s t : ℝ) := Ode.prop (A ∘ along g p) s t

/-- Solve along the ray through p, after dividing out the weight. -/
def formula (p : P) (t : ℝ) : E :=
  U g A p z.start t (l (along g p z.start)) +
    ∫ r in z.start..t, U g A p r t (source f (along g p r))

open Classical in
/-- Solution by Duhamel along characteristics, multiplied by time mask.
Launch value (before applying mask) is `l` times the weight, which absorbs
the damping coefficient. Target equation: `transport a = f + A a`. -/
def cut (p : P) : E :=
  hood z.chunk (time p) •
    if Good g p z.start then weight p • formula z g A l f p (time p)
    else 0

end

/-! ## Launch profiles and matrix action -/

def gate (a b r : ℝ) := (1 - cap a (2*a) r) * cap ((1/2)*b) b r

section

variable [Trial]

def launchPlateau (z : Plan) (p : P) :=
  gate (d/16) (16*bank) (radius p) * gate z.limit⁻¹ z.limit (len p.2)

def launch (β : GasDir) (p : P) : ℝ :=
  let ξ := u p.1 • p.2
  u p.1 * DSS.χ (y p.1) * β (y p.1) ξ * Red.window (len ξ)

end

abbrev Sq (ι : Type) := ι → ι → ℝ

/-- Negative bracket. -/
def actionB {ι : Type} [Fintype ι] : Sq ι →L[ℝ] Sq ι →L[ℝ] Sq ι :=
  let m : Sq ι →ₗ[ℝ] Sq ι →ₗ[ℝ] Sq ι := LinearMap.mul ℝ (Matrix ι ι ℝ)
  (m.flip - m).toContinuousBilinearMap

def action {ι : Type} [Fintype ι] (K : Sq ι) : Sq ι →L[ℝ] Sq ι :=
  actionB K

-- end internal

/-! ## Fields -/

/-- Spatial and temporal zone cutoff; nested sequence. -/
public def zone [Trial] (k : ℕ) (z : X 4) : ℝ := /-impl-/
  let a := edge (2*k+1)
  let b := edge (2*k+2)
  cap a b (z 0) * cap a b (len z.tail) *
    (1 - cap (inner b) (inner a) (u z))

/-- Tube from an annulus of central launch points, with ample frequency
margin for the amplitude construction. -/
public def seed [Trial] (g : Met) : Set P := /-impl-/
  Plan.core.track g

/-- Transported plateau for a chunk and a chosen frequency radius. -/
public def plateau [Trial] (g : Met) (j : Chunk) (b : ℝ) : P → ℝ := /-impl-/
  cut (.band j b) g 0 (launchPlateau (.band j b)) 0

/-- Solve inhomogeneous matrix transport with commutator, given skew coefficient
and source. Used for the higher-order beam correction. -/
public def correct [Trial] {ι : Type} [Fintype ι] (g : Met) (K F : P → ι → ι → ℝ) :
    P → ι → ι → ℝ := /-impl-/
  cut .core g (action ∘ K) 0 F

/-- Radiation amplitude. -/
public def amp [Trial] (g : Met) (β : GasDir) : P → ℝ := /-impl-/
  cut .core g 0 (launch β) 0

-- begin internal

/-- Minimal regularity for metric variations. -/
def reg1 (g : Met) : Prop := ∀ x, x ≠ 0 → CAt 1 g x

def kick [Trial] (g : Met) (β : GasDir) (d : Met) := -dtransport g d (amp g β)

def raw [Trial] (g : Met) (β : GasDir) (j : Met × GasDir) : P → ℝ :=
  cut .core g 0 (launch j.2) (kick g β j.1)

-- end internal

/-- Amplitude variation. Extend algebraically, to ease multilinearity
on total inputs. -/
public def damp [Trial] (g : Met) (β : GasDir) : Met × GasDir →ₗ[ℝ] (P → ℝ) := /-impl-/
  Hamel.extend (raw g β) (fun j => reg1 j.1)

/-! ## Patching -/

@[expose] public section

variable [Trial]

/-- Total amplitude (base plus variation) on a given patch. -/
def patchAmp (b j : Cell) (i : ℤ) : P → ℝ :=
  amp (DSS.patch i b.g) (DSS.patch i b.β) +
  damp (DSS.patch i b.g) (DSS.patch i b.β)
    (DSS.patch i j.g, DSS.patch i j.β)

/-- To cylinder coordinates for a given patch. -/
def atPatch (i : ℤ) : X 4 → X 4 :=
  DSS.patch (-i) back

/-- The scalar density contribution. -/
def term (r : P → ℝ) (i : ℤ) (x : X 4) (ξ : X 3) : ℝ :=
  let z := atPatch i x
  (r (z, (u z)⁻¹ • ξ) / u z) ^ 2

/-- Aggregate ray density, in normalized frequency variables.
Second cell argument is a variation. -/
def density (b j : Cell) : Br :=
  fun x ξ => ∑' i : ℤ, term (patchAmp b j i) i x ξ

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll
