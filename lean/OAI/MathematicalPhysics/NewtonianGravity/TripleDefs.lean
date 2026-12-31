module

public import OAI.MathematicalPhysics.NewtonianGravity.AngularDefs
public import OAI.MathematicalPhysics.NewtonianGravity.RegDefs
public import OAI.MathematicalPhysics.NewtonianGravity.JacobiDefs
public import Mathlib.Tactic.DeriveFintype
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Triple

open scoped FastNormed FastBox FastBoxCLM

abbrev M := Mass (Fin 3)

/-- Pair of vectors, outer then inner. -/
abbrev Q (d : ℕ) := V d × V d

/-- Positions and velocities. -/
abbrev Pt (d : ℕ) := Q d × Q d

open ContinuousLinearMap

/-- Euclidean pairing of configurations. -/
def pairing (d : ℕ) : Symp.Bil (Q d) :=
  Symp.prodForm (innerSL ℝ) (innerSL ℝ)

/-- Symplectic form. -/
def form (d : ℕ) : Symp.Bil (Pt d) :=
  Symp.ofPairing (pairing d)

variable {d d' : ℕ}

/-- Kinetic energy. -/
def K (v : Q d) : ℝ := (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / 2

/-- Angular momentum. -/
def J (z : Pt d) : Biv d :=
  wedge z.1.1 z.2.1 + wedge z.1.2 z.2.2

/-- Apply a spatial linear map to both configuration vectors. -/
def mapQ (f : V d →L[ℝ] V d') : Q d →L[ℝ] Q d' :=
  prodMap f f

/-- Apply a spatial linear map to the phase point. -/
def mapPt (f : V d →L[ℝ] V d') : Pt d →L[ℝ] Pt d' :=
  prodMap (mapQ f) (mapQ f)

/-- Time reversal. -/
def rev (d : ℕ) : Pt d →L[ℝ] Pt d :=
  prodMap (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _)

/-- Scale positions and velocities. -/
def scale (a b : ℝ) : Pt d →L[ℝ] Pt d :=
  prodMap (a • ContinuousLinearMap.id ℝ _) (b • ContinuousLinearMap.id ℝ _)

/-- Projection to the outer pair. -/
def outer (d : ℕ) : Pt d →L[ℝ] (V d × V d) :=
  prodMap (fst ℝ _ _) (fst ℝ _ _)

/-- Projection to the inner pair. -/
def binary (d : ℕ) : Pt d →L[ℝ] (V d × V d) :=
  prodMap (snd ℝ _ _) (snd ℝ _ _)

/-- Choice of binary. A: 01. B: 12. C: 02. -/
inductive Split
  | A
  | B
  | C
  deriving DecidableEq

instance : Fintype Split where
  elems := ⟨[Split.A, .B, .C], by simp⟩
  complete a := by cases a <;> simp

namespace Split

def a : Split → Fin 3
  | A => 0
  | B => 1
  | C => 0

def b : Split → Fin 3
  | A => 1
  | B => 2
  | C => 2

def c : Split → Fin 3
  | A => 2
  | B => 0
  | C => 1

/-- Orientation sign of the outer coordinate. -/
def sign : Split → ℝ
  | A => 1
  | B => -1
  | C => 1

variable (s : Split)

/-- Binary mode. -/
def yMode : Mode (Fin 3) :=
  Mode.pair s.a s.b (by cases s <;> decide)

/-- Exterior mode oriented towards c. -/
def forwardMode : Mode (Fin 3) where
  left := {s.a, s.b}
  right := {s.c}
  left_nonempty := Finset.insert_nonempty _ _
  right_nonempty := Finset.singleton_nonempty _
  disjoint := by
    rw [Finset.disjoint_singleton_right]
    cases s <;> decide

/-- Exterior mode with our chosen orientation. -/
def xMode : Mode (Fin 3) :=
  if s = B then s.forwardMode.flip else s.forwardMode

/-- Kepler coefficient of the binary. -/
def k (m : M) : ℝ := m s.a * m s.b * Real.sqrt (s.yMode.red m)

/-- Outer Kepler coefficient. -/
def kappa (m : M) : ℝ :=
  (m s.a + m s.b) * m s.c * Real.sqrt (s.xMode.red m)

/-- Read Jacobi vectors in split s from particle positions or velocities. -/
def readQ (m : M) : Config (Fin 3) d →L[ℝ] Q d :=
  ContinuousLinearMap.prod (s.xMode.read m) (s.yMode.read m)

/-- Centered particle positions or velocities from split s. -/
def writeQ (m : M) : Q d →L[ℝ] Config (Fin 3) d :=
  (s.xMode.write m).comp (fst ℝ _ _) + (s.yMode.write m).comp (snd ℝ _ _)

/-- Change configuration coordinates from split s to split t. -/
def changeQ (t : Split) (m : M) : Q d →L[ℝ] Q d :=
  (t.readQ m).comp (s.writeQ m)

def read (m : M) : Phase (Fin 3) d →L[ℝ] Pt d :=
  prodMap (s.readQ m) (s.readQ m)

def write (m : M) : Pt d →L[ℝ] Phase (Fin 3) d :=
  prodMap (s.writeQ m) (s.writeQ m)

/-- Change phase coordinates from split s to split t. -/
def change (t : Split) (m : M) : Pt d →L[ℝ] Pt d :=
  prodMap (s.changeQ t m) (s.changeQ t m)

/-- Configuration domain. -/
def domQ (m : M) : Set (Q d) :=
  {q | ∀ t, (s.changeQ t m q).2 ≠ 0}

/-- Ordinary phase domain. -/
def dom (m : M) : Set (Pt d) :=
  {z | z.1 ∈ s.domQ m}

/-- Positive Newtonian potential. -/
def U (m : M) (q : Q d) : ℝ :=
  ∑ t : Split, t.k m / ‖(s.changeQ t m q).2‖

/-- Tidal term in the Hamiltonian. -/
def tide (m : M) (q : Q d) : ℝ :=
  s.kappa m / ‖q.1‖ -
    ∑ t ∈ Finset.univ.erase s, t.k m / ‖(s.changeQ t m q).2‖

/-- Hamiltonian. -/
def H (m : M) (z : Pt d) : ℝ := K z.2 - s.U m z.1

/-- Acceleration. -/
def accel (m : M) (q : Q d) : Q d :=
  ∑ t : Split,
    let y := (s.changeQ t m q).2
    t.changeQ s m (0, (-t.k m / ‖y‖ ^ 3) • y)

/-- Newton field. -/
def vec (m : M) (z : Pt d) : Pt d :=
  (z.2, s.accel m z.1)

def reg (m : M) (d : ℕ) : RegSys Split d (Pt d) where
  proj t := (binary d).comp (s.change t m)
  inj t := (t.change s m).comp (prodMap (inr ℝ _ _) (inr ℝ _ _))
  k t := t.k m
  dom := Set.univ
  h0 z := K z.2
  pois := (form d).inverse

/-- Regularized passage z → z', signed physical time r, ordinary endpoints.
For passages with possibly nonordinary endpoints use `(s.reg m d).Pass`. -/
def Pass (m : M) (r : ℝ) (z z' : Pt d) : Prop :=
  (s.reg m d).PassOrd z z' r

end Split

/-! ## Units -/

/-- Choice of mass and velocity units. Length and time units are derived from the
condition that the gravitational constant stays one. -/
abbrev Scale := ℝ × ℝ

namespace Scale

variable (u : Scale)

def mass : ℝ := u.1
def speed : ℝ := u.2
def Pos : Prop := 0 < u.mass ∧ 0 < u.speed
def length : ℝ := u.mass / u.speed ^ 2
def time : ℝ := u.mass / u.speed ^ 3
def action : ℝ := u.mass ^ 2 / u.speed
def energy : ℝ := u.mass * u.speed ^ 2
def pos : ℝ := Real.sqrt u.mass * u.length
def vel : ℝ := Real.sqrt u.mass * u.speed
def inverse : Scale := (u.mass⁻¹, u.speed⁻¹)

/-- Convert a reduced phase point expressed in units u back to physical:
multiply Jacobi positions by u.pos and velocities by u.vel.
Mass arguments in the two systems must likewise be related by factor u.mass. -/
def pt : Pt d →L[ℝ] Pt d :=
  scale u.pos u.vel

end Scale

/-- Ambient space for regularized points. -/
abbrev RPt (d : ℕ) := RegPoint Split (Pt d)

/-- Regularized system in the default split. -/
abbrev sys (m : M) (d : ℕ) := Split.A.reg m d

/-- Passage between regularized points (split A) in signed physical time. -/
def Pass (m : M) (h : ℝ) (x y : RPt d) (t : ℝ) : Prop :=
  (sys m d).Pass h x y t

/-- Embed ordinary state (given in split s) to regularized state in split A. -/
def Split.ord (s : Split) (m : M) (z : Pt d) : RPt d :=
  (sys m d).ofOrd (s.change .A m z)

/-- Extended angular momentum. Weighted average of the ordinary formula
in the charts (the formula with inverted variables gives the same answer). -/
def regJ (x : RPt d) : Biv d :=
  (∑ c, x.wt c ^ 2)⁻¹ • ∑ c, J (x c).2

/-- Extension of the symplectic form. For use along plots;
not asserting e.g. ambient nondegeneracy. -/
abbrev regForm (d : ℕ) : RPt d → Symp.Bil (RPt d) :=
  RegPoint.form (form d)

/-- Map each chart component, keeping the weights. -/
def mapCharts (f : Pt d →L[ℝ] Pt d') : RPt d →L[ℝ] RPt d' :=
  pi (fun c => (prodMap (ContinuousLinearMap.id ℝ ℝ) f).comp (proj c))

/-- Action used for rotations, reflections and inclusions. -/
def mapR (f : V d →L[ℝ] V d') : RPt d →L[ℝ] RPt d' :=
  mapCharts (mapPt f)

/-- Time reversal. -/
def revR (d : ℕ) : RPt d →L[ℝ] RPt d :=
  mapCharts (rev d)

/-!
## Triple: unit conversion on regularized points

The unit conversion map `Scale.pt` commutes appropriately with the
momentum-inversion chart. Here we define the resulting map on chart
coordinates, and linear extension to the ambient space of regularized points.
`dilation σ` gives Newton similarity with prescribed action factor σ.
-/

namespace Scale

variable (u : Scale)

/-- Change of chart variables, in split A. -/
def chart (m : M) : Option Split → Pt d →L[ℝ] Pt d
  | none => u.pt
  | some s =>
    u.pt + ((sys m d).inj s).comp
      ((prodMap ((u.pos * u.vel ^ 2 - u.pos) • 1) ((u.vel⁻¹ - u.vel) • 1)).comp
        ((sys m d).proj s))

/-- Factor on weight in ambient coordinates for regularization. -/
def factor : Option Split → ℝ
  | none => u.pos ^ 3
  | some _ => u.pos ^ 11 * u.vel ^ 2

/-- Unit conversion on regularized points. For masses m in units u,
i.e. physical masses `u.mass • m`. -/
def rpt (m : M) : RPt d →L[ℝ] RPt d :=
  pi (fun c => u.factor c • (prodMap 1 (u.chart m c)).comp (proj c))

end Scale

/-- Dilation: lengths σ², velocities σ⁻¹, time σ³. Use with σ > 0. -/
def dilation (σ : ℝ) : Scale := (1, σ⁻¹)

end OAI.MathematicalPhysics.NewtonianGravity.Triple

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed FastBox FastBoxCLM

variable {d : ℕ}

open scoped RealInnerProductSpace

/-- Second remainder for the inverse norm.

`1/‖x + σ y‖ = 1/‖x‖ - σ ⟪x,y⟫/‖x‖³ + σ² invNormRem σ x y`

when both lengths are nonzero. Written by rationalization so the coefficient
function uses only elementary operations, even at `σ = 0`. -/
def invNormRem (σ : ℝ) (x y : V d) : ℝ :=
  let r := ‖x‖
  let R := ‖x + σ • y‖
  ⟪x, y⟫ * (2 * ⟪x, y⟫ + σ * ⟪y, y⟫) * (R + 2 * r) /
    (r ^ 3 * R * (R + r) ^ 2) - ⟪y, y⟫ / (r * R * (R + r))

namespace Triple

open ContinuousLinearMap

/-- Scale just the outer position. -/
def shrink (σ : ℝ) : Pt d →L[ℝ] Pt d :=
  prodMap (prodMap (σ • 1) 1) 1

/-- Scale the full outer pair. -/
def outerScale (σ : ℝ) : Pt d →L[ℝ] Pt d :=
  prodMap (prodMap (σ • 1) 1) (prodMap (σ • 1) 1)

/-- Pulled-forward form under `shrink σ`, for `σ ≠ 0`. -/
def remoteForm (σ : ℝ) (d : ℕ) : Symp.Bil (Pt d) :=
  Symp.pull (form d) (shrink σ⁻¹)

namespace Split

variable (s : Split)

/-- Unweighted, outward-oriented external vector. -/
def outerDelta (m : M) (x : V d) : V d :=
  (s.sign / Real.sqrt (s.xMode.red m)) • x

/-- Particle i's offset from the binary center (for i = a or b). -/
def offset (m : M) (y : V d) (i : Fin 3) : V d :=
  s.yMode.write m y i

/-- Scaled physical gap c minus binary label i (i = a or b). -/
def gap (m : M) (σ : ℝ) (q : Q d) (i : Fin 3) : V d :=
  s.outerDelta m q.1 - σ • s.offset m q.2 i

def outerU (m : M) (σ : ℝ) (q : Q d) : ℝ :=
  m s.a * m s.c / ‖s.gap m σ q s.a‖ + m s.b * m s.c / ‖s.gap m σ q s.b‖

/-- Away from zero denominators, `outerU = κ/‖X‖ + σ² outerRem`; note sign is **potential**,
not Hamiltonian. For σ > 0 the physical exterior potential `σ outerU` has third-order error. -/
def outerRem (m : M) (σ : ℝ) (q : Q d) : ℝ :=
  m s.a * m s.c * invNormRem σ (s.outerDelta m q.1) (-s.offset m q.2 s.a) +
  m s.b * m s.c * invNormRem σ (s.outerDelta m q.1) (-s.offset m q.2 s.b)

/-- Noncollision domain for the exterior potentials. -/
def outerDom (m : M) (σ : ℝ) : Set (Q d) :=
  {q | s.gap m σ q s.a ≠ 0 ∧ s.gap m σ q s.b ≠ 0}

/-- Particle positions multiplied by σ, when `σ > 0`. -/
def remotePos (m : M) (σ : ℝ) : Q d →L[ℝ] Config (Fin 3) d :=
  (s.writeQ m).comp (prodMap 1 (σ • 1))

/-- Remote system, regularized only at contact within the binary.
Physical time, same as unscaled. -/
def remote (m : M) (σ : ℝ) (d : ℕ) : RegSys Unit d (Pt d) where
  proj _ := binary d
  inj _ := prodMap (inr ℝ _ _) (inr ℝ _ _)
  k _ := s.k m
  dom := {z | z.1 ∈ s.outerDom m σ}
  h0 z := K z.2 - σ * s.outerU m σ z.1
  pois := (outerScale σ).comp (form d).inverse

end Split
end Triple
end OAI.MathematicalPhysics.NewtonianGravity
