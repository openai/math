module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Core
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wall
public import OAI.MathematicalPhysics.NewtonianGravity.RegMoreDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.SliceDefs

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple

namespace Wedge

variable (m : Wedge)

/-- Ordinary coordinates in split of D (when off both walls). -/
def ordinary (D : Wall) (ρ : ℝ) (z : State) : Pt 2 :=
  ((m.x D ρ z • axis 2 0, m.y D ρ z • axis 2 0),
   (m.x' D ρ z • axis 2 0, m.y' D ρ z • axis 2 0))

/-- Moser coordinates at a wall, in its split. Inner position now reads Q,
inner velocity reads P (inverted momentum), here zero. -/
def atWall (D : Wall) (ρ v : ℝ) : Pt 2 :=
  ((ρ ^ 2 • axis 2 0, (-2 * D.split.k m) • axis 2 0),
   ((m.bStar * v / ρ) • axis 2 0, 0))

def wallPhys (D : Wall) (ρ v : ℝ) : RPt 2 :=
  (sys m 2).write (some D.split) (D.split.change .A m (m.atWall D ρ v))

open Classical in
/-- The corresponding regularized physical point. -/
def toPhys (ρ : ℝ) (z : State) : RPt 2 :=
  if m.Contact .A z then m.wallPhys .A ρ z.v
  else if m.Contact .B z then m.wallPhys .B ρ z.v
  else Split.A.ord m (m.ordinary .B ρ z)

/-- Physical point along the wedge orbit. -/
def along (ρ : ℝ) (z : State) (t : ℝ) : RPt 2 :=
  m.toPhys (ρ * m.R z t) (m.flow z t)

@[simp] theorem along_zero (ρ z) : m.along ρ z 0 = m.toPhys ρ z := by
  rw [along, R_zero, mul_one, flow_zero]

end Wedge

/-- The wedge-to-physical theorem. -/
structure PhysicalSpec : Prop where
  /- The physical point. -/
  good {m : Wedge} {ρ z} : m.Valid z → 0 < ρ →
    (sys m 2).Good (z.q / ρ ^ 2) (m.toPhys ρ z)
  continuous :
    ContinuousOn (fun p : Wedge × ℝ × State => p.1.toPhys p.2.1 p.2.2)
      {p | p.1.Valid p.2.2 ∧ 0 < p.2.1}
  position (D : Wall) {m : Wedge} {ρ z} : m.Valid z → 0 < ρ →
    (Split.A.change D.split m ((sys m 2).phys (m.toPhys ρ z))).1 =
      (m.ordinary D ρ z).1
  rev {m : Wedge} {ρ z} : m.Valid z → 0 < ρ →
    m.toPhys ρ z.rev = revR 2 (m.toPhys ρ z)
  ord (D : Wall) {m : Wedge} {ρ z} : m.Valid z → 0 < ρ → m.Interior z →
    m.ordinary D ρ z ∈ D.split.dom m ∧
    m.toPhys ρ z = D.split.ord m (m.ordinary D ρ z)
  wall {m : Wedge} {D ρ z} : m.Valid z → 0 < ρ → m.Contact D z →
    m.toPhys ρ z = m.wallPhys D ρ z.v ∧ (m.toPhys ρ z).Contact D.split
  ordinary {m : Wedge} {ρ z} : m.Valid z → 0 < ρ →
    ((m.toPhys ρ z).Ordinary ↔ m.Interior z)

  /- Every passage. -/
  pass_iff {m : Wedge} {ρ z h y t} : m.Valid z → 0 < ρ → z.q = h * ρ ^ 2 →
    (Pass m h (m.toPhys ρ z) y t ↔ ∃ s, y = m.along ρ z s ∧ t = m.clock ρ z s)
  /-- Variant with ordinary endpoint. -/
  pass_ord (D : Wall) {m : Wedge} {ρ z h y t} : m.Valid z → 0 < ρ → z.q = h * ρ ^ 2 →
    (y ∈ D.split.dom m ∧ Pass m h (m.toPhys ρ z) (D.split.ord m y) t ↔
      ∃ s, m.Interior (m.flow z s) ∧ y = m.ordinary D (ρ * m.R z s) (m.flow z s) ∧
        t = m.clock ρ z s)

lemma PhysicalSpec.pass (p : PhysicalSpec) {m : Wedge} {ρ z h}
    (hz : m.Valid z) (hρ : 0 < ρ) (hq : z.q = h * ρ ^ 2) (t : ℝ) :
    Pass m h (m.toPhys ρ z) (m.along ρ z t) (m.clock ρ z t) :=
  (p.pass_iff hz hρ hq).mpr ⟨_, rfl, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

/-!
## The middle section at a wall — interface

Through binary contact, in the Moser chart. Extension off collinear
states needed only as a germ. Our plane in this chart sets the axial
component of inverted momentum to zero. Use as first Darboux pair
the transverse components of Q and P. For the outer pair, keep
the position along the positive real axis and transform its radial
Darboux pair to (2 b* R, v), with R square root outer radius.
Solve angular momentum by adjusting outer angular velocity; finally
solve energy by adjusting the axial component of Q, near −2k.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Filter
open scoped Topology ContDiff

namespace Middle

def scale (σ : ℝ) (z : Port 2) : Port 2 :=
  ((z.1.1, σ * z.1.2), (σ * z.2.1, z.2.2))

def mirror (z : Port 2) : Port 2 :=
  (-z.1, z.2)

def rev (z : Port 2) : Port 2 :=
  ((z.1.1, -z.1.2), (z.2.1, -z.2.2))

variable (m : Wedge) (D : Wall)

/-- Moser chart data given a value c for Q along axis. -/
def chart (j : ℝ) (z : Port 2) (c : ℝ) : Pt 2 :=
  let R := z.2.1 / (2 * m.bStar)
  let p := m.bStar * z.2.2 / R
  let g := j - c * z.1.2
  D.split.change .A m
    ((R ^ 2 • axis 2 0, c • axis 2 0 + z.1.1 • axis 2 1),
     (p • axis 2 0 + (g / R ^ 2) • axis 2 1, z.1.2 • axis 2 1))

def Root (h j : ℝ) (z : Port 2) (c : ℝ) : Prop :=
  chart m D j z c ∈ (sys m 2).chartDom (some D.split) ∧
  (sys m 2).K (some D.split) h (chart m D j z c) = 0

def root (h j : ℝ) (z : Port 2) : ℝ :=
  Classical.epsilon fun c =>
    Root m D h j z c ∧ ∀ c', Root m D h j z c' →
      dist c (-2 * D.split.k m) ≤ dist c' (-2 * D.split.k m)

end Middle

/-- Middle slice. -/
@[no_expose] def Wedge.middle (m : Wedge) (D : Wall) (h : ℝ) (u : ℝ × Port 2) : RPt 2 :=
  (sys m 2).write (some D.split) (Middle.chart m D u.1 u.2 (Middle.root m D h u.1 u.2))

theorem Wedge.middle_def (m : Wedge) (D : Wall) (h j : ℝ) (z : Port 2) :
    m.middle D h (j, z) =
      (sys m 2).write (some D.split) (Middle.chart m D j z (Middle.root m D h j z)) := by
  exact Eq.refl _

namespace Middle

/-- Input validity for symmetry rules. -/
structure Valid (m : Wedge) (D : Wall) (h j : ℝ) (z : Port 2) : Prop where
  pos : m.Pos
  x_pos : 0 < z.2.1
  root : Root m D h j z (Middle.root m D h j z)

def family (D : Wall) (u : Vars (Port 2)) : RPt 2 :=
  Wedge.middle u.1 D u.2.1 u.2.2

end Middle

structure MiddleSpec : Prop where
  family {m : Wedge} : m.Pos → ∀ D h j (x : Pair), 0 < x.1 →
    SliceFamilyAt ω (portForm 2) (Middle.family D) (m, h, j, (0, x))
  valid {m : Wedge} : m.Pos → ∀ D h j (x : Pair), 0 < x.1 →
    ∀ᶠ u : Vars (Port 2) in 𝓝 (m, h, j, 0, x), Middle.Valid u.1 D u.2.1 u.2.2.1 u.2.2.2

  axis {m : Wedge} : m.Pos → ∀ D h R v, 0 < R →
    m.middle D h (0, 0, (2 * m.bStar * R, v)) =
      m.toPhys R (m.launch D (h * R ^ 2) v)

  mirror {m D h j z} : Middle.Valid m D h j z →
    m.middle D h (-j, Middle.mirror z) = mapR (flipAxis 2 1) (m.middle D h (j, z))
  rev {m D h j z} : Middle.Valid m D h j z →
    m.middle D h (-j, Middle.rev z) = revR 2 (m.middle D h (j, z))

lemma MiddleSpec.slice (g : MiddleSpec) {m : Wedge} (hm : m.Pos)
    (D h j) {x : Pair} (hx : 0 < x.1) :
    SliceAt ω m h (portForm 2) (m.middle D h) (j, 0, x) :=
  (g.family hm D h j x hx).slice

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
