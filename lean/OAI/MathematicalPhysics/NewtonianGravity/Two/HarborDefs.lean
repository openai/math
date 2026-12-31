module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.SliceDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.CrossDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Filter Symp Triple
open scoped Real Topology ContDiff

namespace Port
open ContinuousLinearMap

def incl : Port 2 →L[ℝ] Port 3 :=
  prodMap Center.incl (.id ℝ Pair)

def rev (d : ℕ) : Port d →L[ℝ] Port d :=
  prodMap (Center.rev d) ((fst ℝ ℝ ℝ).prod (-snd ℝ ℝ ℝ))

def meridian (d : ℕ) : Port d →L[ℝ] Port d :=
  prodMap (Center.meridian d) (.id ℝ Pair)

def equator (d : ℕ) : Port d →L[ℝ] Port d :=
  prodMap (Center.equator d) (.id ℝ Pair)

end Port

/-- A system of incoming and outgoing ports, smooth jointly in parameters. The
`future` side is the outlet. -/
structure Harbor where
  split : Split
  safe : ∀ d, M → ℝ → ℝ × Port d → Prop
  shore : ∀ d, Side → M → ℝ → ℝ × Port d → RPt d
  /-- Wind duration starting at given outlet label (only for wind ports). -/
  duration : ∀ d, Vars (Port d) → ℝ
  isOpen_safe (d : ℕ) : IsOpen {x : Vars (Port d) | safe d x.1 x.2.1 x.2.2}
  section_law : ∀ {d m h u}, safe d m h u → ∀ dir, SliceFamilyAt ∞ (portForm d)
    (fun x => shore d dir x.1 x.2.1 x.2.2) (m, h, u)
  safe_incl : ∀ {m h j w},
    safe 3 m h (j, Port.incl w) ↔ j ≠ 0 ∧ safe 2 m h (j, w)
  safe_area : ∀ {m h u}, safe 3 m h u → |Center.area 3 u.2.1| < |u.1|
  safe_rev : ∀ {d m h u}, safe d m h u → safe d m h (-u.1, Port.rev d u.2)
  safe_meridian : ∀ {d m h u}, safe d m h u → safe d m h (-u.1, Port.meridian d u.2)
  safe_equator : ∀ {d m h u}, safe d m h u → safe d m h (u.1, Port.equator d u.2)
  shore_incl : ∀ {m h j w}, safe 3 m h (j, Port.incl w) → ∀ dir,
    shore 3 dir m h (j, Port.incl w) = mapR planeIncl (shore 2 dir m h (j, w))
  shore_rev : ∀ {d m h u}, safe d m h u → ∀ dir,
    shore d (Side.flip dir) m h (-u.1, Port.rev d u.2) = revR d (shore d dir m h u)
  shore_meridian : ∀ {d m h u}, safe d m h u → ∀ dir,
    shore d dir m h (-u.1, Port.meridian d u.2) = mapR (flipAxis d 1) (shore d dir m h u)
  shore_equator : ∀ {d m h u}, safe d m h u → ∀ dir,
    shore d dir m h (u.1, Port.equator d u.2) = mapR (flipAxis d 2) (shore d dir m h u)
  normal_zero : ∀ {m h u dir}, safe 3 m h u →
    mapR (flipAxis 3 2) (shore 3 dir m h u) = shore 3 dir m h u → u.2.1.2 = 0

namespace Harbor

variable (H : Harbor)

def entry (d : ℕ) (dir : Side) (x : Vars (Port d)) : RPt d :=
  H.shore d dir x.1 x.2.1 x.2.2

lemma family {d m h u} (hu : H.safe d m h u) (dir : Side) :
    SliceFamilyAt ∞ (portForm d) (H.entry d dir) (m, h, u) :=
  H.section_law hu dir

lemma slice {d m h u} (hu : H.safe d m h u) (dir : Side) :
    SliceAt ∞ m h (portForm d) (H.shore d dir m h) u :=
  (H.family hu dir).slice

def par (m : M) (h : ℝ) : Pair := Wind.par (H.split.k m) (H.split.kappa m) h

/-- Periodic sections with a wind: for positive binding one can actually flow the
outlet point to the inlet point at the stated phase. -/
structure IsSeam : Prop where
  neg : ∀ {d m h u}, H.safe d m h u → h < 0
  pos : ∀ {d m h u}, H.safe d m h u → Wind.Pos (H.par m h)
  safe_phase : ∀ {d m h j z b β}, H.safe d m h (j, z, b, β) →
    ∀ β', H.safe d m h (j, z, b, β')
  periodic : ∀ {d m h j z b β}, H.safe d m h (j, z, b, β) → ∀ dir (i : ℤ),
    H.shore d dir m h (j, z, b, β + 2 * π * i) =
      H.shore d dir m h (j, z, b, β)
  wind : ∀ {d m h j z b β}, H.safe d m h (j, z, b, β) → 0 < b →
    Pass m h (H.shore d .future m h (j, z, b, β))
      (H.shore d .past m h (j, z, b, β - Wind.phase (H.par m h) b))
      (H.duration d (m, h, j, z, b, β))
  duration_pos : ∀ {d m h u}, H.safe d m h u → 0 < u.2.2.1 → 0 < H.duration d (m, h, u)
  continuousAt : ∀ {d m h u}, H.safe d m h u → 0 < u.2.2.1 →
    ContinuousAt (H.duration d) (m, h, u)
  tends : ∀ {d m h u}, H.safe d m h u → u.2.2.1 = 0 →
    Tendsto (H.duration d)
      (𝓝[{x | 0 < x.2.2.2.2.1}] (m, h, u)) atTop

end Harbor

open Geographic

namespace FullPort

/-- Form at scale ρ. -/
def formAt (ρ : ℝ) : Bil FullPort :=
  prodForm (centerForm 3) (ρ • portForm 3)

lemma formAt_one : formAt 1 = fullPortForm := by
  rw [formAt, one_smul]
  rfl

/-- Geographic angular momentum. -/
def mom (ρ : ℝ) (z : FullPort) : Biv 3 :=
  attJ z.1 (ρ * Center.area 3 z.2.1)

/-- Add a yaw. -/
def yaw (θ : ℝ) (z : FullPort) : FullPort :=
  z + (((θ, 0), 0), 0)

def meridian : FullPort →L[ℝ] FullPort :=
  (Center.meridian 3).prodMap (Port.meridian 3)

def equator : FullPort →L[ℝ] FullPort :=
  (Center.equator 3).prodMap (Port.equator 3)

/-- Reduction domain. -/
def RedOK (ρ : ℝ) (u : ℝ × Port 3) : Prop :=
  |ρ * Center.area 3 u.2.1| < |u.1|

/-- Vertical momentum and longitude zero, on the reduction domain. -/
def red (ρ : ℝ) (u : ℝ × Port 3) : FullPort :=
  (reducedAtt 3 0 u.1 (ρ * Center.area 3 u.2.1), u.2)

/-- Planar slice. -/
def plane (u : ℝ × Port 2) : FullPort :=
  (((0, u.1), 0), Port.incl u.2)

end FullPort

/-- Attitude chart at scale ρ, with momentum, yaw and reflection laws. -/
structure CartanAt (n : ℕ∞ω) (m : M) (h ρ : ℝ) (A : FullPort → RPt 3) (z : FullPort) :
    Prop where
  scale_pos : 0 < ρ
  cut : CutAt n m h (FullPort.formAt ρ) A z
  latitude : |z.1.2.1| < π / 2
  mom : ∀ᶠ y in 𝓝 z, regJ (A y) = FullPort.mom ρ y
  yaw : ∀ᶠ p in 𝓝 ((0 : ℝ), z),
    A (FullPort.yaw p.1 p.2) = mapR (azimuth 3 p.1) (A p.2)
  meridian : ∀ᶠ y in 𝓝 z,
    A (FullPort.meridian y) = mapR (flipAxis 3 1) (A y)
  equator : ∀ᶠ y in 𝓝 z,
    A (FullPort.equator y) = mapR (flipAxis 3 2) (A y)

/-- Both reduced sections come from one smooth attitude chart at zero bend and
spin. (For simplicity we use totalized maps made compatible in space.) -/
def TwinAt (m : M) (h ρ : ℝ) (B : ℝ × Port 2 → RPt 2) (C : ℝ × Port 3 → RPt 3)
    (w : Pair) : Prop :=
  ∃ A, CartanAt ∞ m h ρ A (0, 0, w) ∧
    C = A ∘ FullPort.red ρ ∧
    ∀ᶠ u in 𝓝 (0, 0, w), mapR planeIncl (B u) = A (FullPort.plane u)

/-- Scaled slice coordinates `(σ, u, x, w)`. Spin is `σ*u`; center is `σ • x`. -/
abbrev ScaleArgs := ℝ × ℝ × Port 3

def ScaleArgs.input (p : ScaleArgs) : ℝ × Port 3 :=
  (p.1 * p.2.1, portScale p.1 p.2.2)

namespace Harbor

/-- Attitude extension at collinear labels; domain includes scaled neighborhoods. -/
structure Cartanic (H : Harbor) : Prop where
  twin : ∀ {m h w}, H.safe 2 m h (0, 0, w) → ∀ dir,
    TwinAt m h 1 (H.shore 2 dir m h) (H.shore 3 dir m h) w
  safe_scaled : ∀ {m h w}, H.safe 2 m h (0, 0, w) → ∀ (u : ℝ), u ≠ 0 → ∀ x,
    ∀ᶠ p : ScaleArgs in 𝓝 (0, u, x, w), p.1 ≠ 0 → H.safe 3 m h p.input

end Harbor

end OAI.MathematicalPhysics.NewtonianGravity.Two
