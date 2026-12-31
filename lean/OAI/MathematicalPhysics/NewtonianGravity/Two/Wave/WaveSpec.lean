module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Osc.OscSpec
public import OAI.MathematicalPhysics.NewtonianGravity.NCCoord

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
open Set Filter Triple Geographic Symp NC
open scoped Topology Real

/-- A wave label with mass and energy. -/
abbrev Input := M × ℝ × FullPort

def label (m : M) (h : ℝ) (z : Osc.Z) (L β : ℝ) : Input :=
  (m, h, z.1, z.2, L, β)

namespace Input

abbrev m (x : Input) := x.1
abbrev h (x : Input) := x.2.1
abbrev z (x : Input) : Osc.Z := (x.2.2.1, x.2.2.2.1)
abbrev L (x : Input) := x.2.2.2.2.1
abbrev β (x : Input) := x.2.2.2.2.2

def mapZ (x : Input) (f : Osc.Z → Osc.Z) : Input :=
  label x.m x.h (f x.z) x.L x.β

end Input

/-- Escape speed via binary action. -/
def speed (s : Split) (m : M) (h L : ℝ) := √((s.k m / L)^2 + 2*h)

/-- Sections on a common domain of labels, with a yaw equivariance buffer. -/
structure Grid where
  cut : ℕ → Input → Pt 3
  elapsed : ℕ → Input → ℝ
  buffer : ℝ
  buffer_pos : 0 < buffer

namespace Grid

variable (G : Grid) (s : Split)

/-- Regularized reading of a section. -/
def pt (n : ℕ) (x : Input) := s.ord x.m (G.cut n x)

structure Laws (n : ℕ) (x : Input) : Prop where
  nc : NCAt (G.cut n) x
  apo : s.IsApo x.m (G.cut n x)
  energy : s.H x.m (G.cut n x) = x.h
  angular : J (G.cut n x) = Osc.mom x.z
  preserves : Preserves fullPortForm (form 3)
    (fderiv ℝ (fun a => G.cut n (x.m,x.h,a)) x.2.2)
  meridian : G.cut n (x.mapZ Osc.meridian) = mapPt (flipAxis 3 1) (G.cut n x)
  equator : G.cut n (x.mapZ Osc.equator) = mapPt (flipAxis 3 2) (G.cut n x)
  yaw (a : ℝ) (ha : |a| < G.buffer) :
    G.cut n (x.mapZ (Osc.yaw a)) = mapPt (azimuth 3 a) (G.cut n x)
  transverse :
    0 < deriv (fun β => ‖(G.cut n (label x.m x.h x.z x.L β)).1.1‖) x.β
  nc_elapsed : NCAt (G.elapsed n) x
  nonneg : 0 ≤ G.elapsed n x
  pass : Pass x.m x.h (G.pt s 0 x) (G.pt s n x) (G.elapsed n x)

structure Good (x : Input) : Prop where
  mass : x.m.Pos
  action_pos : 0 < x.L
  speed_pos : 0 < speed s x.m x.h x.L
  laws (n : ℕ) : G.Laws s n x
  elapsed : Tendsto (fun n => G.elapsed n x) atTop atTop
  escape : Escape s x.m x.h (G.pt s 0 x) .future (speed s x.m x.h x.L) (Osc.rays x.z)
  remote : ∀ t ≥ 0, ∀ y, Pass x.m x.h (G.pt s 0 x) y t → Remote s x.m y

/-- Works at the given basepoint, also detecting all sufficiently far probes. -/
structure Valid (m : M) (h w : ℝ) : Prop where
  domain : ∀ β : ℝ, |β| ≤ 4 * π →
    ∀ᶠ x in 𝓝 (label m h 0 (s.k m / √(w^2 - 2*h)) β), G.Good s x
  covers : ∀ l ∈ 𝓝 (s.k m / √(w^2 - 2*h)),
    ∀ᶠ v in Probe.filter 3 s m h w,
      ∃ L ∈ l, ∃ β : ℝ, |β| ≤ 2 * π ∧ ∃ t > 0,
        Pass m h (G.pt s 0 (label m h 0 L β)) (s.ord m (Probe.pt 3 v)) t

end Grid

/-- Wave-section theorem (interface). -/
def Spec : Prop :=
  ∀ (s : Split) (m : M) (h w : ℝ), m.Pos → 0 < w → 0 < w^2 - 2*h →
    ∃ G : Grid, G.Valid s m h w

end OAI.MathematicalPhysics.NewtonianGravity.Two.Wave
