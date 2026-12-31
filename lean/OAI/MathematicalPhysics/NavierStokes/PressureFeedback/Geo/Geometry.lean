module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.AsymptoticField.Vector


open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "PathY" => ST → AsymptoticVector3

section
variable [Scale]

/-! ## Basic quantities -/

/-- Buffer of open valuative radius `r`. -/
def Margin (Ω : Set AsymptoticVector3) (r : ℝ) := ∀ a ∈ Ω, Metric.ball a r ⊆ Ω

/-- Depth-normalized spatial Jacobian. -/
def fb (Y : PathY) (d : ℝ) (p : ST) : AsymptoticMatrix3 := bar d (frame Y p)

/-- Velocity gradient (not symmetrized). -/
abbrev strain (Y : PathY) (p : ST) : AsymptoticMatrix3 :=
  frame (MovingDomain.dot Y) p * (frame Y p)⁻¹

/-- Vorticity matrix in skew form, up to sign convention. -/
def skew (Y : PathY) (p : ST) : AsymptoticMatrix3 :=
  (strain Y p)ᵀ - strain Y p

/-! ## Physical buffers and pair estimates -/

def AMargin (Ω : Set AsymptoticVector3) (r : ℝ) (A : AsymptoticMatrix3) :=
  ∀ a ∈ Ω, ∀ b, ‖A *ᵥ (b - a)‖ < r → b ∈ Ω

def PairBound (Ω : Set AsymptoticVector3) (Y f : AsymptoticVector3 → AsymptoticVector3) (P : ℝ) :=
  ∀ a ∈ Ω, ∀ b ∈ Ω, ‖f a - f b‖ ≤ P * ‖Y a - Y b‖

end

class CollarTheory : Prop where
  /-- A uniform valuative margin transfers to physical space.
  In anisotropic form: `AMargin Ω r A` uses label balls measured by `‖A ·‖`. -/
  physical [Scale] {Ω Y r} {A : AsymptoticMatrix3} {P} :
    0 < r → 0 < P → A.det ≠ 0 →
    IsChange (d := 3) Ω Y → AMargin Ω r A →
    (∀ a ∈ Ω, ‖A * (jacobianWithin univ Y a)⁻¹‖ ≤ P) →
    Margin (Y '' Ω) (r / P)
  /-- Replace placement by nearby regular nonsingular map; preserves
  image exactly, given a physical margin. -/
  keep [Scale] {Ω Y Y' r h} :
    0 < r → h < r → IsChange (d := 3) Ω Y → Margin (Y '' Ω) r →
    RegularOn Y' Ω → (∀ a ∈ Ω, (jacobianWithin univ Y' a).det ≠ 0) →
    (∀ a ∈ Ω, ‖Y' a - Y a‖ ≤ h) → Y' '' Ω = Y '' Ω
  /-- Derivative test suffices for pair Lip through the physical margin. -/
  near [Scale] {Ω Y f r P a b} :
    0 ≤ P → IsChange (d := 3) Ω Y → RegularOn f Ω →
    (∀ x ∈ Ω, ‖jacobianWithin univ f x * (jacobianWithin univ Y x)⁻¹‖ ≤ P) →
    a ∈ Ω → b ∈ Ω → Metric.ball (Y a) r ⊆ Y '' Ω → ‖Y a - Y b‖ < r →
    ‖f a - f b‖ ≤ P * ‖Y a - Y b‖
  /-- Cutoff version; avoids looking up physical margin.
  Useful where costs are heterogeneous. -/
  cutoff [Scale] {Ω Y f r} {A : AsymptoticMatrix3} {P} :
    0 < r → 0 ≤ P → A.det ≠ 0 →
    IsChange (d := 3) Ω Y → AMargin Ω r A → RegularOn f Ω →
    (∀ x ∈ Ω, ‖jacobianWithin univ f x * (jacobianWithin univ Y x)⁻¹‖ ≤ P) →
    (∀ x ∈ Ω, ‖f x‖ * ‖A * (jacobianWithin univ Y x)⁻¹‖ ≤ P * r) →
    PairBound Ω Y f P

/-! ## Linearization at critical aperture -/

section
variable [Scale]

/-- Operator of Euclidean norm at most `1+o(1)`. -/
def Mild (M : AsymptoticMatrix3) : Prop :=
  ∀ c : ℝ, 1 < c → ∀ v, clen (M *ᵥ v) ≤ fixed c * clen v

/-- Near-linear expansion of a relative Jacobian along a price arc.
The price parameter `h` for the error is for convenience:
for integration, require a gain `h<1` uniform across the spatial points. -/
def Sector (F : 𝓡 → AsymptoticMatrix3) (h : ℝ) : Prop :=
  ∃ M, Mild M ∧ Fare (fun z => F z * (F 0)⁻¹ - 1 - z • M) h

end

class SectorTheory : Prop where
  /-- Relative spatial Jacobian arc criterion implies Keel for all pairs
  within a physical margin (FTC along a straight segment). -/
  near : ∀ [Scale] {Ω} {Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {h r a b},
    RegularOn Y (slit ×ˢ Ω) →
    IsChange Ω (freeze Y 0) →
    h < 1 → (∀ x ∈ Ω, Sector (fun z => frame Y (z, x)) h) →
    a ∈ Ω → b ∈ Ω →
    Metric.ball (Y (0, a)) r ⊆ freeze Y 0 '' Ω →
    ‖Y (0, a) - Y (0, b)‖ < r →
    Keel (fun z => Y (z, a) - Y (z, b))

  /-- Fare version of `CollarTheory.near` (no smallness prerequisite). -/
  pair : ∀ [Scale] {Ω Y} {v : 𝓡 × AsymptoticVector3 → AsymptoticVector3} {h r a b},
    IsChange Ω Y →
    RegularOn v (slit ×ˢ Ω) →
    0 ≤ h →
    (∀ x ∈ Ω, Fare (fun z => frame v (z, x) * (jacobianWithin univ Y x)⁻¹) h) →
    a ∈ Ω → b ∈ Ω →
    Metric.ball (Y a) r ⊆ Y '' Ω →
    ‖Y a - Y b‖ < r →
    Fare (fun z => v (z, a) - v (z, b)) (h * ‖Y a - Y b‖)

  /-- Near-linear vector motion of critical size (pointwise form). -/
  ray : ∀ [Scale] {y : 𝓡 → AsymptoticVector3} {M h},
    Mild M → h < 1 →
    Fare (fun z => y z - y 0 - z • (M *ᵥ y 0)) (h * ‖y 0‖) →
    Keel y ∧ Fare (fun z => (y z ⬝ᵥ y z)⁻¹) (‖y 0‖⁻¹ ^ 2)

/-! ## Reacquiring low time rates from Euler -/

section
variable [Scale]

/-- A spatial tube over `B`. -/
def fat (B : Set ST) (ρ : ℝ) : Set ST :=
  {p | ∃ b, (p.1, b) ∈ B ∧ ‖p.2 - b‖ < ρ}

/-- Bounds for incident field near positions in `B`. -/
structure Atmos (B : Set ST) (H : PathY) (r K : ℝ) : Prop where
  regular : RegularOn H (fat B K⁻¹)
  jet : ∀ q ∈ fat B K⁻¹, JetBound {v | ‖v.1‖ ≤ r ∧ ‖v.2‖ ≤ K⁻¹} H q K
  dt : ∀ q ∈ fat B K⁻¹, ‖MovingDomain.dot H q‖ ≤ K

/-- Bounds to recover at a single time (reusable at every anchor).
Time scale `r`, price `P`. -/
structure Catch (Y : PathY) (Ω : Set AsymptoticVector3) (t : 𝓡) (r P : ℝ) : Prop where
  position : ∀ a ∈ Ω, JetBound {s | ‖s‖ ≤ r} (fun s => Y (s, a)) t P
  velocity : ∀ a ∈ Ω, JetBound {s | ‖s‖ ≤ r} (fun s => MovingDomain.dot Y (s, a)) t P
  accel : ∀ a ∈ Ω, JetBound {s | ‖s‖ ≤ r} (fun s => MovingDomain.dot (MovingDomain.dot Y) (s, a)) t P
  grad : ∀ a ∈ Ω, JetBound {s | ‖s‖ ≤ r} (fun s => strain Y (s, a)) t P
  dotGrad : ∀ a ∈ Ω, JetBound {s | ‖s‖ ≤ r} (fun s => MovingDomain.dot (strain Y) (s, a)) t P
  pair : ∀ a ∈ Ω, ∀ b ∈ Ω,
    JetBound {s | ‖s‖ ≤ r} (fun s => MovingDomain.dot Y (s, a) - MovingDomain.dot Y (s, b)) t
      (P * ‖Y (t, a) - Y (t, b)‖)
  relative : ∀ a ∈ Ω,
    JetBound {s | ‖s‖ ≤ r} (fun s => frame Y (s, a) * (frame Y (t, a))⁻¹) t 1

end

class RebootTheory : Prop where
  /-- Reboot low temporal rates in a true Euler motion. The domain need not
  globally be a product slab; it should restrict to one over the ball. -/
  reboot : ∀ [Scale] {S W Y Ω t r K H h},
    0 < r → 1 < K → r ≤ (K ^ 64)⁻¹ →
    Euler S W Y h 0 →
    (∀ s ∈ Metric.ball t r, fibre S s = Ω) →
    Atmos (along Y '' (Metric.ball t r ×ˢ Ω)) H r K →
    EqOn h (H ∘ along Y) (Metric.ball t r ×ˢ Ω) →
    (∀ p ∈ Metric.ball t r ×ˢ Ω, ‖Y p‖ ≤ K) →
    (∀ p ∈ Metric.ball t r ×ˢ Ω, ‖curlY Y (MovingDomain.dot Y) p‖ ≤ K) →
    Catch Y Ω t r (K ^ 64)

/-! ## Single-slice certificates

`d ≥ 1` depth, `P > 1` price,
`r, x` positive temporal and horizontal widths. Vertical width `x / d³`.
-/

section
variable [Scale]

def box (d x : ℝ) : Set AsymptoticVector3 := {a | ‖a‖ ≤ x ∧ ‖a 2‖ ≤ x / d ^ 3}

def cone (d r x : ℝ) : Set ST := {v | ‖v.1‖ ≤ r ∧ v.2 ∈ box d x}

/-- Label derivative (usually horizontal). -/
def dh {V : Type} [NormedAddCommGroup V] [NormedSpace 𝓡 V] (i : Fin 3) (f : ST → V) :=
  dirDerivWithin univ ((0 : 𝓡), asymptoticUnitVec i) f

/-- Single-slice geometry at price `P` with rate box of widths `r, x, x/d³`.
The placement has to be cheap after depth normalization, and the
vorticity has an extra depth gain. -/
structure Hero (Y : PathY) (Ω : Set AsymptoticVector3) (t : 𝓡) (d P r x : ℝ) : Prop where
  margin : Margin Ω P⁻¹
  place : Place Ω (fun a => Y (t, a))
  position : ∀ a ∈ Ω, JetBound (cone d r x) Y (t, a) P
  velocity : ∀ a ∈ Ω, JetBound (cone d r x) (MovingDomain.dot Y) (t, a) P
  accel : ∀ a ∈ Ω, JetBound (cone d r x) (MovingDomain.dot (MovingDomain.dot Y)) (t, a) P
  grad : ∀ a ∈ Ω, JetBound (cone d r x) (strain Y) (t, a) P
  dotGrad : ∀ a ∈ Ω, JetBound (cone d r x) (MovingDomain.dot (strain Y)) (t, a) P
  frame : ∀ a ∈ Ω, JetBound (cone d r x) (fb Y d) (t, a) P
  curl : ∀ a ∈ Ω, ‖skew Y (t, a)‖ ≤ P / d
  lip : ∀ a ∈ Ω, ∀ b ∈ Ω,
    ‖MovingDomain.dot Y (t, a) - MovingDomain.dot Y (t, b)‖ ≤ P * ‖Y (t, a) - Y (t, b)‖

/-- Extra horizontal smoothness used in E. -/
structure HeroFine (Y : PathY) (Ω : Set AsymptoticVector3) (t : 𝓡) (d P : ℝ) : Prop where
  hFrame : ∀ i : Fin 3, i ≠ 2 → ∀ a ∈ Ω, ‖dh i (fb Y d) (t, a)‖ ≤ P / d
  hGrad : ∀ i : Fin 3, i ≠ 2 → ∀ a ∈ Ω, ‖dh i (strain Y) (t, a)‖ ≤ P / d

/-! ## Estimates through lenses on one day -/

variable (D : Ledger AsymptoticVector3) (Y : PathY)

/-- Base Desk day estimates. -/
structure Ribbon (G V : ℝ) : Prop where
  position : LineExtensionBound D Y G
  velocity : LineExtensionBound D (MovingDomain.dot Y) G
  accel : LineExtensionBound D (MovingDomain.dot (MovingDomain.dot Y)) G
  grad : LineExtensionBound D (strain Y) G
  dotGrad : LineExtensionBound D (MovingDomain.dot (strain Y)) G
  curl : LineExtensionBound D (skew Y) G
  jac : LineExtensionBound D (frame Y) V
  inv : LineExtensionBound D (fun p => (frame Y p)⁻¹) V
  slip : Ledger.Slip D Y

/-- Additional depth-normalized estimates used through E/P. -/
structure Tape (d G : ℝ) : Prop where
  frame : LineExtensionBound D (fb Y d) G
  inv : LineExtensionBound D (fun p => (fb Y d p)⁻¹) G
  curl : LineExtensionBound D (skew Y) (G / d)

/-- Additional E estimates. -/
structure RibbonH (d G : ℝ) : Prop where
  hFrame : ∀ i : Fin 3, i ≠ 2 → LineExtensionBound D (dh i (fb Y d)) (G / d)
  hGrad : ∀ i : Fin 3, i ≠ 2 → LineExtensionBound D (dh i (strain Y)) (G / d)
  lipH : ∀ i : Fin 3, i ≠ 2 → Ledger.Lips D Y (dh i Y) G
  lip_dot_h : ∀ i : Fin 3, i ≠ 2 → Ledger.Lips D Y (MovingDomain.dot (dh i Y)) G
  h_dotGrad : ∀ i : Fin 3, i ≠ 2 → LineExtensionBound D (dh i (MovingDomain.dot (strain Y))) G

/-- Input for day geometry on `L.day t`. The spatial domain may be strictly
smaller than the input `Ω` on the day. -/
structure Issued (L : Ledger AsymptoticVector3) (Y : PathY) (t : 𝓡) (Ω : Set AsymptoticVector3)
    (d P r x : ℝ) : Prop where
  ok : L.OK
  mem : t ∈ L.clock.dom
  depth : 1 ≤ d
  price : 1 < P
  width_pos : 0 < x
  width_le : x ≤ 1
  cap : ∀ v, ‖L.cap t v‖ ≤ 1 → v ∈ box d (x / P ^ 64)
  span : L.clock.span t < r
  span_small : L.clock.span t ≤ (P ^ 64)⁻¹
  sub : ∀ p ∈ (L.day t).dom, p.2 ∈ Ω
  regular : RegularOn Y ({s | L.clock.same t s} ×ˢ Ω)
  hero : ∀ s, L.clock.same t s → Hero Y Ω s d P r x

end

/-- `Hero` → `Ribbon` by sharp interpolation, geometry of placement pairs and
kinematic identities. -/
class RibbonTheory : Prop where
  issue : ∀ [Scale] {L Y t Ω d P r x G V}, Issued L Y t Ω d P r x →
    P ^ 64 ≤ G → P ^ 64 * d ^ 2 ≤ V →
    Ribbon (L.day t) Y G V ∧ Ledger.Lips (L.day t) Y (MovingDomain.dot Y) G ∧ Tape (L.day t) Y d G
  fine : ∀ [Scale] {L Y t Ω d P r x G}, Issued L Y t Ω d P r x →
    (∀ s, L.clock.same t s → HeroFine Y Ω s d P) →
    P⁻¹ ≤ x → P ^ 64 ≤ G → RibbonH (L.day t) Y d G

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
