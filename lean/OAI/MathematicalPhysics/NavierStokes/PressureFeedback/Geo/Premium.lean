module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Semiplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Service
public import OAI.Analysis.AsymptoticField.LaunchDerivative
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Seed
public import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Set
open Cadence PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open BufferedCylinder (Day Hall Appointment)
open Material (Farm)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise
open DifferentialLayer (Defo)

local notation "ST" => 𝓡 × AsymptoticVector3

variable [Scale]

/-! ## Pose algebra -/

abbrev vortex (Y : ST → AsymptoticVector3) := MovingDomain.curlY Y (MovingDomain.dot Y)

section
open Filter
open scoped Topology

variable {Y : ST → AsymptoticVector3} {p : ST}

lemma reel_congr {Z} (e : Y =ᶠ[𝓝 p] Z) : reel Y p = reel Z p :=
  Prod.ext (MovingDomain.frame_congr e) (MovingDomain.frame_congr (MovingDomain.eventually_dot e))

lemma regularAt_reel (r : RegularAt Y p) : RegularAt (reel Y) p := r.frame.prod (r.cd _).frame

lemma regularOn_reel {S : Set ST} (r : RegularOn Y S) (o : IsOpen S) : RegularOn (reel Y) S :=
  (r.frame o).prod ((r.timeDot o).frame o)

end

namespace Fees

local notation "Pose" => DifferentialLayer.Defo 𝓡

open Matrix

attribute [scoped trop_rule] norm_matMul_le norm_mulVec_le norm_transpose
  norm_axial_le norm_asymptoticUnitVec norm_dotProduct_le norm_crossProduct_le

@[scoped trop_rule]
lemma norm_spin (F : Pose) : ‖spin F‖ ≤ ‖F‖ ^ 2 := by unfold spin; trop []

@[scoped trop_rule]
lemma norm_col₂ (F : Pose) (i : Fin 3) : ‖col₂ i F‖ ≤ ‖F‖ := by unfold col₂; trop []

lemma col₂_sub (F G : Pose) (i) : col₂ i (F - G) = col₂ i F - col₂ i G := by
  simp [col₂, sub_mulVec]

lemma bar₂_sub (d) (F G : Pose) : bar₂ d (F - G) = bar₂ d F - bar₂ d G := by
  simp [bar₂, bar, sub_mul]

lemma bar₂_one (F : Pose) : bar₂ 1 F = F := by simp [bar₂]

lemma spin_sub (F G : Pose) :
    ‖spin F - spin G‖ ≤ ‖F - G‖ * max ‖F‖ ‖G‖ := by
  rw [spin, spin, ← axial_sub, ← sub_add_sub_cancel _ (G.1ᵀ * F.2), ← sub_mul,
    ← mul_sub, ← transpose_sub, ← Prod.fst_sub, ← Prod.snd_sub]
  trop []

lemma wedge_low {M : AsymptoticMatrix3} (h : M.det = 1) :
    1 ≤ ‖wedge M‖ * ‖M‖ := by
  rw [wedge, ← upright_col h]
  have q := norm_mulVec_le Mᵀ (M⁻¹ᵀ *ᵥ asymptoticUnitVec 2)
  rwa [mulVec_invT _ (by simp [h]), norm_asymptoticUnitVec, norm_transpose, mul_comm] at q

lemma wedge_sub (M N : AsymptoticMatrix3) : ‖wedge M - wedge N‖ ≤ ‖M - N‖ * max ‖M‖ ‖N‖ := by
  refine (norm_cross_sub_cross_le ..).trans ?_
  rw [← sub_mulVec, ← sub_mulVec]
  trop []

lemma plane (d) (M : AsymptoticMatrix3) {u : AsymptoticVector3} (hu : u 2 = 0) :
    bar d M *ᵥ u = rod d • (M *ᵥ u) := by
  rw [bar, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  ext i
  rw [scale, mulVec_diagonal]
  fin_cases i <;> simp [hu]

lemma plane_col (d) (M : AsymptoticMatrix3) {i} (hi : i ≠ 2) :
    bar d M *ᵥ asymptoticUnitVec i = rod d • (M *ᵥ asymptoticUnitVec i) :=
      plane d M (by simp [asymptoticUnitVec, hi.symm])

lemma wedge_bar {d : ℝ} (hd : 0 < d) (M : AsymptoticMatrix3) :
    ‖wedge (bar d M)‖ = d ^ 2 * ‖wedge M‖ := by
  rw [wedge, wedge, plane_col _ _ (by decide), plane_col _ _ (by decide)]
  simp [norm_smul, norm_rod hd, ← mul_assoc, sq]

variable {Y : ST → AsymptoticVector3} {p : ST}

/-- Spin is pulled-back vorticity. -/
lemma spin_pull (h : (MovingDomain.frame Y p).det = 1) :
    spin (reel Y p) = (MovingDomain.frame Y p)⁻¹ *ᵥ vortex Y p := by
  rw [inv_of_det_one h]
  change _ = _ *ᵥ axial (MovingDomain.frame (MovingDomain.dot Y) p * (MovingDomain.frame Y p)⁻¹)
  rw [← axial_pull, mul_assoc, nonsing_inv_mul_cancel_right _ _ (by simp [h])]
  rfl

lemma spin_eq {w} (vol : (MovingDomain.frame Y p).det = 1)
    (h : vortex Y p = MovingDomain.frame Y p *ᵥ w) :
    spin (reel Y p) = w := by
  rw [spin_pull vol, h, inv_mulVec _ (by simp [vol])]

lemma pose_reg {S : Set ST} (hr : RegularOn Y S) (ho : IsOpen S) (d) :
    RegularOn (fun p => bar₂ d (reel Y p)) S :=
  (reg_fb hr ho d).prod (reg_fb (hr.timeDot ho) ho d)

lemma taken_section {I : Type} (θ : AsymptoticVector3 → I → 𝓡) (Y) (t x ξ) :
    taken θ Y (t, x, θ x + ξ) = reel (NonlinearStack.sample θ ξ Y) (t, x) := by simp [taken]

end Fees

lemma Final.Arcs.congr {f g} {H Z G h} (s : Final.Arcs f H Z G h) (e : EqOn g f MovingDomain.slit) :
    Final.Arcs g H Z G h where
  both := s.both.congr e
  horiz i hi := (s.horiz i hi).congr fun _ hz => by rw [e hz]
  transverse := by rw [e MovingDomain.zero_mem_slit]; exact s.transverse
  grad := s.grad.congr fun _ hz => by rw [e hz]
  sector := s.sector.congr fun _ hz => by rw [e hz]

/-! ## Price tables -/

variable [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

/-- Use the reference yard images as-is. -/
def Retains [ReferenceMotion.Plate] (Y : ST → AsymptoticVector3) (i : ℕ) (t : 𝓡) :=
  ∀ r : ℝ, r ≤ 8 → MovingDomain.freeze Y t '' yard r =
    MovingDomain.freeze (Plate.y i) t '' yard r

/-- Cauchy datum: planar and static. -/
def Level (Y : ST → AsymptoticVector3) (i : ℕ) :=
  ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ yard 8,
    spin (reel Y (t, x)) 2 = 0 ∧
    MovingDomain.frame Y (t, x) *ᵥ spin (reel Y (t, x)) = vortex Y (t, x) ∧
    ∀ s ∈ (LaunchDepth.Track.screen t1) i, spin (reel Y (s, x)) = spin (reel Y (t, x))

open PortEnvironment

section
variable [ReferenceMotion.Plate]

abbrev aperture (b : ℚ) (t : 𝓡) := cone 1 (Ports.reach t / PolarPhase.pr b) (PolarPhase.pr 432)⁻¹

/-- At late beacon times in the blank outer band: first spatial derivatives of
the (un-normalized) pose have old prices. Pose agrees to tolerance with the reference
through the indicated widths. -/
structure Ferrule (b : ℚ) (Y : SupplementaryPaths.Motion) (t : 𝓡) (x : AsymptoticVector3) : Prop where
  pose : JetBound (aperture b t)
    (reel Y - reel (Plate.y 0)) (t, x) (PolarPhase.pr 364)⁻¹
  first (j) : JetBound (aperture b t) (dh j (reel Y)) (t, x) (PolarPhase.pr 331)
  blank : spin (reel Y (t, x)) = 0

end

/-! ## Ghost -/

namespace Ghost

abbrev time (t : 𝓡) := Ports.reach t / PolarPhase.pr 329.9
abbrev space := (PolarPhase.pr 431.9)⁻¹
abbrev price := PolarPhase.pr 330

/-- Slice kinematics including tilt at every time. -/
structure Slice (Y : ST → AsymptoticVector3) (i : ℕ) (t : 𝓡) : Prop where
  hero : Hero Y (yard 8) t (d₁ i t) Ghost.price (time t) Ghost.space
  frame : ∀ x ∈ yard 8,
    JetBound (cone (d₁ i t) (time t) Ghost.space)
      (fun p => bar₂ (d₁ i t) (reel Y p)) (t, x) Ghost.price
  spin_size : ∀ x ∈ yard 8, ‖spin (reel Y (t, x))‖ ≤ Ghost.price
  tilt : ∀ x ∈ yard 8,
    ‖PolarPhase.Polar.dr x ⬝ᵥ spin (reel Y (t, x))‖ ≤ Real.exp (-0.9 * p.B 365)

/-- Ghost prices. Vorticity tilt bound on every section, and pose and
spin variation on the station. -/
structure Price (Y : ℕ → YawField) : Prop where
  level {i} : i ≤ station → ∀ ξ, Level (NonlinearStack.sample pose ξ (Y i)) i
  slice {i} : i ≤ station → ∀ ξ, ∀ t ∈ (LaunchDepth.Track.screen t1) i,
    Slice (NonlinearStack.sample pose ξ (Y i)) i t
  variation : ∀ t ∈ (LaunchDepth.Track.screen t1) station,
    ∀ x ∈ yard 8, ∀ x' ∈ yard 8, ∀ θ θ', Within x x' θ θ' →
      let F := taken pose (Y station) (t, x, θ)
      let F' := taken pose (Y station) (t, x', θ')
      ‖bar₂ (d₁ station t) (F - F')‖ ≤ (PolarPhase.pr 364)⁻¹ ∧
        ‖spin F - spin F'‖ ≤ (PolarPhase.pr 364)⁻¹

variable [ReferenceMotion.Plate]

open Playbill.GhostID
variable [Playbill.GhostID]

section
variable [Encore] [Act] [BufferedCylinder.Appointment] [LaunchLabels.Address] [Repinning.Base]

/-- Geometry to use downstream. -/
class Premium : Prop where
  price : Price g.Y
  bearing (ξ) : Bearing.P (g.y ξ nodeStar) g.x
  ferrule {i} : i ≤ station → ∀ ξ,
    ∀ t ∈ Ports.exposure, ∀ x ∈ yard 8 \ yard 6.05, Ferrule 330.1 (g.y ξ i) t x

end

/-! ### For the leading tilt
The following Invoices are kept separate to avoid
the extra parameters for the bearing. -/

/-- Pose in free EP angles, at fixed label and angle. -/
abbrev yawPath (i : ℕ) (x : AsymptoticVector3) (θ : yaw) : LeadingFrame.Path :=
  fun t => g.F i (t, x, θ)

/-- Pose through section. -/
abbrev path (i : ℕ) (ξ : yaw) (x : AsymptoticVector3) : LeadingFrame.Path :=
  fun t => reel (g.y ξ i) (t, x)

/-- Receipt can be used through any smaller sheet. -/
structure Ticket (i : ℕ) (S : MovingDomain.Sheet 𝓡) : Prop where
  times : S.dom ⊆ (LaunchDepth.Track.screen t1) i
  dir : ∀ t ∈ S.dom, ∀ w ∈ S.dir t, ‖w‖ ≤ Ports.reach t / PolarPhase.pr 330.2

/-- Depth-normalized helm receipts along Ghost paths.

`path`: angle sections; compare within a section at nearby labels
(`near` at a time's anisotropic width; `spinNear` on the station at
t=1). Also `yawPath`: at fixed angle (same path for fixed label by
choosing a constant offset); compare jointly in label and angle
through station caps (`yawNear`). -/
class Invoices : Prop where
  path {i S} : i ≤ station → Ticket i S → ∀ ξ, ∀ x ∈ yard 8,
    LeadingFrame.Receipt .ghost S (d₁ i) (path i ξ x)
  near {i} : i ≤ station → ∀ ξ, ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ yard 8, ∀ x' ∈ yard 8,
    x' - x ∈ box (d₁ i t) (PolarPhase.pr 433)⁻¹ →
    LeadingFrame.Neighbors .ghost (d₁ i t) (Ghost.path i ξ x t) (Ghost.path i ξ x' t)
  spinNear (ξ) : ∀ x ∈ yard 8, ∀ x' ∈ yard 8,
    ‖x - x'‖ ≤ (PolarPhase.pr 435)⁻¹ →
    ‖spin (Ghost.path station ξ x 1) - spin (Ghost.path station ξ x' 1)‖ ≤ (PolarPhase.pr 364)⁻¹
  yawPath {i S} : i ≤ station → Ticket i S → ∀ x ∈ yard 8, ∀ θ,
    LeadingFrame.Receipt .ghost S (d₁ i) (yawPath i x θ)
  yawNear : ∀ t ∈ (LaunchDepth.Track.screen t1) station, ∀ x ∈ yard 8, ∀ x' ∈ yard 8, ∀ θ θ',
    Within x x' θ θ' →
    LeadingFrame.Neighbors .ghost (d₁ station t)
      (Ghost.yawPath station x θ t) (Ghost.yawPath station x' θ' t)

end Ghost

/-! ## Final -/

namespace Final

abbrev time (t : 𝓡) := Ports.reach t / PolarPhase.pr 355
abbrev space := (PolarPhase.pr 490)⁻¹

-- S priorities run in reverse; this price is smaller than exp(S 208).
abbrev lowTime := Real.exp (-p.S 208.5)
abbrev lowPrice := Real.exp (p.S 208.8)

def Within (d : ℝ) (x x' : AsymptoticVector3) (θ θ' : yaw) :=
  x' - x ∈ box d (PolarPhase.pr 434)⁻¹ ∧ ‖θ' - θ‖ < bp (-2.55)

/-- Variation goal across label/angle caps. Estimated on the real side. -/
structure Close (d : ℝ) (F F' : DifferentialLayer.Defo 𝓡) : Prop where
  all : ‖bar₂ d (F' - F)‖ ≤ bp (-0.045)
  relative : ‖(F'.1 - F.1) * F.1⁻¹‖ ≤ (PolarPhase.pr 355)⁻¹

variable [ReferenceMotion.Plate]

/-- Estimates on ordinary rates. -/
structure Slice (Y : ST → AsymptoticVector3) (i : ℕ) (t : 𝓡) : Prop where
  hero : Hero Y (yard 8) t (d₁ i t) (PolarPhase.pr 361) (time t) Final.space
  frame : ∀ x ∈ yard 8,
    JetBound (cone (d₁ i t) (time t) Final.space)
      (fun p => bar₂ (d₁ i t) (reel Y p)) (t, x) (PolarPhase.pr 361)
  caught : Catch Y (yard 8) t (time t) (PolarPhase.pr 355)
  spin_size : ∀ x ∈ yard 8, ‖spin (reel Y (t, x))‖ ≤ PolarPhase.pr 354.4
  yard_images : Geo.Retains Y i t
  shadow : ∀ x ∈ yard 8,
    ‖Y (t, x) - Plate.y i (t, x)‖ ≤ (PolarPhase.pr 390)⁻¹ / d₁ i t ∧
    ‖MovingDomain.dot Y (t, x) - MovingDomain.dot (Plate.y i)
      (t, x)‖ ≤ (PolarPhase.pr 390)⁻¹ / d₁ i t
  low : PolarPhase.pr 490 ≤ d₁ i t →
    Catch Y (yard 8) t lowTime lowPrice ∧
      ∀ x ∈ yard 8, ‖bar₂ (d₁ i t) (reel Y (t, x))‖ ≤ lowPrice

/-- Estimates through sharp temporal widths. -/
structure Width (Y : ST → AsymptoticVector3) (i : ℕ) (t w : 𝓡) (h : ℝ) : Prop where
  arcs : ∀ x ∈ yard 8,
    Arcs (fun z => bar₂ (d₁ i t) (reel Y (t + z * w, x)))
      (PolarPhase.pr 350) (bp 2.02) (PolarPhase.pr 354.1) h
  vortex_size : ∀ x ∈ yard 8, Fare (fun z => vortex Y (t + z * w, x)) (PolarPhase.pr 355 / d₁ i t)
  pos_vel : ∀ x ∈ yard 8,
    Fare (fun z => Y (t + z * w, x)) (PolarPhase.pr 297) ∧
    Fare (fun z => MovingDomain.dot Y (t + z * w, x)) (PolarPhase.pr 297)
  keel : ∀ x ∈ yard 8, ∀ x' ∈ yard 8, MovingDomain.Keel
    (fun z => Y (t + z * w, x) - Y (t + z * w, x'))

/-- All along a path, including submotion estimates. -/
structure Passage (Y : ST → AsymptoticVector3) (i : ℕ) (h : ℝ) : Prop where
  level : Level Y i
  slice : ∀ t ∈ (LaunchDepth.Track.screen t1) i, Final.Slice Y i t
  width : ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ w ∈ dial.width t, Width Y i t w h
  prop : ∀ s ∈ (LaunchDepth.Track.screen t1) i, ∀ t ∈ (LaunchDepth.Track.screen t1) i, s ≤ t →
    ∀ x ∈ yard 8,
      ‖MovingDomain.frame Y (t, x) * (MovingDomain.frame Y (s, x))⁻¹‖ ≤
        PolarPhase.pr 355 * (d₁ i s / d₁ i t) ∧
      ‖MovingDomain.frame Y (s, x) * (MovingDomain.frame Y (t, x))⁻¹‖ ≤
        PolarPhase.pr 355 * (d₁ i s / d₁ i t) ^ 2

/-- Final prices. Includes sector-slack control (`∃ h < 1` in `passage`).
Also `variation`: change in pose as we vary label and angle through a cap
(both horizontal and vertical parts included via `bar₂`); and even
relative change of frame. -/
structure Price (Y : YawField) (i : ℕ) : Prop where
  passage : ∃ h < 1, ∀ ξ, Final.Passage (NonlinearStack.sample pose ξ Y) i h
  variation : ∀ t ∈ (LaunchDepth.Track.screen t1) i,
    ∀ x ∈ yard 8, ∀ x' ∈ yard 8, ∀ θ θ', Within (d₁ i t) x x' θ θ' →
      ‖Y (t, x, θ) - Y (t, x', θ')‖ ≤ (PolarPhase.pr 390)⁻¹ / d₁ i t ∧
      Close (d₁ i t) (taken pose Y (t, x, θ)) (taken pose Y (t, x', θ'))

open Playbill.FinalID
variable [Playbill.FinalID]

/-- Matching a station quote. -/
class Quoted : Prop where
  priced : ∃ L, Quote L ∧ Check (f.YP station) L

/-- Geometry to use downstream. -/
class Premium : Prop where
  price {i} : i ≤ station → Final.Price (f.YP i) i
  ferrule {i} : i ≤ station → ∀ ξ,
    ∀ t ∈ Ports.exposure, ∀ x ∈ yard 8 \ yard 6.28, Ferrule 354 (f.y ξ i) t x

end Final
end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
