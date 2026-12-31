module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4Flow
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.OrthogonalTransformations

/-!
# Returning profiles, classes, tracking (Paper V §§1,7)

All flows here are viscosity one. We index pose classes by their set of
states, not by a chosen representative or chosen period.

See `API` for properties.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set
open Real (exp log sqrt)

/-! ### Scale evolution, ancient flows -/

/-- Physical elapsed time for scale evolution (unit initial length). -/
def elapsed (s : ℝ) : ℝ :=
  1/2 - exp (-s)^2/2

/-- Rescale around an event. -/
def zoom (s : ℝ) (f : E) (T : ℝ) (z : R3) : E :=
  dilate (exp (-s)) (translate z (S (T - exp (-s)^2/2) f))

/-- `F` below is the scale evolution when `Regular`. -/
def Regular (s : ℝ) (x : E) : Prop :=
  0 ≤ s ∧ (elapsed s : EReal) < life x

/-- Ancient viscosity-one mild solution on t < 0, continuous into E. -/
structure IsAncient (v : ℝ → E) : Prop where
  continuousOn : ContinuousOn v (Iio 0)
  evolves ⦃s t : ℝ⦄ : s ≤ t → t < 0 →
    ((t - s : ℝ) : EReal) < life (v s) ∧ S (t - s) (v s) = v t

/-- W(s): rescaled state. -/
def state (v : ℝ → E) (s : ℝ) : E :=
  dilate (exp (-s)) (v (-(exp (-s)^2/2)))

/-- For a pose, the whole ancient trajectory in physical coordinates. -/
def past (y : E) : ℝ → E :=
  Classical.epsilon fun v ↦ IsAncient v ∧ state v 0 = y

/-- Autonomous scale evolution, defined also for negative time on poses. -/
def F (s : ℝ) (x : E) : E :=
  if 0 ≤ s then dilate (exp (-s)) (S (elapsed s) x)
  else state (past x) s

/-! ### Poses -/

/-- The Paper V returning profile condition. -/
structure ReturningProfile (v : ℝ → E) : Prop extends IsAncient v where
  nonzero : ∃ t < 0, v t ≠ 0
  proper_return : ∃ D > (0 : ℝ), ∃ g : O3, O3.det g = 1 ∧
    ∀ s, state v (s+D) = rotate g (state v s)

/-- State of a returning profile. I.e., a pose. -/
def IsReturning (y : E) : Prop :=
  ∃ v, ReturningProfile v ∧ state v 0 = y

/-- (Possibly improper) return condition on a pose. -/
def Returns (y : E) (D : ℝ) (g : O3) : Prop :=
  0 < D ∧ F D y = rotate g y

/-- Class of a returning profile. -/
@[ext] structure ProfileClass where
  poses : Set E
  isOrbit : ∃ y, IsReturning y ∧ poses = {z | ∃ (g : O3) (s : ℝ), rotate g (F s y) = z}

/-- Canonical class. -/
def IsReturning.profile {y : E} (hy : IsReturning y) : ProfileClass :=
  ⟨_, y, hy, rfl⟩

/-- Shift-invariant pose distance. -/
def poseDist (y z : E) : ℝ :=
  ⨆ s, dist (F s y) (F s z)

/-- Moving class: a shift changes shape even modulo O(3); equivalently
with SO(3). -/
def ProfileClass.Moving (P : ProfileClass) : Prop :=
  ∃ y ∈ P.poses, ∃ s, ∀ g : O3, F s y ≠ rotate g y

open Classical in
/-- Dimension of the pose manifold. -/
def ProfileClass.b (P : ProfileClass) : ℕ :=
  if P.Moving then 4 else 3

/-! ### Tracking -/

/-- Time, site, pose — ambient space for settings. -/
abbrev Settings := ℝ × R3 × E

/-- Space of settings for a profile class. -/
def ProfileClass.settings (P : ProfileClass) : Set Settings :=
  Ioi 0 ×ˢ univ ×ˢ P.poses

/-- Quantitative tracking estimate with constant B ≥ 1 (also the starting
scale time, and taking decay exponent 1/B). -/
structure TracksWith (B : ℝ) (f : E) (a : Settings) : Prop where
  one_le : 1 ≤ B
  pos : 0 < a.1
  existsUntil : (a.1 : EReal) ≤ life f
  pose : IsReturning a.2.2
  starts : ∀ s, B ≤ s → 0 ≤ a.1 - exp (-s)^2/2
  bound : ∀ s, B ≤ s →
    dist (zoom s f a.1 a.2.1) (F s a.2.2) ≤ B * exp (-s/B)

/-- A tracking triple for f. -/
def Tracks (f : E) (a : Settings) : Prop :=
  ∃ B, TracksWith B f a

/-- The settings map on the union of all basins (in E). -/
def settingsMap (f : E) : Settings :=
  Classical.epsilon (Tracks f)

/-- Basin in E. -/
def ProfileClass.basinE (P : ProfileClass) : Set E :=
  {f | ∃ a ∈ P.settings, Tracks f a}

/-- Basin in H. -/
def ProfileClass.basin (P : ProfileClass) : Set H :=
  incl ⁻¹' P.basinE

/-- The ancient slice with the given settings. -/
def slice (a : Settings) : E :=
  translate (-a.2.1) (past a.2.2 (-a.1))

/-- Restart and zoom. -/
def restart (t : ℝ) (z : R3) (r : ℝ) (f : E) : E :=
  dilate r (translate z (S t f))

/-- Undo the restart: convert settings back to the original frame. -/
def undo (t : ℝ) (z : R3) (r : ℝ) (a : Settings) : Settings :=
  (t + r^2 * a.1, z + r • a.2.1, F (log r) a.2.2)

/-- Error in settings, using the clock-invariant metric on the poses. -/
def settingsError (a b : Settings) : ℝ :=
  dist a.1 b.1 + dist a.2.1 b.2.1 + poseDist a.2.2 b.2.2

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
