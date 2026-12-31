module

public import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Statement
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Profiles
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ReturnHistory

/-!
# Target conclusions of Paper V §§9.1–9.3

`Story` bundles here:
* 9.1: limiting parameters and history-wise phase and orientation increments;
* 9.2: a common limit for velocity fields;
* 9.3: the raw ancient flow returning up to rotation, and tracking;
* also its profile class in viscosity-one units, with basin interior (§9.5).

Throughout, raw viscosity is `ν = V⁻²`. For the viscosity-one states here
we choose phase so that (s=0) corresponds to (s=0) in raw units (the
paper also shifts by log V). Thus `Story.unit` states the conversion
without a time shift.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp
  Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Filter _root_.MeasureTheory Set
open Real (sqrt exp log)

variable {ν : ℝ}

namespace Plume

variable (p : Plume ν)

def r (i : ℕ) : ℝ := sqrt (2 * (p.T - p.τ i))
def L (i : ℕ) : ℝ := p.r i / p.ℓ i
def b (i : ℕ) : R3 := (p.ℓ i)⁻¹ • (p.U i)⁻¹ (p.z - p.O i)
def s (i : ℕ) : ℝ := -log (p.r i)

def Z (s : ℝ) (x : R3) : R3 :=
  exp (-s) • p.vel (p.T - exp (-s)^2 / 2) (p.z + exp (-s) • x)

def w (i : ℕ) (x : R3) : R3 :=
  (p.U i)⁻¹ (p.Z (p.s i) (p.U i x))

end Plume

/-- Limiting frame data and phase shifts. -/
structure Frames {ν : ℝ} (A : Set (Plume ν)) (n : ℝ) where
  μ : ℝ
  R : O3
  L : ℝ
  b : R3
  D : ℝ
  D_def : D = -log μ
  D_pos : 0 < D
  range : μ ∈ Icc (1 / (2*n)) (2/n)
  proper : O3.det R = 1
  phase : Plume ν → ℝ
  pose : Plume ν → O3
  det : ∀ p ∈ A, O3.det (pose p) = 1
  ratio : ∀ p ∈ A, Decays fun i => dist (p.μ i) μ
  rot : ∀ p ∈ A, Decays fun i => dist (p.R i) R
  length : ∀ p ∈ A, Decays fun i => dist (p.L i) L
  center : ∀ p ∈ A, Decays fun i => dist (p.b i) b
  phases : ∀ p ∈ A, Decays fun i => dist (p.s i) (phase p + i * D)
  rotations : ∀ p ∈ A, Decays fun i => dist (p.U i) (pose p * R^i)

/-- Exponential decay in L⁴. -/
def DecaysFour {α : Type} [Preorder α] [ExponentialParameter α] (f : α → R3 → R3) : Prop :=
  (∀ᶠ i in atTop, MemLp (f i) 4 volume) ∧ Decays fun i => (eLpNorm (f i) 4 volume).toReal

def rawState (h : ℝ → AncientLimits.Profile) (s : ℝ) (x : R3) : R3 :=
  exp (-s) • h (-(exp (-s)^2 / 2)) (exp (-s) • x)

def trackingError (p : Plume ν) (h : ℝ → AncientLimits.Profile) (U : O3) (a s : ℝ) (x : R3) : R3 :=
  p.Z s x - U (rawState h (s-a) (U⁻¹ x))

/-- The limiting ancient flow and the resulting viscosity-one class. -/
structure Story (A : Set (Plume ν)) (n P V : ℝ) extends Frames A n where
  h : ℝ → AncientLimits.Profile
  realizes : ∃ (B c : ℝ) (seq : ℕ → AncientLimits.Zoom ν B), AncientLimits.Shrinks seq ∧
    0 < c ∧ AncientLimits.AncientLimit c seq h
  envelope : ∀ t < 0, ∀ x, ‖h t x‖ ≤ P / (sqrt (-t) + ‖x‖)
  starts : ∀ p ∈ A, DecaysFour fun i => p.w i - rawState h 0
  periodic (s : ℝ) (x : R3) :
    rawState h (s+D) x = R (rawState h s (R⁻¹ x))
  tracks : ∀ p ∈ A, DecaysFour (trackingError p h (pose p) (phase p))
  jets : ∀ p ∈ A, ∀ k : ℕ, ∃ δ : ℝ → ℝ, Decays δ ∧ ∀ᶠ s in atTop,
    let e := trackingError p h (pose p) (phase p) s
    ContDiff ℝ k e ∧ ∀ x, ‖iteratedFDeriv ℝ k e x‖ ≤ δ s
  profile : ProfileClass
  y : E
  mem : y ∈ profile.poses
  returns : Returns y D R
  unit (s : ℝ) (x : R3) : (F s y).bcf (V • x) = V • rawState h s x
  /-- Tracking for the temporal conversion of §9.5. -/
  unit_tracks : ∀ p ∈ A, ∀ f : H, f.val = p.f →
    Tracks (ν⁻¹ • incl f) (ν * p.T, p.z, rotate (pose p) (F (-log V - phase p) y))
  opens : (interior profile.basin).Nonempty

/-- From locking and localization to the returning profile. -/
class StoryTheory : Prop where
  tell {ν n P V : ℝ} (hV : 0 < V) (hν : ν = (V^2)⁻¹) (hn : 4 ≤ n) (hP : 0 < P)
      {A : Set (Plume ν)} (good : ∀ p ∈ A, Plume.Good p n P) (starter : Starter A)
      (locks : Locks A) :
      A.Nonempty ∧ Nonempty (Story A n P V)

/-! ## Basic bounds on the scaling parameters -/

variable {n P : ℝ} {A : Set (Plume ν)} {p : Plume ν}

open Topology

namespace Plume.Good

variable (g : p.Good n P)

include g

theorem T_pos : 0 < p.T := (g.time 0).1.trans_lt (g.time 0).2

theorem r_pos (i : ℕ) : 0 < p.r i := Real.sqrt_pos.mpr (by
  have := sub_pos.mpr (g.time i).2; positivity)

theorem r_sq (i : ℕ) : p.r i ^ 2 = 2 * (p.T - p.τ i) := Real.sq_sqrt (by
  have := sub_pos.mpr (g.time i).2; positivity)

theorem clock (i : ℕ) : exp (-p.s i) = p.r i := by
  rw [s, neg_neg, Real.exp_log (g.r_pos i)]

theorem at_start (i : ℕ) : p.T - p.r i ^ 2 / 2 = p.τ i := by rw [g.r_sq]; ring

theorem s_strictMono : StrictMono p.s := strictMono_nat_of_lt_succ fun i => by
  apply neg_lt_neg
  apply Real.log_lt_log (g.r_pos _)
  rw [← sq_lt_sq₀ (g.r_pos _).le (g.r_pos _).le, g.r_sq, g.r_sq]
  gcongr
  exact g.next _

theorem L_mul (i : ℕ) : p.L i * p.ℓ i = p.r i := div_mul_cancel₀ _ (g.pos i).ne'

theorem one_le_L (i : ℕ) : 1 ≤ p.L i := by
  rw [L, le_div_iff₀ (g.pos i), one_mul,
    ← sq_le_sq₀ (g.pos i).le (g.r_pos i).le, g.r_sq]
  linarith [(g.remaining i).1]

theorem L_pos (i : ℕ) : 0 < p.L i := one_pos.trans_le (g.one_le_L i)

theorem L_sq_le (i : ℕ) : p.L i ^ 2 ≤ 6 := by
  rw [L, div_pow, g.r_sq, div_le_iff₀ (pow_pos (g.pos i) 2)]
  linarith [(g.remaining i).2]

theorem L_le (i : ℕ) : p.L i ≤ 3 := (sq_le_sq₀ (g.L_pos i).le (by norm_num)).mp
  ((g.L_sq_le i).trans (by norm_num))

theorem μ_pos (i : ℕ) : 0 < p.μ i := div_pos (g.pos _) (g.pos i)

theorem μ_le (hn : 4 ≤ n) (i : ℕ) : p.μ i ≤ 1/2 :=
  (g.ratio i).2.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))

theorem b_le (i : ℕ) : ‖p.b i‖ ≤ P := by
  rw [b, norm_smul, norm_inv, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (g.pos i).le,
    inv_mul_le_iff₀ (g.pos i), ← dist_eq_norm, mul_comm]
  exact g.origin i

theorem ℓ_decay (hn : 4 ≤ n) : Decays p.ℓ := by
  refine Decays.geometric_iff.mpr ⟨1/2, ⟨by norm_num, by norm_num⟩, _, g.pos 0, fun i => ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ (1/2)]
    exact ((div_le_iff₀ (g.pos i)).mp (g.μ_le hn i)).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

theorem r_decay (hn : 4 ≤ n) : Decays p.r :=
  ((g.ℓ_decay hn).const_mul (by norm_num : (0:ℝ) ≤ 3)).mono <|
    Eventually.of_forall fun i => (g.L_mul i).symm.trans_le
      (mul_le_mul_of_nonneg_right (g.L_le i) (g.pos i).le)

theorem r_limit (hn : 4 ≤ n) : Tendsto p.r atTop (𝓝 0) :=
  (g.r_decay hn).tendsto (Eventually.of_forall fun i => (g.r_pos i).le)

end Plume.Good

theorem Frames.tendsto_residual (d : Frames A n) (hp : p ∈ A) :
    Tendsto (fun i => p.s i - (d.phase p + i * d.D)) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_zero_right, ← dist_eq_norm]
  exact (d.phases p hp).tendsto (Eventually.of_forall fun _ => dist_nonneg)

theorem Frames.tendsto_increment (d : Frames A n) (hp : p ∈ A) :
    Tendsto (fun i => p.s (i+1) - p.s i) atTop (𝓝 d.D) := by
  have h := d.tendsto_residual hp
  have h' := ((h.comp (tendsto_add_atTop_nat 1)).sub h).add_const d.D
  rw [sub_zero, zero_add] at h'
  refine h'.congr (fun i => ?_)
  dsimp
  push_cast
  ring

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
