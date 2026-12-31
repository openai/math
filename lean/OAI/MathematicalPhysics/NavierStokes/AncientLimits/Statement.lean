module

public import OAI.MathematicalPhysics.NavierStokes.TerminalTrace.Statement
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Equation
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Curl
public import Mathlib.Topology.UniformSpace.UniformConvergence


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter _root_.MeasureTheory Set Topology
open scoped Real ENNReal BoundedContinuousFunction

namespace AncientLimits

open scoped FastVector FastLp FastSob


namespace Dot

/-- Homogeneous Sobolev frequency weight. -/
def weight (a : ℝ) (ξ : R3) : ℝ := (2 * π * ‖ξ‖) ^ a

/-- Hartley spectral synthesis for `u`, with weighted coefficients `c`. -/
def HasCoeff (a : ℝ) (u : R3 → R3) (c : SpatialL2 R3) : Prop :=
  ∃ σ : R3 → R3, Integrable σ ∧ hartleyIntegral σ = u ∧
    c =ᵐ[volume] fun ξ => weight a ξ • σ ξ

def Mem (a : ℝ) (u : R3 → R3) : Prop := ∃ c, HasCoeff a u c

/-- The weighted coefficients if they exist; otherwise zero. -/
def coeff (a : ℝ) (u : R3 → R3) : SpatialL2 R3 :=
  HartleySpace.realizing (HasCoeff a u)

variable {a : ℝ} {u : R3 → R3} {c : SpatialL2 R3}

theorem Mem.hasCoeff (h : Mem a u) : HasCoeff a u (coeff a u) :=
  HartleySpace.realizing_spec h

theorem HasCoeff.mem (h : HasCoeff a u c) : Mem a u := ⟨_, h⟩

theorem ae_weight_pos (a : ℝ) : ∀ᵐ ξ ∂volume, 0 < weight a ξ := by
  filter_upwards [volume.ae_ne (0 : R3)] with ξ hξ
  exact Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (norm_pos_iff.mpr hξ)) _

theorem HasCoeff.eq {v} (hu : HasCoeff a u c) (hv : HasCoeff a v c) : u = v := by
  obtain ⟨σ, _, rfl, hσ⟩ := hu
  obtain ⟨τ, _, rfl, hτ⟩ := hv
  funext x
  apply integral_congr_ae
  filter_upwards [hσ.symm.trans hτ, ae_weight_pos a] with ξ h hp
  rw [smul_right_injective _ hp.ne' h]

theorem injOn_coeff (a : ℝ) : Set.InjOn (coeff a) {u | Mem a u} :=
  fun _ hu _ hv h => (Mem.hasCoeff hu).eq (h.symm ▸ Mem.hasCoeff hv)

end Dot

/-! ## Profiles -/

open TerminalTrace

variable {ν B : ℝ}

/-- A bounded continuous velocity field. -/
abbrev Profile := R3 →ᵇ R3

/-- Bounded mild evolution on every compact negative time interval. -/
structure Solution (ν : ℝ) (v : ℝ → Profile) : Prop where
  div : ∀ s < 0, Solenoidal (v s)
  step : ∀ {s t : ℝ}, s < t → t < 0 →
    ((t - s : ℝ) : EReal) < BoundedMild.lifespan ν (bcfToLp ℝ (v s)) ∧
    bcfToLp ℝ (v t) = BoundedMild.solution ν (bcfToLp ℝ (v s)) (t - s)

/-- Datum, breakdown time and site, and scale of observation. -/
structure Zoom (ν B : ℝ) where
  sample : Sample ν B
  r : ℝ
  pos : 0 < r

namespace Zoom

variable (z : Zoom ν B)

def start : ℝ := -z.sample.T / z.r ^ 2

/-- The rescaled velocity, in H³. -/
def u (s : ℝ) : Sobolev 3 R3 :=
  SobolevSolution.rescale z.r z.r z.sample.z
    (SobolevSolution.solution ν 1 z.sample.data (z.sample.T + z.r ^ 2 * s))

/-- The rescaled velocity (on the interval `start < s < 0`). -/
def v (s : ℝ) : Profile := (z.u s).toBoundedContinuous

/-- Slice of interest (use when `start < -1 / 2`). -/
def W : Profile := z.v (-1 / 2)

end Zoom

def Shrinks (z : ℕ → Zoom ν B) : Prop :=
  Tendsto (fun j => (z j).r) atTop (𝓝 0)

/-- Set of limiting profiles. -/
def K (A : Set (Sample ν B)) : Set Profile :=
  { w | ∃ z : ℕ → Zoom ν B, (∀ j, (z j).sample ∈ A) ∧ Shrinks z ∧
      Tendsto (fun j => (z j).W) atTop (𝓝 w) }

/-- Adjoin rotations. -/
def rotations (S : Set Profile) : Set Profile :=
  { w' | ∃ w ∈ S, ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Q.toLinearMap.det = 1 ∧
    ∀ x, w' x = Q (w (Q.symm x)) }

open Classical in
/-- A.e. class in Lᵖ if the field belongs; otherwise zero. -/
def lp (p : ℝ≥0∞) (w : Profile) : Leb p R3 :=
  if h : MemLp w p volume then h.toLp w else 0

/-- Convergence in C on compact time intervals in a given norm. -/
structure Converges {E : Type} [MetricSpace E] (mem : Profile → Prop) (F : Profile → E)
    (z : ℕ → Zoom ν B) (v : ℝ → Profile) : Prop where
  approx : ∀ j s, s ∈ Ioo (z j).start 0 → mem ((z j).v s)
  approx_cont : ∀ j, ContinuousOn (F ∘ (z j).v) (Ioo (z j).start 0)
  limit : ∀ s < 0, mem (v s)
  cont : ContinuousOn (F ∘ v) (Iio 0)
  convergence : TendstoLocallyUniformlyOn (fun j => F ∘ (z j).v) (F ∘ v) atTop (Iio 0)

/-- Convergence of zooms to an ancient solution with the stated properties. -/
structure AncientLimit (b : ℝ) (z : ℕ → Zoom ν B) (v : ℝ → Profile) : Prop where
  start : Tendsto (fun j => (z j).start) atTop atBot
  lp_conv (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 3 < p) :
    Converges (fun w => MemLp w p volume) (lp p) z v
  dot_conv (a : ℝ) (ha : 1 / 2 < a) :
    Converges (fun w => Dot.Mem a w) (fun w => Dot.coeff a w) z v
  solution : Solution ν v
  envelope : ∀ s < 0, ∀ y, ‖v s y‖ ≤ B / (√(-s) + ‖y‖)
  lower : ∀ s < 0, b / √(-s) ≤ ‖v s‖
  log (C : Bounds) (hC : LogEstimates ν B C) : ∀ s < 0, ∀ R, C.K * √(-s) ≤ R →
    C.logGrowth (v s) (Metric.ball 0 R) (√(-s)) R
  not_lp : ∀ s < 0, ¬ MemLp (v s) 3 volume
  not_dot : ∀ s < 0, ¬ Dot.Mem (1 / 2) (v s)

/-- Properties of a set `S` of limiting profiles. Compactness (and connectedness if given
hypothesis holds) in sup norm and the same topology for each indicated norm. Each
evolve-and-rescale map, length ratio `l`, takes S *onto* itself. -/
structure Profiles (ν : ℝ) (connected : Prop) (S : Set Profile) : Prop where
  compact : IsCompact S
  conn : connected → IsConnected S
  inLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 3 < p) :
    (∀ w ∈ S, MemLp w p volume) ∧ IsEmbedding (S.domRestrict (lp p))
  inDot (a : ℝ) (ha : 1 / 2 < a) :
    (∀ w ∈ S, Dot.Mem a w) ∧ IsEmbedding (S.domRestrict (fun w => Dot.coeff a w))
  invariant (l : ℝ) (hl : l ∈ Ioo (0 : ℝ) 1) :
    ∃ F : Profile → Profile, F '' S = S ∧ ∀ w ∈ S,
      let f := bcfToLp ℝ w
      let t : ℝ := -(l ^ 2) / 2 - (-1 / 2)
      (t : EReal) < BoundedMild.lifespan ν f ∧
      ∀ y, F w y = l • contRep (BoundedMild.solution ν f t) (l • y)

/-- Change scale. -/
def Zoom.scale (z : Zoom ν B) (l : ℝ) (hl : 0 < l) : Zoom ν B :=
  ⟨z.sample, l * z.r, mul_pos hl z.pos⟩

/-- Profiles are separated at nearby scales. Uniform in samples. -/
def Separation (ν B : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ R > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ z : Zoom ν B, z.r < r₀ → z.start < -1 / 2 ∧
      ∀ h ∈ Ioo (-δ) 0,
        ∃ y ∈ Metric.ball (0 : R3) R, c * |h| <
          ‖(z.scale (Real.exp h) (Real.exp_pos _)).W y - z.W y‖

/-! ## Results -/

structure Results (ν B b : ℝ) : Prop where
  zoom (z : Zoom ν B) (s : ℝ) (y : R3) :
    z.v s y = z.r • z.sample.vel (z.sample.T + z.r ^ 2 * s) (z.sample.z + z.r • y)
  extract (z : ℕ → Zoom ν B) (hz : Shrinks z) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v, AncientLimit b (z ∘ φ) v
  logConstants : ∃ C, LogEstimates ν B C
  limits (A : Set (Sample ν B)) :
    Profiles ν (IsConnected (Sample.data '' A)) (K A) ∧
    Profiles ν (IsConnected (Sample.data '' A)) (rotations (K A))
  separation : Separation ν B
  nontrivial (f : Sample ν B) : (K {f}).Nontrivial

/-- Extraction, analysis of limits, separation. The lower constant `b` depends only on ν. -/
def Theorem : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ b > (0 : ℝ), ∀ B : ℝ, 0 < B → Results ν B b

/-- Existence of a bounded ancient solution which is nonconstant (even on every slice). -/
def Counterexample : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ v : ℝ → Profile, Solution ν v ∧
    (∃ C, ∀ s < 0, ‖v s‖ ≤ C) ∧ (∀ s < 0, ∃ x y, v s x ≠ v s y)

end AncientLimits

end

end OAI.MathematicalPhysics.NavierStokes
