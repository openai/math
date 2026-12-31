module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.LinearSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.RadialSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.HarborDefs
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
open Real Filter Euler Triple
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.Pair

/-- Block affine frame (translation in east, east matrix, north matrix). -/
abbrev BendFrame := Pair × Pair.End × Pair.End

def action (b : BendFrame) (x : Center 3) : Center 3 :=
  (b.2.1 x.1 + b.1, b.2.2 x.2)

/-- Model of the incoming and outgoing ends. -/
structure Profile where
  /-- Spatial cuts, with planar counterparts. -/
  cut : Side → ℝ × Port 3 → RPt 3
  /-- Asymptotic value of the longitudinal pair. Parametrized by the Euler
  ejection amplitude. -/
  arm : Side → ℝ → Pair
  /-- Frame, depending on spin multiplier and amplitude. -/
  frame : Side → Pair → BendFrame

namespace Profile
variable (P : Profile)

/-- Limiting data in units with center divided by the spin scale. -/
def endpoint (s : Side) (u : ℝ) (x : Center 3) (a : ℝ) : Port 3 :=
  (action (P.frame s (u,a)) x, P.arm s a)

/-- Compatibility over an amplitude interval. The twin property will
allow attaching the sections to e.g. docks. -/
structure Good (m : Wedge) (h ρ M : ℝ) : Prop where
  arm_eq (s) (a) : P.arm s a = (armCuts.armAt s m ρ h a).2
  small {a} (ha : |a| < M) : armCuts.SmallAt m ρ h a
  twin (s) {a} (ha : |a| < M) :
    TwinAt m h ρ (m.frame.slice s ρ h) (P.cut s) (P.arm s a)
  good (s) {a} (ha : |a| < M) : ∀ᶠ p in 𝓝 (1,a),
    ContDiffAt ℝ ∞ (P.frame s) p ∧
    Function.Bijective (P.frame s p).2.1 ∧ Function.Bijective (P.frame s p).2.2

end Profile

/-- Parameter tuple for a family of turns:
(u, x, a, a'), with
* u near 1, `spin = σₙ u`;
* x a bend parameter;
* (a,a') the Euler amplitudes, past then future.
-/
abbrev Param := ℝ × Center 3 × Pair

/-- The limiting past endpoint. -/
def Profile.limitPast (P : Profile) (p : Param) : Port 3 :=
  P.endpoint .past p.1 p.2.1 p.2.2.1

/-- The limiting future endpoint with rotation angle pair `ψ u`. -/
def Profile.limitFuture (P : Profile) (ψ : ℝ → Pair) (p : Param) : Port 3 :=
  P.endpoint .future p.1 (rotate (ψ p.1) p.2.1) p.2.2.2

/-- The actual point for endpoint data `w`. -/
def Profile.point (P : Profile) (s : Side) (σ u : ℝ) (w : Port 3) : RPt 3 :=
  P.cut s (σ * u, portScale σ w)

/-- The rotation family is available in the limit of actual turns,
with smooth convergence near any bend parameter and amplitudes in range. -/
def Available (m : Wedge) (h : ℝ) (σ : ℕ → ℝ) (M : ℝ) (P : Profile) (ψ : ℝ → Pair) : Prop :=
  ∀ (x : Center 3) {a a' : ℝ}, |a| < M → |a'| < M →
    let p : Param := (1, x, a, a')
    ∃ w w' : ℕ → Param → Port 3,
      CConv ∞ atTop p w P.limitPast ∧
      CConv ∞ atTop p w' (P.limitFuture ψ) ∧
      FlowsAlong (atTop ×ˢ 𝓝 p) (fun _ => m) (fun _ => h)
        (fun np => P.point .past (σ np.1) np.2.1 (w np.1 np.2))
        (fun np => P.point .future (σ np.1) np.2.1 (w' np.1 np.2))

/-- One period of the bend modes (at a spiral Euler frame). -/
def period (m : Wedge) : ℝ := 2 * π / Hom.freq m.frame.k₂

def spinSeq (m : Wedge) (σ₀ : ℝ) (n : ℕ) : ℝ :=
  σ₀ * exp (-period m * n)

/-- Repeated turns, all multiplicities on one spin sequence. -/
def Series (m : Wedge) (h : ℝ) (σ : ℕ → ℝ) (θ : ℝ → Pair) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ P : Profile,
    P.Good m h ρ M ∧ ∀ k : ℕ, Available m h σ M P (fun u => (k : ℝ) • θ u)

/-- The repeated turn theorem. -/
def Spec : Prop :=
  ∀ m : Wedge, m.Pos → 11/8 ≤ m.nu →
    ∃ (σ₀ : ℝ) (θ : ℝ → Pair), 0 < σ₀ ∧ Phases θ ∧
      Series m (-1/2) (spinSeq m σ₀) θ

variable {m : Wedge} (hν : 11/8 ≤ m.nu)

theorem freq_eq (m : Wedge) : Hom.freq m.frame.k₂ = Transmission.freq m.nu := by
  rw [m.frame_k₂, Hom.freq, Transmission.freq]
  congr 1
  ring

theorem spinSeq_pos (m : Wedge) {σ₀ : ℝ} (hσ : 0 < σ₀) (n : ℕ) :
    0 < spinSeq m σ₀ n :=
  mul_pos hσ (exp_pos _)

include hν

theorem k₂_lt : m.frame.k₂ < -1/8 := by
  rw [m.frame_k₂]
  linear_combination hν

theorem period_pos : 0 < period m :=
  div_pos (mul_pos zero_lt_two pi_pos) (Hom.freq_pos (k₂_lt hν))

theorem freq_mul_period : Hom.freq m.frame.k₂ * period m = 2 * π :=
  mul_div_cancel₀ _ (Hom.freq_pos (k₂_lt hν)).ne'

theorem spinSeq_tendsto (σ₀ : ℝ) : Tendsto (spinSeq m σ₀) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
    (neg_neg_of_pos (period_pos hν))
  have h := (tendsto_exp_atBot.comp ht).const_mul σ₀
  rw [mul_zero] at h
  exact h

end OAI.MathematicalPhysics.NewtonianGravity.Two.Turn
