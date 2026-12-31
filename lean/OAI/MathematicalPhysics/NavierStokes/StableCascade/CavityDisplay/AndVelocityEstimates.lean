module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.RadialHomotopy
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.Analysis.Calculus.JetBounds.Holder

/-!
# Cavity display and velocity estimates

See Paper IV §GV. The physical solution keeps a much higher-order
ledger than the wake passed to the chamber model. Once we have a literal
cavity solution behaving as in the model, we can invoke tame estimates:
from an IC cost, drift cost and a cheap sup bound, the upgrade of the
**whole** literal solution through order `m` (with smoothing at corners)
is inexpensive. On preload we can get the extra orders at later times
without even an IC cost.

The estimates shared across minus and main chambers here do not know
about year boundaries, poses, or the game. We also do not glue across
assignments. We validate the pose-free display and velocity receipt on
an entire room segment, with a tail hypothesis on that segment whenever
charging exterior peeks and gust errors.

`Table` is the pointwise receipt guarantee; `Deals` its step class.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CavityDisplay

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField PhysicalCascade Metric

/-!
## The deleted-core proxy

Velocity proxies on the reporting tapes will use the smooth kernel obtained
by deleting a small-scale singular core from the chamber Biot–Savart kernel.
Both subtractions and cutoffs are chosen so as to preserve the solenoidal
condition exactly. `shelf` (finite order) and `rack` (Gevrey) are convenience
packagings. For estimates and cadence hypotheses see `BoxTheory`.
-/

/-- Velocity proxy. Here `0 < r ≤ L`; extend the formula to all inputs. -/
def box {𝕜 : Type} [RCLike 𝕜] (L r : ℝ) (f : R3 → V 3 𝕜) :=
  biotSavart L f - biotSavart r f

/-- Tape reporting the velocity proxy. -/
def shelf (L r : ℝ) (m : ℕ) (w : ℝ → R3 → R3) : SmTime m L :=
  Classical.epsilon fun F => ∀ t, ⇑(F t) = box L r (w t)

/-- Tape reporting the velocity proxy at Gevrey-2 radius `d`. -/
def rack (L r d : ℝ) (w : ℝ → R3 → R3) : Cad (SolG d L) :=
  Classical.epsilon fun F => ∀ t, ⇑(F t) = box L r (w t)

/-!
## Intrinsic cavity physics

This is **one** positive-time segment of a memory chamber (or the Main
chamber's continuation after the assignment). We distinguish

* intrinsic vorticity `w`: periodic, solves the vorticity equation,
* display `q`: full-space extension by trim (for jumps and physical estimates),
* proxy: observable velocity from a deleted kernel (for velocity feedback).

These are in slot units **before** the external pose/push. Here and
in uses of `Span`, the real index `i` and the time interval are free.
-/

variable [Scale] [Params]

abbrev VF := R3 → R3

/-- Outer radius for the display trim. -/
abbrev cut (i : ℕ) := acr 1067 i / 4

/-- Spatial display operator for a vorticity snapshot. -/
def display (i : ℕ) : VF → VF := trim 0 (cut i / 2) (cut i)

/-- Raw data of one segment. -/
structure Span where
  ν : ℝ → ℝ
  σ : ℝ → ℝ
  H : ℝ → VF
  w : ℝ → VF
  /-- Chamber advection velocity. -/
  v : ℝ → VF

namespace Span
variable (s : Span) (i : ℕ)

def q (t : ℝ) : VF := display i (s.w t)

def source (t : ℝ) : VF :=
  fun x => s.ν t • coordLaplacian (s.w t) x - lieTwo (s.v t) (s.w t) x

def qdot (t : ℝ) : VF := display i (s.source t)

def proxy (r : ℝ) (t : ℝ) : VF := box (cash 218 i) r (s.w t)

/-- Literal realization in slot units. The cheap bound on vorticity is
used here on literal solutions, not a requirement on a nominal model. -/
structure Lit (I : Set ℝ) : Prop where
  visc : ContinuousOnR s.ν I
  visc_mem : ∀ t ∈ I, s.ν t ∈ Icc ((scalePower Expo.visc i) ^ (-3 : ℝ)) 1
  rate : ContinuousOnR s.σ I
  rate_le : ∀ t ∈ I, |s.σ t| ≤ 2
  drift : CxRPer ∞ (cash 218 i) s.H I
  drift_le : ∀ t ∈ I, ∀ x, ‖s.H t x‖ ≤ (scalePower Expo.visc i) ^ 2
  wind : ∀ t ∈ I, s.v t = s.H t + s.σ t • biotSavart (cash 218 i) (s.w t)
  whirl : CxPer ∞ (cash 218 i) s.w I
  cheap : ∀ t ∈ I, ∀ x, ‖s.w t x‖ ≤ vpow 0.0000001 i
  sol : ∀ t ∈ I, coordDivergence (s.w t) = 0
  pde : VorticityEquation s.ν s.v 0 s.w I

/-- Ingredients for a thermal charge on `[a,b]`. The `D` here is a
fee parameter, not the chamber seal. -/
structure Loaded (a b D : ℝ) : Prop extends s.Lit i (Icc a b) where
  ic : bcNorm m (s.w a) ≤ D
  pace : ∀ t ∈ Icc a b, bcNorm m (s.H t) ≤ D

/-- Literal room receipt up to vorticity inputs and the issued velocity tape. -/
structure Fee (a b D r : ℝ) (F : SmTime 1000200 (cash 218 i)) : Prop
    extends s.Loaded i a b D where
  on : ∀ t ∈ Ico a b, ⇑(F t) = s.proxy i r t
  off : ∀ t ∉ Ico a b, F t = 0

end Span

abbrev writerRad (i : ℕ) := (cash 210.6 i)⁻¹
abbrev postRad (i : ℕ) := (big 350 i)⁻¹

/-! ## Through estimates -/

/-- Sufficient margins for a one-segment charge. -/
structure Margin (i : ℕ) (D U : ℝ) : Prop where
  base : 1 ≤ D
  growth : vpow 1e40 i * D ^ 16 ≤ U
  cap : U ≤ high 950 i

/-- Neighborhood-of-core radius containing all vortical assays. -/
abbrev cabin (i : ℕ) := acr 1067 i / 20

/-- Accuracy for peek and tail errors. -/
abbrev tailPrice (i : ℕ) := chilly 0.0101 i

/-- Range of deletion radii (also assumes a positive lower bound). -/
def Usable (i : ℕ) (r : ℝ) : Prop := r ∈ Icc (postRad i) 1

namespace Span
variable (s : Span) (i : ℕ) (a b : ℝ)

/-- Through-jets, smoothing and oscillation; holds irrespective of tails. -/
structure Warm (U : ℝ) : Prop where
  smooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (s.q i t)
  sol : ∀ t ∈ Icc a b, coordDivergence (s.q i t) = 0
  support : ∀ t ∈ Icc a b, Function.support (s.q i t) ⊆ {x | ‖x‖ ≤ cut i}
  jet : ∀ t ∈ Icc a b, JetBoundOn m 1 1 (s.q i t) univ U
  cheap : ∀ t ∈ Icc a b, ∀ x, ‖s.q i t x‖ ≤ vpow 0.0000002 i

  dt : HasDtR (s.q i) (s.qdot i) (Icc a b)
  dot : ∀ t ∈ Icc a b, ∀ x, ‖s.qdot i t x‖ ≤ U
  pde : ∀ t ∈ Icc a b, ∀ x, ‖x‖ ≤ cabin i →
    s.qdot i t x = s.ν t • coordLaplacian (s.q i t) x - lieTwo (s.v t) (s.q i t) x

  holder : ∀ t ∈ Icc a b, vpow (-3) i ≤ t - a →
    HolderJetOn m 0.5 1 (s.q i t) (closedBall 0 (cabin i)) U
  oscillation {r} : Usable i r → ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b,
    JetBoundOn 1000200 1 1 (s.proxy i r t - s.proxy i r t') univ (U * |t - t'|)

  /-- Early (tiny vorticity) velocity receipt; globally by the compact trim. -/
  free : ∀ t ∈ Icc a b, (∀ x, ‖s.w t x‖ ≤ (big 302 i)⁻¹) →
    JetBoundOn 1 1 1 (biotSavart 0 (s.q i t)) univ ((big 301 i)⁻¹)

/-- Tail criterion needed to peek through the display. `seat` may be any
predicate on positions; clearance of the remote annulus follows at
once from seat containment. -/
structure Covered (r : ℝ) (seat : ℝ → R3 → Prop) : Prop where
  usable : Usable i r
  small : ∀ t ∈ Icc a b, ∀ x, seat t x → ‖x‖ ≤ cabin i
  tail : ∀ t ∈ Icc a b, ∀ x, ‖x‖ ≤ 0.39 * cash 218 i → ¬ seat t x →
    ∀ y ∈ closedBall x r, ‖s.w t y‖ ≤ chilly 0.0105 i

/-- Exterior receipts. -/
structure Sealed (r : ℝ) (seat : ℝ → R3 → Prop) : Prop where
  q_tail : ∀ t ∈ Icc a b, ∀ x, ¬ seat t x → JetBoundAt 2 1 1 (s.q i t) x (tailPrice i)
  dot_tail : ∀ t ∈ Icc a b, ∀ x, ¬ seat t x → ‖s.qdot i t x‖ ≤ tailPrice i
  self_fee : ∀ t ∈ Icc a b, ∀ x, ‖x‖ ≤ 10 * rc i →
    JetBoundAt 1 1 1 (biotSavart 0 (s.q i t) - biotSavart (cash 218 i) (s.w t)) x (tailPrice i)
  peek : ∀ t ∈ Icc a b, ∀ x, ‖x‖ ≤ 10 * rc i → ¬ seat t x →
    JetBoundAt 1 1 1 (biotSavart 0 (s.q i t) - s.proxy i r t) x (tailPrice i)

end Span

/-- Receipt rules at one raw index. -/
structure Table (i : ℕ) : Prop where
  warm {s : Span} {a b D U} (h : Margin i D U) (hs : s.Loaded i a b D) :
    s.Warm i a b U
  sealedKit {s : Span} {a b D U r seat} (h : Margin i D U)
      (hs : s.Loaded i a b D) (hc : s.Covered i a b r seat) :
    s.Sealed i a b r seat
  preload {s : Span} {a b D U} (h : Margin i D U) (hs : s.Lit i (Icc a b))
      (hh : ∀ t ∈ Icc a b, bcNorm (m + 10) (s.H t) ≤ D) :
    ∀ t ∈ Icc a b, vpow (-3) i ≤ t - a → JetBoundOn (m + 10) 1 1 (s.q i t) univ U

  /-- Cargo already compact in cabin, including insertion as
  a vorticity jump. Use zero error for exact seams. -/
  cargo {f J : VF} {ε} (hf : Continuous f)
      (hc : Function.support J ⊆ {x | ‖x‖ ≤ cabin i})
      (h : ∀ x, ‖x‖ ≤ cut i → ‖f x - J x‖ ≤ ε) :
    ∀ x, ‖display i f x - J x‖ ≤ rc i * ε
  display_sub {f g : VF} (hf : Continuous f) (hg : Continuous g) :
    display i (f - g) = display i f - display i g

  /-- Small compact display entails a small exterior velocity tariff.
  Applies also to the trip. -/
  cheap_bs {f : VF}
      (hc : Function.support f ⊆ {x | ‖x‖ ≤ rc i})
      (hj : JetBoundOn 1 1 1 f univ (high 950 i))
      (hs : ∀ x, ‖f x‖ ≤ (big 301 i)⁻¹) :
    JetBoundOn 1 1 1 (biotSavart 0 f) univ ((big 300 i)⁻¹)

lemma Table.exact_cargo {i} (table : Table i) {f J : VF} (hf : Continuous f)
    (hc : Function.support J ⊆ {x | ‖x‖ ≤ cabin i}) (h : ∀ x, ‖x‖ ≤ cut i → f x = J x) :
    display i f = J := by
  have t := table.cargo hf hc (ε := 0) fun x hx => by rw [h x hx, sub_self, norm_zero]
  simp only [mul_zero, norm_le_zero_iff, sub_eq_zero] at t
  exact funext t

class Deals : Prop where
  good : Ev i, Table i

end StableCascade.CavityDisplay

end

end OAI.MathematicalPhysics.NavierStokes
