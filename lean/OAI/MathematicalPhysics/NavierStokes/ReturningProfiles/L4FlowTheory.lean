module
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4Flow
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation
public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.Equation
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Interface: regular evolution (Lemma 7.1, L⁴ part)

Proofs use the Volterra local theory
and its complex-shift variant at the exponents `4,2`.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public section
noncomputable section
open Set Filter _root_.MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-- The order-`j` spatial derivative (as bounded continuous function,
given `j` directions), for positive-time velocities. -/
@[no_expose]
def spatialJet (j : ℕ) (f : E) : R3 [×j]→L[ℝ] (R3 →ᵇ R3) :=
  iteratedFDeriv ℝ j (fun y => (translate y f).bcf) 0

def jetEval {j : ℕ} (x : R3) :
    (R3 [×j]→L[ℝ] (R3 →ᵇ R3)) →L[ℝ] (R3 [×j]→L[ℝ] R3) :=
  ContinuousLinearMap.compContinuousMultilinearMapL _ _ _ _
    (BoundedContinuousFunction.evalCLM ℝ x)

theorem norm_jetEval_le {j : ℕ} (x : R3) (v : R3 [×j]→L[ℝ] (R3 →ᵇ R3)) :
    ‖jetEval x v‖ ≤ ‖v‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun w =>
    ((v w).norm_coe_le_norm x).trans (v.le_opNorm w)

/--
The mild solution on L⁴-solenoidal at viscosity one.
Regularity, analytic dependence, symmetries, compatibility
with Sobolev and bounded velocity theories.
-/
class FlowTheory : Prop where
  life_pos (f : E) : 0 < life f
  solves {f : E} {T : ℝ} (hT : T < life f) : Solves f T (fun t => S t f)
  maximal {f : E} {T : ℝ} {u : ℝ → E} (hu : Solves f T u) :
    T < life f ∧ EqOn u (fun t => S t f) (Icc 0 T)

  /- Restart. -/
  S_zero (f : E) : S 0 f = f
  life_S {f : E} {t : ℝ} (ht : 0 ≤ t) (h : t < life f) :
    life (S t f) = life f - t
  lt_life_S_iff {f : E} {s t : ℝ} (hs : 0 ≤ s) (h : s < life f) :
    t < life (S s f) ↔ ((s + t : ℝ) : EReal) < life f
  -- Both sides zero when s+t reaches or exceeds lifespan.
  S_add (f : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    S (s + t) f = S t (S s f)

  /- Continuity. -/
  eventually_lt_life {f : E} {t : ℝ} (h : t < life f) : ∀ᶠ g in 𝓝 f, t < life g
  isOpen_lt_life : IsOpen {p : ℝ × E | p.1 < life p.2}
  continuousAt_S {f : E} {t : ℝ} (h : t < life f) :
    ContinuousAt (fun p : ℝ × E => S p.1 p.2) (t, f)
  lipschitz_S {f : E} {T : ℝ} (h : T < life f) :
    ∃ K : ℝ≥0, ∃ s ∈ 𝓝 f, ∀ t ≤ T, LipschitzOnWith K (S t) s

  /- Analyticity, also after translation (giving W^{j,4}). -/
  analytic_S {f : E} {t : ℝ} (h : t < life f) : AnalyticAt ℝ (S t) f
  analytic_joint {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) :
    AnalyticAt ℝ (fun p : ℝ × E => S p.1 p.2) (t, f)
  analytic_translate {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) (x : R3) :
    AnalyticAt ℝ (fun p : ℝ × E × R3 => translate p.2.2 (S p.1 p.2.1)) (t, f, x)
  backward_unique {f g : E} {t : ℝ}
      (hf : t < life f) (hg : t < life g) (he : S t f = S t g) :
    f = g

  /- Positive-time representatives. -/
  bcf_ae {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) :
    (S t f).val =ᵐ[volume] (S t f).bcf
  analytic_bcf {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) :
    AnalyticAt ℝ (fun p : ℝ × E => (S p.1 p.2).bcf) (t, f)
  analytic_point {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) (x : R3) :
    AnalyticAt ℝ (fun p : ℝ × E × R3 => (S p.1 p.2.1).bcf p.2.2) (t, f, x)
  analytic_spatialJet {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) (j : ℕ) :
    AnalyticAt ℝ (fun p : ℝ × E => spatialJet j (S p.1 p.2)) (t, f)
  spatialJet_apply {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) (j : ℕ) (x : R3) :
    jetEval x (spatialJet j (S t f)) = iteratedFDeriv ℝ j ((S t f).bcf : R3 → R3) x

  /- Linearized flow; compactness for Lemma 7.3. -/
  fderiv_bcf_ae {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) (v : E) :
    (fderiv ℝ (S t) f v).val =ᵐ[volume] fderiv ℝ (fun g => (S t g).bcf) f v
  compact_fderiv {f : E} {t : ℝ} (ht : 0 < t) (h : t < life f) :
    IsCompactOperator (fderiv ℝ (S t) f - heatE t : E →L[ℝ] E)

  /- Symmetries. -/
  life_zero : life 0 = ⊤
  S_zero_data (t : ℝ) : S t 0 = 0
  life_translate (z : R3) (f : E) : life (translate z f) = life f
  life_rotate (Q : R3 ≃ₗᵢ[ℝ] R3) (f : E) : life (rotate Q f) = life f
  lt_life_dilate {r : ℝ} (hr : 0 < r) {f : E} {t : ℝ} :
    t < life (dilate r f) ↔ ((r ^ 2 * t : ℝ) : EReal) < life f
  S_translate (z : R3) (t : ℝ) (f : E) :
    S t (translate z f) = translate z (S t f)
  S_rotate (Q : R3 ≃ₗᵢ[ℝ] R3) (t : ℝ) (f : E) :
    S t (rotate Q f) = rotate Q (S t f)
  S_dilate {r : ℝ} (hr : 0 < r) (t : ℝ) (f : E) :
    S t (dilate r f) = dilate r (S (r ^ 2 * t) f)

  /- Compatibility with the bounded-velocity theory. -/
  life_mild {f : E} {g : Leb ⊤ R3} (he : f.val =ᵐ[volume] g) :
    life f = BoundedMild.lifespan 1 g
  bcf_mild {f : E} {g : Leb ⊤ R3} (he : f.val =ᵐ[volume] g)
      {t : ℝ} (ht : 0 < t) (h : t < life f) :
    ((S t f).bcf : R3 → R3) = BoundedMild.velocity 1 g t

  /- Compatibility with Sobolev evolution. -/
  life_incl (f : H) : life (incl f) = SobolevSolution.lifespan 1 1 f.val
  bcf_incl {f : H} {t : ℝ} (ht : 0 ≤ t) (h : t < SobolevSolution.lifespan 1 1 f.val) (x : R3) :
    (S t (incl f)).bcf x = SobolevSolution.solution 1 1 f.val t x
  S_incl {f : H} {t : ℝ} (ht : 0 ≤ t) (h : t < SobolevSolution.lifespan 1 1 f.val) :
    ∃ g : H, g.val = SobolevSolution.solution 1 1 f.val t ∧ S t (incl f) = incl g

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
