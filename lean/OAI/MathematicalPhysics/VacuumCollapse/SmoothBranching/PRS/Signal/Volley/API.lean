module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Fan.Fan
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps

/-!
# Single-source retarded solutions (PRS III.D)

Below any finite horizon and testing within a fixed-radius cylinder,
we can define a weak retarded field starting from a path source.
We use the test operator `Q`, so in physical applications this is the adjoint of `P`;
in zoom we can use a rescaled test operator without reference to a physical one.

Results include crude bounds on this field (even under parameter variation),
local covariance of the field under short zooms, support and compatibility
with packet solutions. These get paired with optical test estimates to
describe the short-link kernel.

Also ordinary smooth retarded solves for regular sources, including
the exponential cost bound for `volley`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Set Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Stab.Port Stab.Port.Control Shard

/-- Where we can test against a retarded wave. -/
def room (T : ℝ) : Set (V 4) := {x | x 0 < T ∧ rad (sp x) < 0.2}

def Inside (T : ℝ) (s : Source) (r : ℝ) : Prop :=
  ∀ t ∈ Icc s.start T, rad (sp (s.path t)) ≤ r

/-- Good finite segment of a source. -/
structure Runs (T : ℝ) (s : Source) : Prop where
  le : s.start ≤ T
  path : ContinuousOn s.path (Icc s.start T)
  amt : ContinuousOn s.amt (Icc s.start T)
  time (t) : t ∈ Icc s.start T → s.path t 0 = t
  inside : Inside T s 0.2

/-- Hypotheses for superposition on physical beams.
Sources stay in range through the horizon, with path time known also later on. -/
structure InBeam (T : ℝ) (L : Set Desk) (s : Desk → Source) : Prop where
  le (l) : l ∈ L → (s l).start ≤ T
  time (l) : l ∈ L → ∀ t, (s l).start ≤ t → (s l).path t 0 = t
  inside (l) : l ∈ L → Inside T (s l) 0.2
  start (l) : l ∈ L → ContinuousAt (fun k => (s k).start) l
  path (l) : l ∈ L → ∀ t ∈ Icc (s l).start T,
    ContinuousAt (fun q : Desk × ℝ => (s q.1).path q.2) (l,t)
  amt (l) : l ∈ L → ∀ t ∈ Icc (s l).start T,
    ContinuousAt (fun q : Desk × ℝ => (s q.1).amt q.2) (l,t)

def Inward (Q : Forecast) : Prop :=
  ∀ x : V 4, rad (sp x) = 0.12 → ∀ v : V 4, bil ((Q x).a)⁻¹ v v ≤ 0 →
    0 < v 0 → sp x ⬝ᵥ sp v < 0

/-! ## Changes of scale -/

/-- View coefficients in time-shifted coordinates. -/
def shift (Q : Forecast) (τ : ℝ) : Forecast := fun y => Q (tx τ 0 + y)

/-- Source viewed on a zoom time window at scale `σ` around `x`. -/
structure View (s : Source) (x : V 4) (σ T' : ℝ) (s' : Source) : Prop where
  start : s.start = x 0 + σ * s'.start
  path (t) : t ∈ Icc s'.start T' → s.path (x 0 + σ*t) = x + σ • s'.path t
  amt (t) : t ∈ Icc s'.start T' → s.amt (x 0 + σ*t) = s'.amt t

/-! ## Parameters -/

abbrev Θ := V 3 × ℝ

/-- Coefficient regularity on a family. -/
structure CoeffFamily (A : Set Θ) (Q : Θ → Forecast) : Prop where
  windy (θ) : θ ∈ closure A → Windy (Q θ)
  smooth (θ) : θ ∈ closure A → ∀ x, ContDiffAt ℝ ∞ (Function.uncurry Q) (θ,x)

/-- And quantitative control on a slab. -/
structure CoeffBounds (m : ℕ) (M : ℝ) (A : Set Θ) (J : Set ℝ) (Q : Θ → Forecast) : Prop where
  one_le : 1 ≤ M
  jets (θ) : θ ∈ A → ∀ x : V 4, x 0 ∈ J → jnorm m (Function.uncurry Q) (θ,x) ≤ M
  det (θ) : θ ∈ A → ∀ x : V 4, x 0 ∈ J → M⁻¹ ≤ |(Q θ x).a.det|

structure Family (A : Set Θ) (T L : ℝ) (s : Θ → Source) : Prop where
  le (θ) : θ ∈ closure A → (s θ).start ∈ Icc (T-L) T
  time (θ) : θ ∈ closure A → ∀ t ∈ Icc (s θ).start T, (s θ).path t 0 = t
  inside (θ) : θ ∈ closure A → Inside T (s θ) 0.2
  start (θ) : θ ∈ closure A → ContDiffAt ℝ ∞ (fun k => (s k).start) θ
  path (θ) : θ ∈ closure A → ∀ t ∈ Icc (s θ).start T,
    ContDiffAt ℝ ∞ (fun q : Θ × ℝ => (s q.1).path q.2) (θ,t)
  amt (θ) : θ ∈ closure A → ∀ t ∈ Icc (s θ).start T,
    ContDiffAt ℝ ∞ (fun q : Θ × ℝ => (s q.1).amt q.2) (θ,t)

structure RunBounds (m : ℕ) (R : ℝ) (A : Set Θ) (T : ℝ) (s : Θ → Source) : Prop where
  one_le : 1 ≤ R
  param (θ) : θ ∈ A → ‖θ‖ ≤ R
  horizon : |T| ≤ R
  start (θ) : θ ∈ A → jnorm m (fun k => (s k).start) θ ≤ R
  path (θ) : θ ∈ A → ∀ t ∈ Icc (s θ).start T,
    jnorm m (fun q : Θ × ℝ => (s q.1).path q.2) (θ,t) ≤ R
  amt (θ) : θ ∈ A → ∀ t ∈ Icc (s θ).start T,
    jnorm m (fun q : Θ × ℝ => (s q.1).amt q.2) (θ,t) ≤ R

/-! ## Contract -/

/-- Through order `j` in the crude bound, cost this many derivatives of all inputs. -/
def fee (j : ℕ) : ℕ := 100000 * (j + 5)

/-- Complexify a test value. -/
def complexify (v : Ten ℝ) : Ten ℂ := fun i => v i

abbrev ProbeMap := (V 4 → Ten ℂ) →ₗ[ℂ] ℂ

def re (w : ProbeMap) : Fan.Tester := fun f => (w (fun x => complexify (f x))).re

structure Tools where
  /-- Zoomed test operator. -/
  zoom : Forecast → V 4 → ℝ → Forecast
  /-- Weak retarded field as a globally linear testing functional; we will only need its
  values on tests in `room T`. -/
  W : Forecast → ℝ → Source → ProbeMap

/-- Laws of the weak field on one window. -/
structure Solves (Q : Forecast) (T : ℝ) (s : Source) (w : ProbeMap) : Prop where
  early {f} : Test (room T ∩ {x | x 0 ≤ s.start}) f → w f = 0
  eqn {f} : Test (room T) f →
    w (act (fun x => (Q x).toComplex) f) =
      ∫ t in s.start..T, complexify (s.amt t) ⬝ᵥ f (s.path t)
  rim : Inward Q → Inside T s 0.12 →
    ∀ {f}, Test (room T ∩ {x | 0.12 < rad (sp x)}) f → w f = 0

structure Covaries (w w' : ProbeMap) (T T' : ℝ) (x : V 4) (σ : ℝ) : Prop where
  test {f g} : Test (room T) f → Test (room T') g →
    (∀ y, f (x + σ • y) = g y) → w f = σ ^ 3 • w' g

/-- Coefficient tools for zooms. -/
structure ZoomTools (zoom : Forecast → V 4 → ℝ → Forecast) : Prop where
  symbol (Q x σ y) : rad (sp y) ≤ 0.2 → (zoom Q x σ y).a = (Q (x + σ • y)).a
  windy {Q} (x σ) : Windy Q → Windy (zoom Q x σ)
  family {Q} {A : Set Θ} {x : Θ → V 4} {σ : Θ → ℝ} : Windy Q →
    (∀ θ ∈ closure A, ContDiffAt ℝ ∞ x θ) → (∀ θ ∈ closure A, ContDiffAt ℝ ∞ σ θ) →
    CoeffFamily A (fun θ => zoom Q (x θ) (σ θ))
  bounds (m M R) : ∃ C, ∀ {Q}, Windy Q → Sharp m M Q →
    ∀ {A : Set Θ} {x : Θ → V 4} {σ : Θ → ℝ},
    (∀ θ ∈ A, ContDiffAt ℝ ∞ x θ ∧ jnorm m x θ ≤ R) →
    (∀ θ ∈ A, ContDiffAt ℝ ∞ σ θ ∧ jnorm m σ θ ≤ R) →
    CoeffBounds m C A (Icc (-R) R) (fun θ => zoom Q (x θ) (σ θ))

structure Laws (d : Tools) : Prop where
  /-- The smooth retarded-wave estimate. -/
  volley (j M) : ∃ C, ∀ {P g speed}, C ≤ speed → Windy P →
    Sharp (j+60000) M P → Reads g P → Volley j speed P

  /-- Properties of the weak solution for a single source. -/
  solves {Q T s} : Windy Q → Runs T s → Solves Q T s (d.W Q T s)
  /-- Compatibility of these weak solutions with any packet solution. -/
  answers {g P a r T} : Windy P →
    InBeam T (Metric.ball 0 r) (Source.beam g a) →
    Fan.Answers g P a r (fun l => re (d.W (adj P) T (Source.beam g a l))) (room T)

  adj_windy {P : Forecast} : Windy P → Windy (adj P)
  adj_sharp (m M) : ∃ C, ∀ {P : Forecast}, Windy P → Sharp (m+2) M P → Sharp m C (adj P)
  zoom : ZoomTools d.zoom

  /-- Covariance for a shift and for zoom to a short window. -/
  covaries_shift {Q T T' s s' τ} : Windy Q → Runs T s → Runs T' s' →
    T = τ + T' → View s (tx τ 0) 1 T' s' →
    Covaries (d.W Q T s) (d.W (shift Q τ) T' s') T T' (tx τ 0) 1
  covaries_zoom (M) : ∃ h, 0 < h ∧
    ∀ {Q}, Windy Q → Sharp 0 M Q →
    ∀ {T T' s s' x σ}, Runs T s → Runs T' s' →
    View s x σ T' s' → 0 < σ → σ ≤ 0.1 → rad (sp x) ≤ 0.16 →
    x 0 + σ*T' ≤ T → T' - s'.start ≤ h → Inside T' s' 0.02 →
    Covaries (d.W Q T s) (d.W (d.zoom Q x σ) T' s') T T' x σ

  /-- Crude test estimate for parameters and long windows. We allow a normalization
  by `c` and state the estimate in terms of joint tests as used in `Shard`. -/
  crude (j M) : ∃ B, 0 ≤ B ∧ ∀ {A Q T L s}, IsOpen A →
    CoeffFamily A Q → Family A T L s → 0 ≤ L →
    CoeffBounds (fee j) M A (Icc (T-L-1) (T+1)) Q →
    ∀ {K}, IsCompact K → K ⊆ room T →
    ∀ {R c C : ℝ}, RunBounds (fee j) R A T s →
    |c| * (Real.exp (B * (1+L)) * R^(2*j+2)) ≤ C →
    Scene.Estimate A K (fun θ f => c • d.W (Q θ) T (s θ) f) j (fee j) C
  crude_high {A Q T L s} (c : ℝ) : IsOpen A → IsCompact (closure A) →
    CoeffFamily A Q → Family A T L s → 0 ≤ L →
    ∀ {K}, IsCompact K → K ⊆ room T →
    ∀ j, ∃ C, Scene.Estimate A K (fun θ f => c • d.W (Q θ) T (s θ) f) j (fee j) C

@[irreducible] def tools : Tools := by
  letI : Nonempty Tools := ⟨⟨0,0⟩⟩
  exact Classical.epsilon Laws

abbrev W := tools.W
abbrev zoom := tools.zoom

class API : Prop where
  ok : Laws tools

export Volley.API (ok)

theorem API.of_laws {d : Tools} (h : Laws d) : API := by
  constructor
  unfold tools
  exact Classical.epsilon_spec ⟨d,h⟩

/-! ## Convenience lemmas -/

variable {A : Set Θ} {T T' L M : ℝ} {Q : Forecast} {s : Source} {m : ℕ}

theorem Family.runs {s : Θ → Source} (h : Family A T L s) {θ : Θ} (hθ : θ ∈ A) :
    Runs T (s θ) := by
  have hθ := subset_closure hθ
  have hc : Continuous (fun t : ℝ => (θ,t)) := continuous_const.prodMk continuous_id
  refine ⟨(h.le _ hθ).2, fun t ht =>
    ((h.path _ hθ t ht).continuousAt.comp hc.continuousAt).continuousWithinAt,
    fun t ht => ((h.amt _ hθ t ht).continuousAt.comp hc.continuousAt).continuousWithinAt,
    h.time _ hθ, h.inside _ hθ⟩

theorem InBeam.runs {U : Set Desk} {s : Desk → Source}
    (h : InBeam T U s) {l : Desk} (hl : l ∈ U) : Runs T (s l) := by
  have hc : Continuous (fun t : ℝ => (l,t)) := continuous_const.prodMk continuous_id
  exact ⟨h.le _ hl, fun t ht => ((h.path _ hl t ht).comp hc.continuousAt).continuousWithinAt,
    fun t ht => ((h.amt _ hl t ht).comp hc.continuousAt).continuousWithinAt,
    fun t ht => h.time _ hl _ ht.1, h.inside _ hl⟩

def complexifyL : Ten ℝ →L[ℝ] Ten ℂ :=
  ContinuousLinearMap.pi (fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))

theorem complexifyL_apply (x : Ten ℝ) : complexifyL x = complexify x := rfl

theorem complexify_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {f : E → Ten ℝ} (hf : Test U f) :
    Test U (fun x => complexify (f x)) := by
  have h : Test U (complexifyL ∘ f) :=
    ⟨complexifyL.contDiff.comp hf.cd, hf.compact.comp_left complexifyL.map_zero,
      (tsupport_comp_subset complexifyL.map_zero f).trans hf.supp⟩
  exact h

theorem re_linear (w : ProbeMap) : Fan.Linear (re w) := by
  intro a f g
  have e : (fun x => complexify ((a • f + g) x)) =
      a • (fun x => complexify (f x)) + (fun x => complexify (g x)) :=
    funext fun x => (complexifyL.map_add _ _).trans
      (congrArg (· + _) (complexifyL.map_smul a (f x)))
  unfold re
  rw [e, map_add, w.map_smul_of_tower, Complex.add_re, Complex.smul_re, smul_eq_mul]

variable {w w' : ProbeMap}

theorem Solves.re_early (h : Solves Q T s w) {f}
    (hf : Test (room T ∩ {x | x 0 ≤ s.start}) f) : re w f = 0 := by
  rw [re, h.early (complexify_test hf), Complex.zero_re]

theorem Covaries.re_test {x σ} (h : Covaries w w' T T' x σ) {f g}
    (hf : Test (room T) f) (hg : Test (room T') g)
    (he : ∀ y, f (x + σ • y) = g y) :
    re w f = σ ^ 3 * re w' g := by
  rw [re, h.test (complexify_test hf) (complexify_test hg) (fun y => congrArg _ (he y)),
      Complex.smul_re, smul_eq_mul, re]

theorem inward_shift (h : Inward Q) (τ) : Inward (shift Q τ) := by
  intro x hx v hv ht
  have e : sp (tx τ 0 + x) = sp x := by rw [sp_add, sp_tx, zero_add]
  rw [← e]
  exact h _ (by rw [e]; exact hx) _ hv ht

theorem windy_shift (h : Windy Q) (τ) : Windy (shift Q τ) := by
  refine ⟨fun _ => h.good _, h.smooth.comp (contDiff_const.add contDiff_id), ?_⟩
  intro t x i
  simp only [shift, ← tx_add, zero_add]
  exact h.per _ _ _

theorem sharp_shift (h : Sharp m M Q) (τ) : Sharp m M (shift Q τ) :=
  ⟨h.one_le, fun x => (jnorm_comp_add_left m Q (tx τ 0) x).trans_le (h.jets _),
    fun _ => h.det _⟩

theorem constant (h : Windy Q) : CoeffFamily A (fun _ => Q) :=
  ⟨fun _ _ => h, fun _ _ _ => (h.smooth.comp contDiff_snd).contDiffAt⟩

theorem constant_bounds (h : Windy Q) (hs : Sharp m M Q) {J} :
    CoeffBounds m M A J (fun _ => Q) := by
  refine ⟨hs.one_le, fun θ _ x _ => ?_, fun _ _ _ _ => hs.det _⟩
  let L := ContinuousLinearMap.snd ℝ Θ (V 4)
  have hl : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_snd_le x
  refine (jnorm_comp_clm (k:=m) (y:=(θ,x)) L
    ((contDiff_infty.mp h.smooth m).contDiffAt)).trans ?_
  rw [max_eq_left hl, one_pow, one_mul]
  exact hs.jets _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Volley
