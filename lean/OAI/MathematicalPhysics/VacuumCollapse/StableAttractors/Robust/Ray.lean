module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Coeff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBootstrap -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Leg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc -- internal
import Mathlib.Analysis.SpecialFunctions.Arsinh -- internal
import Mathlib.Analysis.Normed.Module.HahnBanach -- internal
import Mathlib.Analysis.Normed.Affine.AddTorsor

-- internal

/-!
# Robust ray convergence (cf. [V] L2, especially L2.1)

Fixed compact spacetime set `D` in coordinates. Rays and displacement transports
are stable on staying segments, even with first-principal-derivative or lower-order
coefficient error growing like power-small over radius
`r = K⁻¹ + distance to a spine` (timelike axis). Use slice-time ODE on
(phase space × transport matrix).

* `jet_close`, `cgen`: weighted jet convergence; smooth formula for the horizontal
  velocity and the full RHS times `r`. In particular the RHS error times `r`
  is power-small.
* `patchWave`, `patch`: near a limiting phase point, horizontal velocity relative
  to the spine approaches a nonzero vector `b`. Use a spatial projection detecting
  `b` to measure progress. Along the ray the error is then majorized in norm by
  the derivative of an arsinh primitive in that projected coordinate (logarithmic
  dyadic sum); no need to count return visits.
* `shadow`: the primitive is infinitesimal, so a contraction estimate gives
  the comparison on short intervals. First do it close enough (both endpoints
  of time infinitesimally near the patch time), then spill over.
* `pass`: extend to arbitrary staying segments by subdivision; for uniformity
  use compactness with unit launch momentum (`Pass.dil`), restarting the
  transport from identity at each cut.

Results in `Robust`: `Contrast.transport` and `MetricContrast.segment`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

-- begin internal

section
namespace RayProof
open VacuumCollapse.Extensions StableAttractors.Extensions

open Set Wave _root_.Filter Topology
open Ray (Phase event)
open scoped Accelerate Matrix.Norms.Elementwise

variable {K : Scale} {D : Set (X 4)}

/-! ## Local ODE comparison with a small primitive

The singular derivative error along a solution is majorized in norm by
the derivative of a scalar function of vanishing size. We use only
short intervals; the proof is a contraction-rate estimate.
-/

section Shadow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma primitive_le {a b : ℝ} {f : ℝ → E} {p : ℝ → ℝ}
    (h : ∀ t ∈ uIcc a b, ∃ d w, HasDerivAt f d t ∧ HasDerivAt p w t ∧ ‖d‖ ≤ w) :
    dist (f b) (f a) ≤ dist (p b) (p a) := by
  wlog hab : a ≤ b
  · rw [dist_comm, dist_comm (p b)]
    exact this (by rwa [uIcc_comm]) (le_of_not_ge hab)
  rw [uIcc_of_le hab] at h
  choose! d w hd hw hle using h
  have hd' := fun x hx => (hd x hx).sub_const (f a)
  have hw' := fun x hx => (hw x hx).sub_const (p a)
  rw [dist_eq_norm, Real.dist_eq]
  refine le_trans ?_ (le_abs_self (p b - p a))
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (fun x hx => (hd' x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd' x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp)
    (fun x hx => (hw' x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hw' x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun x hx => hle x (Ico_subset_Icc_self hx))
    (right_mem_Icc.mpr hab)

def Guard (L ε a : ℝ) (f : ℝ → E) (p : ℝ → ℝ) (t : ℝ) : Prop :=
  L * dist t a < 1/2 ∧ |p t| ≤ ε ∧
  ∃ d w, HasDerivAt f d t ∧ HasDerivAt p w t ∧ ‖d‖ ≤ w + L * (4*ε)

lemma comparison {a b L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε)
    {f : ℝ → E} {p : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) (hs : f a = 0)
    (h : ∀ t ∈ uIcc a b, ‖f t‖ ≤ 4*ε → Guard L ε a f p t) :
    ‖f b‖ < 4*ε := by
  refine bootstrap_uIcc hf.norm (by rw [hs, norm_zero]; positivity) ?_ b right_mem_uIcc
  let δ := 4*ε
  have hδ : 0 < δ := by unfold δ; positivity
  intro x hx hall
  have h' := fun y hy => h y (uIcc_subset_uIcc_left hx hy) (hall y hy)
  have le : dist (f x) (f a) ≤ dist (p x + L*δ*x) (p a + L*δ*a) := by
    refine primitive_le (p := fun t => p t + L*δ*t) ?_
    intro t ht'
    obtain ⟨d, w, hd, hw, le⟩ := (h' t ht').2.2
    exact ⟨_, _, hd, hw.add (by simpa using (hasDerivAt_id' t).const_mul (L*δ)), le⟩
  have ta := (h' a left_mem_uIcc).2.1
  have tx := (h' x right_mem_uIcc).2.1
  rw [hs, dist_zero_right, Real.dist_eq, add_sub_add_comm, ← mul_sub] at le
  replace le := le.trans (abs_add_le ..)
  rw [abs_mul, abs_of_nonneg (mul_nonneg hL hδ.le), ← Real.dist_eq] at le
  rw [← Real.dist_eq] at le
  have tc := mul_lt_mul_of_pos_right (h' x right_mem_uIcc).1 hδ
  have td := dist_le_norm_add_norm (p x) (p a)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at td
  unfold δ at le tc
  linarith only [le, td, tc, ta, tx]

variable {P : ℝ → E → Prop} {V : ℝ → E → E} {v : ℋ (ℝ → E → E)}
  {t₀ : ℝ} {x₀ : E}

def Solves (P : ℝ → E → Prop) (v : ℝ → E → E) (y : ℝ → E) (t : ℝ) : Prop :=
  P t (y t) ∧ HasDerivAt y (v t (y t)) t

/-- Along any perturbed solution through an infinitesimally nearby point,
a primitive is small at that point and absorbs the RHS error. -/
def HasPatch (P : ℝ → E → Prop) (V : ℝ → E → E) (v : ℋ (ℝ → E → E)) (t₀ : ℝ) (x₀ : E) :=
  ∃ p : ℋ (ℝ → E → ℝ), ∃ ε : ℋ ℝ, Cv ε 0 ∧ Ev (0 < ε) ∧
    ∀ (t : ℋ ℝ) (y : ℋ (ℝ → E)), Cv t t₀ → Cv (y t) x₀ → Ev (Solves P v y t) →
      Ev (|p t (y t)| ≤ ε ∧ ∃ w : ℝ, HasDerivAt (fun r => p r (y r)) w t ∧
        dist (v t (y t)) (V t (y t)) ≤ w)

omit [NormedSpace ℝ E] in
lemma cv_near {x z : ℋ E} (hz : Cv z x₀) {ε : ℋ ℝ} (hε : Cv ε 0)
    (he : Ev (dist x z ≤ ε)) : Cv x x₀ :=
  hz.congr_dist (squeeze_zero' (Ev.all dist_nonneg)
    (by evt [he]; rwa [dist_comm]) hε)

variable [CompleteSpace E]

/-- Quantitative shadow on infinitesimal intervals. -/
lemma flat (hV : Ode.Regular V t₀ x₀) (hp : HasPatch P V v t₀ x₀) :
    ∃ δ : ℋ ℝ, Cv δ 0 ∧
      ∀ (a b : ℋ ℝ) (y : ℋ (ℝ → E)), Cv a t₀ → Cv b t₀ → Cv (y a) x₀ →
        Ev (∀ t ∈ uIcc a b, Solves P v y t) →
        Ev (dist (y b) (Ode.flow V a b (y a)) ≤ δ) := by
  obtain ⟨p, ε, hε, pos, hp⟩ := hp
  have hδ : Cv (4*ε) 0 := by simpa only [Cv, mul_zero] using hε.const_mul 4
  refine ⟨4*ε, hδ, ?_⟩
  intro a b y ha hb hx hy
  let z : ℋ (ℝ → E) := fun t => Ode.flow V a t (y a)
  have hz := (ha.prodMk_nhds (hb.prodMk_nhds hx)).eventually hV.flows.eventually
  obtain ⟨L, hL⟩ := hV.2
  suffices g : Ev (∀ t ∈ uIcc a b, ‖y t - z t‖ ≤ 4*ε →
      Guard |L| ε a (fun r => y r - z r) (fun r => p r (y r)) t) by
    evt [g, hy, hz, pos]
    have h : ContinuousOn y (uIcc a b) :=
      fun t ht => (hy t ht).2.continuousAt.continuousWithinAt
    rw [dist_eq_norm]
    exact (comparison (abs_nonneg _) pos (h.sub hz.sol.continuousOn)
      (by simp only [Pi.sub_apply, Ode.flow_self, sub_self]) g).le
  -- Check the comparison hypothesis. While in lockstep we are close to
  -- the patch center, so can combine mitigation and local Lipschitz.
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hm => Ev.imp_iff.mpr fun hd => ?_
  have l := ha.min hb
  have u := ha.max hb
  rw [min_self] at l
  rw [max_self] at u
  have ht : Cv t t₀ := tendsto_of_tendsto_of_tendsto_of_le_of_le' l u
    (hm.mono (·.1)) (hm.mono (·.2))
  have c : Cv (z t) x₀ := by
    simpa only [Cv, Ode.flow_self] using
      Cv.post (ha.prodMk_nhds (ht.prodMk_nhds hx)) hV.flows.continuousAt
  have d : Ev (dist (y t) (z t) ≤ 4*ε) := by simpa only [dist_eq_norm] using hd
  have near := cv_near c hδ d
  have sol : Ev (Solves P v y t) := by evt [hy, hm]; exact hy _ hm
  have small : Ev (|L| * dist t a < 1/2) :=
    ((ht.dist ha).const_mul |L|).eventually (gt_mem_nhds (by simp))
  have lip := (ht.prodMk_nhds (near.prodMk_nhds c)).eventually hL
  evt [hp t y ht near sol, sol, hz, hm, small, lip, d] with hp sol hz hm small lip d
  obtain ⟨e, w, hw, h⟩ := hp
  refine ⟨small, e, _, w, sol.2.sub (hz.mono hm).hasDerivAt, hw, ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle _ _ _).trans (add_le_add h
    (lip.trans (mul_le_mul (le_abs_self _) d dist_nonneg (abs_nonneg L))))

/-- Local comparison on short intervals. -/
lemma shadow (hV : Ode.Regular V t₀ x₀)
    (hp : HasPatch P V v t₀ x₀) {s : Set E} (hs : s ∈ 𝓝 x₀) :
    ∀ᶠ q : ℝ × ℝ × E in 𝓝 (t₀, t₀, x₀),
      ∀ (a b : ℋ ℝ) (y : ℋ (ℝ → E)),
      Cv a q.1 → Cv (y a) q.2.2 →
      Ev (∀ t ∈ uIcc a b, Solves P v y t) →
      Ode.Flows V q.1 q.2.1 q.2.2 ∧
      (∀ r ∈ uIcc q.1 q.2.1, Ode.flow V q.1 r q.2.2 ∈ s ∧
        ∀ u : ℋ ℝ, Cv u r → Ev (u ∈ uIcc a b) → Cv (y u) (Ode.flow V q.1 r q.2.2)) := by
  obtain ⟨δ, hδ, gm⟩ := flat hV hp
  -- Spill the comparison from points approaching the center to an actual neighborhood.
  obtain ⟨w, hw, bound⟩ := Spillover.uniform (l := 𝓝 (t₀, t₀, x₀))
    (fun (a, u, x) => ∀ y, y a = x → (∀ t ∈ uIcc a u, Solves P v y t) →
      dist (y u) (Ode.flow V a u (y a)) ≤ δ) (by
        intro q hq
        refine Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun he => Ev.imp_iff.mpr ?_
        exact gm _ _ y hq.fst_nhds hq.snd_nhds.fst_nhds
          (Cv.congr_ev hq.snd_nhds.snd_nhds (he.mono (·.symm))))
  have hf := hV.flows
  have ev : ∀ᶠ q : ℝ × ℝ × E in 𝓝 (t₀, t₀, x₀),
      Ode.Flows V q.1 q.2.1 q.2.2 ∧
      Ode.flow V q.1 q.2.1 q.2.2 ∈ s ∧ q ∈ w :=
    hf.eventually.and ((hf.continuousAt.eventually (by simpa only [Ode.flow_self])).and hw)
  obtain ⟨ρ, hρ, good⟩ := Metric.eventually_nhds_iff.mp ev
  have cut {a b r : ℝ} {x : E} (h : dist (a, b, x) (t₀, t₀, x₀) < ρ)
      (hr : r ∈ uIcc a b) : dist (a, r, x) (t₀, t₀, x₀) < ρ := by
    simp only [Prod.dist_eq, max_lt_iff] at h ⊢
    exact ⟨h.1, (convex_ball t₀ ρ).ordConnected.uIcc_subset h.1 h.2.1 hr, h.2.2⟩
  refine Metric.eventually_nhds_iff.mpr ⟨ρ, hρ, ?_⟩
  rintro ⟨c, c', z⟩ hq a b y ha hz hy
  refine ⟨(good hq).1, fun r hr => ?_⟩
  have hqr := cut hq hr
  have g := good hqr
  refine ⟨g.2.1, fun u hu hu' => ?_⟩
  have huv : Cv (a, u, y a) (c, r, z) := ha.prodMk_nhds (hu.prodMk_nhds hz)
  have hh : Cv (Ode.flow V a u (y a)) (Ode.flow V c r z) :=
    huv.post g.1.continuousAt
  have near : Ev (dist (a, u, y a) (t₀, t₀, x₀) < ρ) :=
    huv.ev (Metric.isOpen_ball.mem_nhds hqr)
  refine cv_near hh hδ ?_
  evt [bound, near, hy, hu']
  exact bound _ (good near).2.2 y rfl fun t ht => hy _ (uIcc_subset_uIcc_left hu' ht)

end Shadow

/-! ## Transverse primitive -/

section Cost
open scoped Dominance

def cost (k x : ℝ) : ℝ := Real.arsinh (k*x) / Real.log k ^ 2

lemma root_bd (x : ℝ) : √(1+x^2) ≤ 1 + |x| := by
  rw [Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  linarith only [abs_nonneg x]

lemma cost_bd {k x : ℝ} (hk : 3 ≤ k) (hx : |x| ≤ 1) :
    |cost k x| ≤ 2 / Real.log k := by
  have hk₁ : 1 < k := (by norm_num : (1 : ℝ) < 3).trans_le hk
  have hk' := zero_lt_one.trans hk₁
  have hl := Real.log_pos hk₁
  have hb : Real.arsinh k ≤ 2 * Real.log k := by
    have : k + √(1+k^2) ≤ k^2 := by
      have := root_bd k
      rw [abs_of_pos hk'] at this
      linarith only [hk, this, mul_le_mul_of_nonneg_left hk hk'.le]
    simpa [Real.arsinh, Real.log_pow] using Real.log_le_log (by positivity) this
  have h : |k*x| ≤ k := by
    rw [abs_mul, abs_of_pos hk']
    exact mul_le_of_le_one_right hk'.le hx
  have h' : |Real.arsinh (k*x)| ≤ Real.arsinh k := by
    rwa [abs_le, ← Real.arsinh_neg, Real.arsinh_le_arsinh, Real.arsinh_le_arsinh, ← abs_le]
  rw [cost, abs_div, abs_of_pos (sq_pos_of_pos hl)]
  rw [sq, div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ hl.le
  rw [div_le_iff₀ hl]
  exact h'.trans hb

lemma cost_der {k x w d r : ℝ} (hk : 1 < k) (hr : |x| ≤ r)
    (hd : 0 ≤ d) (hw : Real.log k ^ 2 * ((k⁻¹+r) * d) ≤ w) :
    ∃ v : ℝ, HasDerivAt (cost k) v x ∧ d ≤ v * w := by
  refine ⟨_, ((Real.hasDerivAt_arsinh _).comp x
    ((hasDerivAt_id' x).const_mul k)).div_const _, ?_⟩
  have hk' := zero_lt_one.trans hk
  have h := root_bd (k*x)
  rw [abs_mul, abs_of_pos hk'] at h
  have h' : √(1+(k*x)^2) ≤ k*(k⁻¹+r) := by
    rw [mul_add, mul_inv_cancel₀ hk'.ne']
    exact h.trans (by gcongr)
  have hl := Real.log_pos hk
  rw [mul_one, inv_mul_eq_div, ← div_mul_eq_div_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ d * ((k*(k⁻¹+r)) * Real.log k ^ 2) := by gcongr
    _ = k * (Real.log k ^ 2 * ((k⁻¹+r) * d)) := by ring
    _ ≤ _ := by gcongr

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma patch {P : ℝ → E → Prop} {V : ℝ → E → E} {v : ℋ (ℝ → E → E)}
    (X₀ : E →L[ℝ] X 3) {t₀ : ℝ} {x₀ : E} {b : X 3} (hne : b ≠ 0)
    (z : ℋ (ℝ → X 3))
    (h : ∀ (t : ℋ ℝ) (x : ℋ E), Cv t t₀ → Cv x x₀ → Ev (P t x) →
      Cv (X₀ x - z t) 0 ∧ Ev (DifferentiableAt ℝ z t) ∧
      Cv (X₀ (v t x) - deriv z t) b ∧
      Pw K ((K.val⁻¹ + ‖X₀ x - z t‖) • (v t x - V t x))) :
    HasPatch P V v t₀ x₀ := by
  obtain ⟨f, hf, he⟩ := exists_dual_vector ℝ b (norm_ne_zero_iff.mpr hne)
  have hb : 0 < f b := by simpa [he] using norm_pos_iff.mpr hne
  refine ⟨fun t x => cost K.val (f (X₀ x - z t)), 2 / Real.log K.val,
    tendsto_const_nhds.div_atTop K.log_tendsto,
    Ev.all (div_pos (by norm_num) (Real.log_pos K.one_lt)), ?_⟩
  intro t y ht hx sol
  let x : ℋ E := y t
  obtain ⟨hsmall, hdiff, hcross, hp⟩ := h t x ht hx (sol.mono (·.1))
  have hlog : K.Bd 0 (Real.log K.val ^ 2) := by dominance [K.log_mag]
  have le : Ev (Real.log K.val ^ 2 * ‖(K.val⁻¹ + ‖X₀ x - z t‖) • (v t x - V t x)‖
      ≤ f (X₀ (v t x) - deriv z t)) :=
    ((hp.norm.smul hlog).cv_zero.eventually_lt
      (hcross.post f.continuous.continuousAt) hb).mono (fun _ => le_of_lt)
  have hs : Ev (‖X₀ x - z t‖ < 1) :=
    hsmall.ev (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simp)))
  evt [sol, le, hs, hdiff, K.large 3] with sol le hs hdiff hK
  have hf' : |f (X₀ x - z t)| ≤ ‖X₀ x - z t‖ := by
    simpa only [hf, one_mul, Real.norm_eq_abs] using f.le_opNorm (X₀ x - z t)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at le
  obtain ⟨g, hg, hle⟩ := cost_der K.one_lt hf' (norm_nonneg _) le
  exact ⟨cost_bd hK (hf'.trans hs.le), _,
    hg.comp (h₂ := cost K.val) t (f.hasFDerivAt.comp_hasDerivAt t
      ((X₀.hasFDerivAt.comp_hasDerivAt t sol.2).sub hdiff.hasDerivAt)),
    (dist_eq_norm ..).le.trans hle⟩

end Cost

/-! ## Structure of the generator

We make explicit here the smooth dependence and the homogeneity of
degree one of the force and transport parts in (first derivatives,
first-order coefficients). No symmetry of derivatives is needed.
-/

abbrev State (ι : Type) := Phase 3 × Matrix ι ι ℝ
abbrev Low (ι : Type) := Option (Fin 4) → ι → ι → ℝ
abbrev JetData (ι : Type) :=
  WP × ((X 4 →L[ℝ] Mat 4) × Low ι) × ℝ × State ι

variable {ι : Type}

def force (M : Fin 4 → Mat 4) (ζ : X 4) : X 4 := fun i => -(M i).bil ζ ζ / 2

def gd (A : Mat 4) (ζ v : X 4) (M : Fin 4 → Mat 4) : ℝ :=
  let dv := ∑ a, (M a).mv ζ a
  dv - (∑ a : Fin 4,
    (v a * (M a).mv ζ 0 - A 0 a * (M a).bil ζ ζ / 2)) / v 0

variable [Fintype ι] [DecidableEq ι]

def gb (A : Mat 4) (ζ v : X 4) (M : Fin 4 → Mat 4) (B : Low ι) : Matrix ι ι ℝ :=
  (2 * v 0)⁻¹ • (gd A ζ v M • (1 : Matrix ι ι ℝ) +
    ∑ a, ζ a • Matrix.of (B (some a)))

lemma force_mul (c : ℝ) (M : Fin 4 → Mat 4) (ζ : X 4) :
    force (c • M) ζ = c • force M ζ := by
  funext i
  rw [Pi.smul_apply, force, force, Pi.smul_apply, Mat.smul_bil]
  simp only [smul_eq_mul]
  ring

lemma gd_mul (c : ℝ) (A : Mat 4) (ζ v : X 4) (M : Fin 4 → Mat 4) :
    gd A ζ v (c • M) = c * gd A ζ v M := by
  simp only [gd, Pi.smul_apply, Mat.smul_bil, Mat.smul_mv, smul_eq_mul]
  rw [mul_sub, ← mul_div_assoc, Finset.mul_sum, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype ι] in
lemma gb_mul (c : ℝ) (A : Mat 4) (ζ v : X 4) (M : Fin 4 → Mat 4) (B : Low ι) :
    gb A ζ v (c • M) (c • B) = c • gb A ζ v M B := by
  rw [gb, gb, smul_comm c, smul_add c, gd_mul, mul_smul, Finset.smul_sum]
  simp only [smul_comm c]
  rfl

/-- Pair of (unweighted) horizontal velocity and **weighted** full RHS.
The first derivatives (of ell) and low coefficients enter
`JetData` already multiplied by that weight. -/
def genFn (e : Bool) (d : JetData ι) : X 3 × State ι :=
  let x := d.2.2.2
  let c := d.2.2.1
  let B := d.2.1.2
  let M i := d.2.1.1 (axis (X 4) i)
  let A := d.1.ell
  let ζ := cov d.1 e x.1.2
  let v := A.mv ζ
  let u := X.tail ((v 0)⁻¹ • v)
  (u, (c • u, X.tail ((v 0)⁻¹ • force M ζ)),
    gb A ζ v M B * x.2)

def V (L : LinearEq ι) (e : Bool) (t : ℝ) (x : State ι) : State ι :=
  (Ray.hamil (ham L.prin e t) x.1, bmat L e t x.1 * x.2)

def site (t : ℝ) (x : State ι) : X 4 := event t x.1

def jet (L : LinearEq ι) (w t : ℝ) (x : State ι) : JetData ι :=
  let p := site t x
  ((L p).p, (w • fderiv ℝ (WP.ell ∘ L.prin) p, w • (L p).low), w, x)

lemma gen_eq (e : Bool) {L : LinearEq ι} {t : ℝ} {x : State ι}
    (hr : DifferentiableAt ℝ L.prin (site t x)) (hg : (L.prin (site t x)).Good)
    (hn : x.1.2 ≠ 0) (w : ℝ) :
    genFn e (jet L w t x) = ((V L e t x).1.1, w • V L e t x) := by
  rw [V, hamil_eq hr hg hn]
  let p := site t x
  let A := (L.prin p).ell
  let M i := ellDer L.prin i p
  let B := (L p).low
  let ζ := cov (L.prin p) e x.1.2
  let v := A.mv ζ
  let α := (v 0)⁻¹
  let u := X.tail (α • v)
  change (u, (w • u, X.tail (α • force (w • M) ζ)), gb A ζ v (w • M) (w • B) * x.2) =
    (u, (w • u, X.tail (w • α • force M ζ)), w • (gb A ζ v M B * x.2))
  rw [force_mul, gb_mul, smul_comm α, smul_mul_assoc]

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {k : ℕ∞}

lemma call {α : Type} [Fintype α] {f : E → α → F}
    (h : CAt k f x) (i : α) : CAt k (fun y => f y i) x :=
  contDiffAt_pi.mp h i

variable {A : E → Mat 4} {ζ v : E → X 4} {M : E → Fin 4 → Mat 4}

lemma cforce (hζ : CAt k ζ x) (hM : CAt k M x) :
    CAt k (fun y => force (M y) (ζ y)) x :=
  contDiffAt_pi.mpr fun i => ((call hM i).bil hζ hζ).neg.div_const _

lemma cgd (hA : CAt k A x) (hζ : CAt k ζ x) (hv : CAt k v x) (hM : CAt k M x)
    (hn : v x 0 ≠ 0) :
    CAt k (fun y => gd (A y) (ζ y) (v y) (M y)) x := by
  apply ContDiffAt.sub
  · exact .sum fun i _ => call ((call hM i).mv hζ) i
  · refine ContDiffAt.div (.sum ?_) (call hv 0) hn
    exact fun i _ => ((call hv i).mul (call ((call hM i).mv hζ) 0)).sub
      (((call (call hA 0) i).mul ((call hM i).bil hζ hζ)).div_const _)

lemma cgb (hA : CAt k A x) (hζ : CAt k ζ x) (hv : CAt k v x) (hM : CAt k M x)
    {B : E → Low ι} (hB : CAt k B x) (hn : v x 0 ≠ 0) :
    CAt k (fun y => gb (A y) (ζ y) (v y) (M y) (B y)) x := by
  refine ((contDiffAt_const.mul (call hv 0)).inv (mul_ne_zero (by norm_num) hn)).smul
    (((cgd hA hζ hv hM hn).smul contDiffAt_const).add (.sum ?_))
  exact fun i _ => (call hζ i).smul (call hB (some i))

lemma cgen {d : E → JetData ι} (hd : CAt ⊤ d x)
    (hg : (d x).1.Good) (hn : (d x).2.2.2.1.2 ≠ 0) (e : Bool) :
    CAt 1 (fun y => genFn e (d y)) x := by
  have hx := hd.snd.snd.snd
  have hM : CAt ⊤ (fun y (i : Fin 4) => (d y).2.1.1 (axis (X 4) i)) x :=
    contDiffAt_pi.mpr fun _ => hd.snd.fst.fst.clm_apply contDiffAt_const
  have hA : CAt ⊤ (fun y => (d y).1.ell) x := (WP.cAt_ell _).comp x hd.fst
  have hζ : CAt ⊤ (fun y => cov (d y).1 e (d y).2.2.2.1.2) x :=
    ((cAt_root (hg.2 _ hn) e).comp
      (f := fun y => ((d y).1, (d y).2.2.2.1.2)) x (hd.fst.prodMk hx.fst.snd)).neg.xcons hx.fst.snd
  have hv := hA.mv hζ
  have ne := hg.speed_ne e hn
  have hi := (call hv 0).inv ne
  have hu := (hi.smul hv).xtail
  have gb := cgb hA hζ hv hM hd.snd.fst.snd ne
  have h : CAt ⊤ (fun y => genFn e (d y)) x :=
    hu.prodMk (((hd.snd.snd.fst.smul hu).prodMk
      (hi.smul (cforce hζ hM)).xtail).prodMk (gb.matrix_mul_vc hx.snd))
  exact h.of_le (by norm_num)

end

/-! ## Application of the comparison criterion -/

lemma light_ne {q : WP} {x : X 3} (hq : q.Good)
    (hx : Lightlike q.metric dtCov (X.cons 1 x)) : x ≠ -q.d := by
  rintro rfl
  have h := hq.temporal.bil (X.cons 1 (-q.d)) (X.cons 1 (-q.d))
  have he : q.metric.shift = q.d := congrArg WP.d hq.wpOf_metric
  rw [hx.1, he, show X.cons 1 (-q.d) 0 = 1 from rfl,
    show X.tail (X.cons 1 (-q.d)) = -q.d from rfl, one_smul, neg_add_cancel] at h
  have hp := hq.temporal.lapse_pos
  simp [hp.ne'] at h

def RegOn (D : Set (X 4)) (L : LinearEq ι) :=
  COn 2 L D ∧ ∀ p ∈ D, (L.prin p).Good

variable {a : ℋ (LinearEq ι)} {L : LinearEq ι}

omit [DecidableEq ι] in
lemma RegOn.pr {p : X 4} (h : RegOn D L) (hp : p ∈ D) :
    CAt 2 L.prin p := (h.1 p hp).fst

omit [DecidableEq ι] in
lemma RegOn.diff {p : X 4} (h : RegOn D L) (hp : p ∈ D) :
    DifferentiableAt ℝ L.prin p := (h.pr hp).differentiableAt (by norm_num)

lemma RegOn.V {t : ℝ} {x : State ι} (h : RegOn D L) (hp : site t x ∈ D)
    (hn : x.1.2 ≠ 0) (e : Bool) : Ode.Regular (V L e) t x := by
  have hg := (h.2 _ hp).2 _ hn
  have hc : CAt 1 (fun q : ℝ × State ι => (q.1, q.2.1)) (t, x) :=
    contDiffAt_fst.prodMk contDiffAt_snd.fst
  refine Ode.regular_of_contDiffAt (k := 1) ?_ (by norm_num)
  exact ((cAt_hamil (k := 1) (h.pr hp) hg e).comp (t, x) hc).prodMk
    (ContDiffAt.matrix_mul_vc
      ((cAt_bmat (k := 1) ((h.1 _ hp).of_le (by norm_num)) (h.pr hp) hg e).comp (t, x) hc)
      contDiffAt_snd.snd)

omit [Fintype ι] [DecidableEq ι] in
lemma cvSite {t : ℋ ℝ} {x : ℋ (State ι)} {t₀ : ℝ} {x₀ : State ι} (ht : Cv t t₀)
    (hx : Cv x x₀) : Cv (site t x) (site t₀ x₀) :=
  ht.xcons hx.fst_nhds.fst_nhds

lemma inv_small (K : Scale) : Cv K.val⁻¹ 0 :=
  (tendsto_atTop.2 (fun b => K.large b)).inv_tendsto_atTop

lemma cvD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X 4 → E} {p : ℋ (X 4)} {p₀ : X 4} {w : ℋ ℝ}
    (hp : Cv p p₀) (hf : CAt 2 f p₀) (hw : Cv w 0) :
    Cv (w • fderiv ℝ f p) ((0 : ℝ) • fderiv ℝ f p₀) :=
  hw.smul (hp.post (hf.continuousAt_fderiv (by norm_num)))

lemma wrad_cv {p : ℋ (X 4)} {p₀ : X 4} (hp : Cv p p₀)
    {z : ℋ (ℝ → X 3)} {v : X 3} (hz : Spine p₀ v z) : Cv (wrad K.val z p) 0 := by
  have ht : Cv (p 0) (p₀ 0) := hp.post (continuous_apply _).continuousAt
  have h := hp.xtail.sub (hz.has _ ht)
  rw [sub_self] at h
  simpa only [Cv, wrad, norm_zero, add_zero] using (inv_small K).add h.norm

omit [DecidableEq ι] in
lemma jet_close {t : ℋ ℝ} {x : ℋ (State ι)} {t₀ : ℝ} {x₀ : State ι}
    {w : ℋ ℝ} (hw : Cv w 0) (ht : Cv t t₀) (hx : Cv x x₀)
    (hd : Ev (site t x ∈ D)) (hd₀ : site t₀ x₀ ∈ D)
    (ha : Ev (RegOn D a)) (hL : RegOn D L)
    (hwp : Pw K ((a (site t x)).p - (L (site t x)).p))
    (hn : Pw K (w • (fderiv ℝ a.prin (site t x) - fderiv ℝ L.prin (site t x),
      (a (site t x)).low - (L (site t x)).low))) :
    Pw K (jet a w t x - jet L w t x) ∧ Cv (jet L w t x) (jet L 0 t₀ x₀) := by
  have hp := cvSite ht hx
  have hr := hL.pr hd₀
  have hc := hp.post hr.continuousAt
  have he : CAt 2 WP.ell (L.prin (site t₀ x₀)) :=
    (WP.cAt_ell _).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hwp.prodMk (Pw.prodMk ?_ ?_), hc.prodMk_nhds
    (((cvD hp (he.comp _ hr) hw).prodMk_nhds
      (hw.smul (hp.post (hL.1 _ hd₀).snd.continuousAt))).prodMk_nhds (hw.prodMk_nhds hx))⟩
  · refine Pw.prodMk ?_ (hn.snd.congr (Ev.all (smul_sub ..)))
    have h := Pw.post_df (x := site t x) (g := a.prin) (b := L.prin) (w := w)
      (hn.fst.congr (Ev.all (smul_sub ..))) hwp
      (by evt [ha, hd]; exact ha.diff hd) (hd.mono fun hd => hL.diff hd) hc
      (cvD hp hr hw) he
    exact h.congr (Ev.all (smul_sub ..))
  · change Pw K ((w, x) - (w, x))
    simp only [sub_self]
    exact Pw.zero

/-- The ray-transport system admits the small primitive. -/
lemma patchWave (h : Contrast K D a L) (ha : Ev (RegOn D a)) (hL : RegOn D L)
    {t₀ : ℝ} {x₀ : State ι} (hd₀ : site t₀ x₀ ∈ D) (hn₀ : x₀.1.2 ≠ 0)
    (e : Bool) :
    HasPatch (fun t x => site t x ∈ D) (V L e) (V a e) t₀ x₀ := by
  let d := (L (site t₀ x₀)).p.d
  let vy := (V L e t₀ x₀).1.1
  have hg := hL.2 _ hd₀
  have hb : vy - -d ≠ 0 :=
    sub_ne_zero.mpr (light_ne hg (hamil_lightlike (hL.diff hd₀) hg hn₀ e))
  obtain ⟨z, hz, hn⟩ := h.node (site t₀ x₀)
  refine patch (K := K) ((ContinuousLinearMap.fst ℝ (X 3) (X 3)).comp (.fst ..)) hb z ?_
  intro t x ht hx hd
  have hp := cvSite ht hx
  have hzx := hx.fst_nhds.fst_nhds.sub (hz.has t ht)
  rw [show X.tail (site t₀ x₀) = x₀.1.1 from rfl, sub_self] at hzx
  refine ⟨hzx, (hz.reg t ht).mono (fun hh => hh.differentiableAt (by norm_num)), ?_⟩
  let w : ℋ ℝ := wrad K.val z (site t x)
  obtain ⟨pw, cv⟩ := jet_close (w := w) (wrad_cv hp hz) ht hx hd hd₀ ha hL
    (h.wp _ _ hd hp) (hn _ hd hp)
  have cg : CAt 1 (genFn e) (jet L 0 t₀ x₀) :=
    cgen (x := jet L 0 t₀ x₀) contDiffAt_id hg hn₀ e
  have both := Pw.post pw cv cg
  have ne : Ev (x.1.2 ≠ 0) := hx.fst_nhds.snd_nhds.eventually_ne hn₀
  have ca : Cv ((V a e t x).1.1, w • V a e t x)
      (vy, (0 : ℝ) • V L e t₀ x₀) := by
    have cc := (pw.cv cv).post cg.continuousAt
    rw [gen_eq e (hL.diff hd₀) hg hn₀] at cc
    refine cc.congr_ev ?_
    evt [hd, ha, ne]
    exact gen_eq e (ha.diff hd) (ha.2 _ hd) ne w
  refine ⟨ca.fst_nhds.sub (hz.vel t ht), both.snd.congr ?_⟩
  evt [hd, ha, ne]
  rw [gen_eq e (ha.diff hd) (ha.2 _ hd) ne, gen_eq e (hL.diff hd) (hL.2 _ hd) ne]
  exact (smul_sub w _ _).symm

/-! ## Ray-track comparison -/

open Construction (Leg)

def state (L : LinearEq ι) (e : Bool) (s t : ℝ) (z : Phase 3) : State ι :=
  (traj L.prin e s t z, transport L e s t z)

lemma state_self (L : LinearEq ι) (e : Bool) (s : ℝ) (z : Phase 3) :
    state L e s s z = (z, 1) := by rw [state, traj_self, transport_self]

variable {e : Bool}

section

variable {s t u : ℝ} {z : Phase 3}

lemma leg_sol (h : Leg D L e s t z) (r : ℝ) (hr : r ∈ uIcc s t) :
    site r (state L e s r z) ∈ D ∧
      HasDerivAt (fun τ => state L e s τ z) (V L e r (state L e s r z)) r :=
  ⟨h.here _ hr, (h.tr.mono hr).deriv.prodMk (h.tr.mono hr).transport_deriv⟩

omit [DecidableEq ι] in
lemma leg_trans (h : Leg D L e s u z) (g : Leg D L e u t (traj L.prin e s u z)) :
    Leg D L e s t z := by
  refine ⟨h.tr.trans g.tr, fun r hr => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := u) hr with hr | hr
  · exact h.here r hr
  · rw [← h.tr.toRayPath.traj_trans (g.tr.toRayPath.mono hr)]
    exact g.here r hr

lemma leg_split (h : Leg D L e s u z) (g : Leg D L e u t (traj L.prin e s u z)) :
    state L e s t z =
      let x := state L e s u z
      let y := state L e u t x.1
      (y.1, y.2 * x.2) :=
  Prod.ext (h.tr.toRayPath.traj_trans g.tr.toRayPath).symm
    (h.tr.transport_trans g.tr).symm

lemma leg_dil_eq {c : ℝ} (h : Leg D L e s t z) (hc : 0 < c) :
    state L e s t (Ray.dil c z) =
      (Ray.dil c (state L e s t z).1, (state L e s t z).2) :=
  Prod.ext (h.tr.toRayPath.traj_dil hc) (h.tr.transport_dil hc)

lemma leg_of_sol (hL : RegOn D L) (y : ℝ → State ι) (hy : y s = (z, 1))
    (hd : ∀ r ∈ uIcc s t, site r (y r) ∈ D)
    (hn : ∀ r ∈ uIcc s t, (y r).1.2 ≠ 0)
    (hs : ∀ r ∈ uIcc s t, HasDerivAt y (V L e r (y r)) r) :
    Leg D L e s t z ∧ state L e s t z = y t := by
  obtain ⟨p, he⟩ := RayPath.of_solution (q := L.prin) (e := e)
    (Z := fun r => (y r).1) (congrArg Prod.fst hy) hn
    (fun r hr => hL.pr (hd r hr)) (fun r hr => hL.2 _ (hd r hr))
    (fun r hr => ((ContinuousLinearMap.fst ℝ (Phase 3) (Matrix ι ι ℝ)).hasFDerivAt.comp_hasDerivAt r
      (hs r hr)).hasDerivWithinAt)
  have hd' : ∀ r ∈ uIcc s t, event r (traj L.prin e s r z) ∈ D := by
    intro r hr
    rw [he _ hr]
    exact hd _ hr
  have ht : Track L e s t z := .of_flows p.flows (fun r hr => hL.1 _ (hd' r hr)) p.good
  refine ⟨⟨ht, hd'⟩, Prod.ext (he t right_mem_uIcc) ?_⟩
  have ht' := ht.transport_unique (U := fun r => (y r).2) (by
    intro r hr
    rw [he _ hr]
    exact ((ContinuousLinearMap.snd ℝ (Phase 3) (Matrix ι ι ℝ)).hasFDerivAt.comp_hasDerivAt r
      (hs _ hr)).hasDerivWithinAt)
  rw [hy, show (z, (1 : Matrix ι ι ℝ)).2 = 1 from rfl, mul_one] at ht'
  exact ht'.symm

end

/-- Desired limit property at the given data. -/
def Pass (D : Set (X 4)) (a : ℋ (LinearEq ι)) (L : LinearEq ι) (e : Bool)
    (s₀ t₀ : ℝ) (Z : Phase 3) : Prop :=
  ∀ (s t : ℋ ℝ) (z : ℋ (Phase 3)), Cv s s₀ → Cv t t₀ → Cv z Z →
    Ev (Leg D a e s t z) →
    Leg D L e s₀ t₀ Z ∧ Cv (state a e s t z) (state L e s₀ t₀ Z)

lemma cvPoint {s t : ℋ ℝ} {s₀ t₀ : ℝ} (hs : Cv s s₀) (ht : Cv t t₀)
    {u₀ : ℝ} (hu : u₀ ∈ uIcc s₀ t₀) :
    ∃ u : ℋ ℝ, Cv u u₀ ∧ Ev (u ∈ uIcc s t) := by
  refine ⟨max (min s t) (min (max s t) u₀), ?_, Ev.all ?_⟩
  · have h := (hs.min ht).max ((hs.max ht).min (tendsto_const_nhds (x := u₀)))
    rw [min_eq_right hu.2, max_eq_right hu.1] at h
    exact h
  · intro
    exact ⟨le_max_left .., max_le ((min_le_left ..).trans (le_max_left ..)) (min_le_left ..)⟩

lemma pass_near (h : Contrast K D a L) (ha : Ev (RegOn D a)) (hL : RegOn D L)
    (hD : IsClosed D) {s' : ℝ} {Z' : Phase 3} (hd : event s' Z' ∈ D) (hn : Z'.2 ≠ 0) :
    ∀ᶠ q : ℝ × ℝ × Phase 3 in 𝓝 (s', s', Z'), Pass D a L e q.1 q.2.1 q.2.2 := by
  let x : State ι := (Z', 1)
  have hx : {y : State ι | y.1.2 ≠ 0} ∈ 𝓝 x :=
    continuous_fst.snd.continuousAt.eventually_ne hn
  have ev := shadow (hL.V (x := x) hd hn e) (patchWave (x₀ := x) h ha hL hd hn e) hx
  have cc : ContinuousAt (fun q : ℝ × ℝ × Phase 3 => (q.1, q.2.1, (q.2.2, (1 : Matrix ι ι ℝ))))
      (s', s', Z') := by fun_prop
  filter_upwards [cc.eventually ev] with q hq
  intro s t z hs ht hz step
  have start : Cv (state a e s s z) (q.2.2, 1) := by
    simp only [state_self, Cv]
    exact hz.prodMk_nhds cv_const
  obtain ⟨flows, hcv⟩ := hq s t (fun u => state a e s u z) hs start
    (step.mono fun h => leg_sol h)
  let y r := Ode.flow (V L e) q.1 r (q.2.2, 1)
  have stays : ∀ r ∈ uIcc q.1 q.2.1, site r (y r) ∈ D := by
    intro r hr
    obtain ⟨u, hu, hu'⟩ := cvPoint hs ht hr
    apply (cvSite hu ((hcv _ hr).2 u hu hu')).mem_closed hD
    evt [step, hu']
    exact step.here u hu'
  obtain ⟨hstep, he⟩ := leg_of_sol hL y Ode.flow_self stays
    (fun r hr => (hcv _ hr).1) (fun r hr => (flows.mono hr).hasDerivAt)
  rw [he]
  exact ⟨hstep, (hcv _ right_mem_uIcc).2 t ht (Ev.all right_mem_uIcc)⟩

variable {s₀ t₀ : ℝ} {Z : Phase 3}

lemma Pass.split {u₀ : ℝ} (hu : u₀ ∈ uIcc s₀ t₀)
    (h : Pass D a L e s₀ u₀ Z)
    (g : Leg D L e s₀ u₀ Z → Pass D a L e u₀ t₀ (traj L.prin e s₀ u₀ Z)) :
    Pass D a L e s₀ t₀ Z := by
  intro s t z hs ht hz step
  obtain ⟨u, hu, hu'⟩ := cvPoint hs ht hu
  obtain ⟨p, hp⟩ := h s u z hs hu hz (by evt [step, hu']; exact step.mono hu')
  obtain ⟨r, hr⟩ := g p u t (traj a.prin e s u z) hu ht hp.fst_nhds
    (by evt [step, hu']; exact step.cut hu')
  refine ⟨leg_trans p r, ?_⟩
  let f (x : State ι × State ι) := (x.2.1, x.2.2 * x.1.2)
  have hf (x) : CAt 1 f x :=
    contDiffAt_snd.fst.prodMk (contDiffAt_snd.snd.matrix_mul_vc contDiffAt_fst.snd)
  rw [leg_split p r]
  refine (Cv.post (hp.prodMk_nhds hr) (hf _).continuousAt).congr_ev ?_
  evt [step, hu']
  exact (leg_split (step.mono hu') (step.cut hu')).symm

lemma Pass.dil {c : ℝ} (hc : 0 < c) (h : Pass D a L e s₀ t₀ (Ray.dil c Z)) :
    Pass D a L e s₀ t₀ Z := by
  intro s t z hs ht hz step
  have hd (k : ℝ) : Continuous (Ray.dil (n := 3) k) := by unfold Ray.dil; fun_prop
  obtain ⟨p, hp⟩ := h s t (Ray.dil c z) hs ht (hz.post (hd _).continuousAt)
    (step.mono fun step => step.dil hc)
  have hi (z : Phase 3) : Ray.dil c⁻¹ (Ray.dil c z) = z := by
    rw [← Ray.dil_mul, inv_mul_cancel₀ hc.ne', Ray.dil_one]
  have hc' := inv_pos.mpr hc
  refine ⟨by simpa only [hi] using p.dil hc', ?_⟩
  rw [← hi Z, leg_dil_eq p hc']
  refine (hp.post (f := fun x => (Ray.dil c⁻¹ x.1, x.2))
    (((hd _).comp continuous_fst).prodMk continuous_snd).continuousAt).congr_ev ?_
  evt [step]
  exact (leg_dil_eq (step.dil hc) hc').symm.trans (by rw [hi])

lemma pass (h : Contrast K D a L) (ha : Ev (RegOn D a)) (hL : RegOn D L)
    (hD : IsCompact D) (hn : Z.2 ≠ 0) :
    Pass D a L e s₀ t₀ Z := by
  let f (x : X 4 × X 3) := (x.1 0, x.1 0, X.tail x.1, x.2)
  let S := f '' (D ×ˢ Metric.sphere 0 1)
  let U := {p : ℝ × ℝ × Phase 3 | Pass D a L e p.1 p.2.1 p.2.2}
  have cs : IsCompact S :=
    (hD.prod (isCompact_sphere _ _)).image (by unfold f X.tail; fun_prop)
  obtain ⟨δ, hδ, sub⟩ := cs.exists_thickening_subset_open (t := interior U) isOpen_interior (by
    rintro _ ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩
    have hxe : event (x 0) (X.tail x, p) = x := by
      funext i; cases i using Fin.cases <;> rfl
    have hp' : p ≠ 0 :=
      dist_pos.mp (by rw [show dist p 0 = 1 from hp]; norm_num)
    exact mem_interior_iff_mem_nhds.mpr
      (pass_near h ha hL hD.isClosed (hxe.symm ▸ hx) hp' (Z' := (X.tail x, p))))
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (dist t₀ s₀ / δ) (show (1 : ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ] at hn'
  induction n generalizing s₀ t₀ Z with
  | zero =>
    suffices g : event s₀ Z ∈ D → Pass D a L e s₀ t₀ Z by
      intro s t z hs ht hz step
      have cv : Cv (event s z) (event s₀ Z) := hs.xcons hz.fst_nhds
      refine g (cv.mem_closed hD.isClosed ?_) s t z hs ht hz step
      evt [step]
      simpa only [traj_self] using step.here s left_mem_uIcc
    intro hd
    rw [pow_zero, one_mul] at hn'
    have hz := norm_pos_iff.mpr hn
    let z := Ray.dil ‖Z.2‖⁻¹ Z
    refine Pass.dil (inv_pos.mpr hz)
      (show (s₀, t₀, z) ∈ U from interior_subset (sub (Metric.mem_thickening_iff.mpr ?_)))
    have hz' : dist z.2 0 = 1 := by
      rw [dist_zero_right]
      exact (norm_smul _ _).trans (by simp [hz.ne'])
    refine ⟨(s₀, s₀, z), ⟨(event s₀ Z, z.2), ⟨hd, hz'⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
    exact max_lt hδ (max_lt hn' hδ)
  | succ n ih =>
    let u := midpoint ℝ s₀ t₀
    have hu : u ∈ uIcc s₀ t₀ := by
      rw [← segment_eq_uIcc]
      exact midpoint_mem_segment _ _
    have hh : ‖(2 : ℝ)‖⁻¹ * dist s₀ t₀ < 2^n * δ := by
      rw [Real.norm_of_nonneg (by norm_num), dist_comm]
      rw [pow_succ] at hn'
      linarith only [hn']
    exact Pass.split hu (ih hn (by rwa [dist_midpoint_left]))
      (fun k => ih k.tr.toRayPath.end_ne (by rwa [dist_right_midpoint]))

omit [DecidableEq ι] in
lemma reg_nopot (h : RegOn D L) : RegOn D (noPot L) := by
  refine ⟨fun p hp => ?_, h.2⟩
  have h := h.1 p hp
  refine h.fst.prodMk (contDiffAt_pi.mpr ?_)
  rintro (_ | i)
  · exact contDiffAt_const
  · exact call h.snd (some i)

/-! ## Geometric ray corollary -/

variable {g : ℋ (X 4 → Mat 4)} {G : X 4 → Mat 4}

def eqn (G : X 4 → Mat 4) : LinearEq Unit := fun x => (wpOf (G x), 0)

lemma match_eqn (hG : ∀ x ∈ D, TemporalAt 2 G x) :
    ∀ x ∈ D, MatchesWP (eqn G).prin G x :=
  fun x hx => .of_eq (hG x hx) .rfl

lemma reg_eqn (hG : ∀ x ∈ D, TemporalAt 2 G x) : RegOn D (eqn G) :=
  ⟨fun x hx => (match_eqn hG x hx).c2.prodMk contDiffAt_const,
    fun x hx => (hG x hx).eventually_temporal.self_of_nhds.wpOf_good⟩

lemma contrast_eqn (h : MetricContrast K D g G) (hD : IsClosed D)
    (hg : Ev (∀ x ∈ D, TemporalAt 2 g x)) (hG : ∀ x ∈ D, TemporalAt 2 G x) :
    Contrast K D (eqn g) (eqn G) := by
  constructor
  · intro p x hd hx
    have hr := hG p (hx.mem_closed hD hd)
    have out := Pw.post (h.power p x hd hx) (hx.post hr.smooth.continuousAt)
      (hr.eventually_temporal.self_of_nhds.cAt_wpOf.of_le (WithTop.coe_le_coe.mpr le_top))
    exact out
  intro p
  obtain ⟨z, hz, hn⟩ := h.node p
  refine ⟨z, hz, fun x hd hx => ?_⟩
  have hr := hG p (hx.mem_closed hD hd)
  have hc := Pw.post_df (x := x) (g := g) (b := G) (w := wrad K.val z x)
    (Pw.congr (hn x hd hx) (Ev.all (smul_sub ..))) (h.power p x hd hx)
    (by evt [hd, hg]; exact (hg _ hd).smooth.differentiableAt (by norm_num))
    (hd.mono fun hd => (hG _ hd).smooth.differentiableAt (by norm_num))
    (hx.post hr.smooth.continuousAt) (cvD hx hr.smooth (wrad_cv hx hz))
    (hr.eventually_temporal.self_of_nhds.cAt_wpOf.of_le (WithTop.coe_le_coe.mpr le_top))
  refine hc.prodMk ?_
  change Pw K (wrad K.val z x • (0 - 0 : Low Unit))
  simp only [sub_self, smul_zero]
  exact Pw.zero

end RayProof
end

-- end internal

public section

open Set Wave
open Ray (Phase event)
open RayProof -- internal

open Construction (Leg) -- internal

variable {K : Scale} {D : Set (X 4)}
variable {z : ℋ (Phase 3)} {Z : Phase 3}
variable {s t : ℋ ℝ} {s₀ t₀ : ℝ}

variable {g : ℋ (X 4 → Mat 4)} {G : X 4 → Mat 4}

/-- Under metric contrast, a staying geometric ray (convergent start phase
and times; nonzero limiting momentum) has a staying limit; endpoint phase
converges.

Thus also a route to construction when the reference segment stays in the
interior: apply this up to a putative first exit (using compact
continuation, `Ray.continue_compact` in `Geo.Ray.Bounds`); a limit of exit
events must still be interior, contradiction. -/
theorem MetricContrast.segment (h : MetricContrast K D g G)
    (hD : IsCompact D)
    (hg : Ev (∀ x ∈ D, TemporalAt 2 g x))
    (hG : ∀ x ∈ D, TemporalAt 2 G x)
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z Z) (hZ : Z.2 ≠ 0)
    (hseg : Ev (Ray.Segment g s t z D)) :
    Ray.Segment G s₀ t₀ Z D ∧
      Cv (Ray.flow g 0 s t z) (Ray.flow G 0 s₀ t₀ Z) := /-impl-/ by
  have hs' : Ev (Leg D (eqn g) true s t z ∧
      (state (eqn g) true s t z).1 = Ray.flow g 0 s t z) := by
    evt [hg, hseg]
    obtain ⟨p, hp⟩ := RayPath.of_ray hseg.flows
      (fun r hr => match_eqn hg _ (hseg.stays r hr))
    have stays : ∀ r ∈ uIcc s t, event r (traj (eqn g).prin true s r z) ∈ D := by
      intro r hr
      rw [hp _ hr]
      exact hseg.stays r hr
    exact ⟨⟨.of_flows p.flows (fun r hr => (reg_eqn hg).1 _ (stays r hr)) p.good, stays⟩,
      hp t right_mem_uIcc⟩
  obtain ⟨k, cv⟩ := pass (contrast_eqn h hD.isClosed hg hG)
    (hg.mono fun hg => reg_eqn hg) (reg_eqn hG) hD hZ _ _ _ hs ht hz
    (Ev.and_iff.mp hs').1
  refine ⟨(segment_iff (match_eqn hG)).mpr ⟨hZ, k.tr.flows, k.here⟩, ?_⟩
  obtain ⟨_, he⟩ := k.tr.toRayPath.to_ray (fun r hr => match_eqn hG _ (k.here r hr))
  rw [← he t₀ right_mem_uIcc]
  exact Cv.congr_ev cv.fst_nhds (Ev.and_iff.mp hs').2

variable {ι : Type}
variable [Fintype ι] [DecidableEq ι]
variable {a : ℋ (LinearEq ι)} {L : LinearEq ι}

/-- Robust propagation along rays. Contrast ignoring potential, staying
segments, convergent start phase and times, nonzero limiting momentum.
Conclusion: staying limit ray, convergence of endpoint phase, and
convergence even for weighted transports (any converging frequency
exponent). -/
theorem Contrast.transport
    (h : Contrast K D (noPot a) (noPot L)) (hD : IsCompact D)
    (ha : Ev (COn 2 a D ∧ ∀ x ∈ D, (a x).p.Good))
    (hL : COn 2 L D ∧ ∀ x ∈ D, (L x).p.Good)
    (hs : Cv s s₀) (ht : Cv t t₀) (hz : Cv z Z) (hZ : Z.2 ≠ 0)
    (e : Bool)
    (hf : Ev (Ode.Flows (fun r => Ray.hamil (ham a.wp e r)) s t z))
    (hst : Ev (∀ u ∈ uIcc s t, Ray.event u (traj a.wp e s u z) ∈ D)) :
    Ode.Flows (fun r => Ray.hamil (ham L.wp e r)) s₀ t₀ Z ∧
    (∀ u ∈ uIcc s₀ t₀, Ray.event u (traj L.wp e s₀ u Z) ∈ D) ∧
    Cv (traj a.wp e s t z) (traj L.wp e s₀ t₀ Z) ∧
    ∀ (j : ℋ ℝ) j₀, Cv j j₀ →
      Cv (weightedTransport a e j s t z) (weightedTransport L e j₀ s₀ t₀ Z) := /-impl-/ by
  have ha' := ha.mono (fun ha => reg_nopot ha)
  have step : Ev (Leg D (noPot a) e s t z) := by
    evt [hf, hst, ha']
    exact ⟨.of_flows hf (fun u hu => ha'.1 _ (hst u hu))
      (fun u hu => ha'.2 _ (hst u hu)), hst⟩
  obtain ⟨k, cv⟩ := pass h ha' (reg_nopot hL) hD hZ _ _ _ hs ht hz step
  have ct : Cv (traj a.wp e s t z) (traj L.wp e s₀ t₀ Z) := cv.fst_nhds
  have tr : Cv (Wave.transport a e s t z) (Wave.transport L e s₀ t₀ Z) := cv.snd_nhds
  refine ⟨k.tr.flows, k.here, ct, fun j j₀ hj => ?_⟩
  have ne : (traj L.wp e s₀ t₀ Z).2 ≠ 0 := k.tr.toRayPath.end_ne
  have fs := hz.post (Ray.freq_reg hZ).continuousAt
  have ft := ct.post (Ray.freq_reg ne).continuousAt
  have p := (Ray.freq_pos.mpr hZ).ne'
  exact ((ft.div fs p).rpow hj (.inl (div_ne_zero (Ray.freq_pos.mpr ne).ne' p))).smul tr

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
