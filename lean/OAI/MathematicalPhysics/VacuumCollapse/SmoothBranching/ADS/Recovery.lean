module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability

/-!
# Recovering news by integration in the flat limit

Cf. the final paragraph on the reflecting boundary in the paper Introduction.
Both time orientations use this same formula: the stress limit in the
'Tangent' theorem uses oriented Bondi time in each case. At a fixed angle
integrate that limit, in ordinary cylinder slots, to get news differences;
in particular take one endpoint in the calibrated static region.
This is the recovery from waveforms, not the additional observation on
divergence and recovery using just two cuts.

For use with the reflecting results:

* Use `incoming` and `outgoing` whenever a seed experiment occurs; in
  particular for regular claims and the single-sequence claim with
  subsequences (and e.g. their `exact_tail` forms). Get calibration from
  `Results.calibration`:
  `Box.NewsAPI.past_calibration` since `AFSeed.Quiet` includes `Box.Past`,
  `Box.NewsAPI.window_calibration` since `AFSeed.Test` includes
  `Box.Future`.
* For a singular experiment take a seed as given by
  `ValidSeat.seed`: again these formulas apply (see `Star.Leg.seat`).
  Use also `outgoing_fold` with the through-measurements from
  any sequence of witnesses (`Scale.Witness`), on whatever tail is
  provided, to get the seed's outgoing news up to its last cut. The
  `Through` condition is about the leg box itself, and
  `ValidSeat.seed` includes its `FoldCalibration`.

News is recovered as an angular tensor: we get all its slots, expressed
in cylinder frames. Thus if using the convention of representing that
tensor by extrinsic slots, this recovers its restriction to the tangent
space of the sphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Recovery

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open ADS.Tangent Set Filter MeasureTheory
open scoped Topology
open scoped Matrix.Norms.Elementwise ContDiff

sb_fix_matrix

/-- Convert extrinsic news slots to cylinder slots at a fixed angle. -/
def slots (θ : sph 2) : Mat 3 3 →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun g => pull g (jac (sph 2) (flat 3) sph.incl θ * sndMat 1 2)
    map_add' := by simp only [pull, Matrix.mul_add, Matrix.add_mul, implies_true]
    map_smul' := by
      intro r g
      simp only [pull, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  }

variable (N : V 4 → Mat 3 3)

lemma scale_radiation (θ : sph 2) (t : ℝ) :
    (3 / 2 : ℝ) • radiation N (t, θ) = slots θ (pd 0 N (cylMap (t, θ))) := by
  have h : jac cyl (flat 3) (fun z => z.2.1) (t, θ) =
      jac (sph 2) (flat 3) sph.incl θ * sndMat 1 2 :=
    (((sph.cd_incl 1 θ).hasJacAt le_rfl).comp
      _ (hasJacAt_snd (M := line) (z := (t, θ)))).jac
  rw [radiation, h, smul_smul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, one_smul]
  rfl

section

variable {θ : sph 2} {a b : ℝ} {k : ℕ∞ω}

/-- Integrate the stress limit to recover news differences
(in particular from a static cut where the news is zero). -/
theorem from_radiation (hk : k ≠ 0)
    (h : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ k N (cylMap (t, θ)))
    {g : ℝ → Mat 3 3} (hg : ∀ t ∈ uIoo a b, g t = (3 / 2 : ℝ) • radiation N (t, θ)) :
    IntervalIntegrable g volume a b ∧
    (∫ t in a..b, g t) =
      slots θ (N (cylMap (b, θ))) - slots θ (N (cylMap (a, θ))) := by
  let f := fun (t : ℝ) => N (cylMap (t, θ))
  let df := fun (t : ℝ) => pd 0 N (cylMap (t, θ))
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt f (df t) t :=
    fun t ht => hasDerivAt_tx_left ((h t ht).differentiableAt hk)
  have hdc : ContinuousOn df (Set.uIcc a b) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have hc : ContinuousAt (fun t => cylMap (t, θ)) t := (hasDerivAt_tx_left' t θ.1).continuousAt
    exact (((h t ht).continuousAt_fderiv hk).comp (x := t) hc).clm_apply continuousAt_const
  have hi := hdc.intervalIntegrable (μ := MeasureTheory.volume)
  have he : EqOn g (fun t => slots θ (df t)) (uIoo a b) :=
    fun _ ht => (hg _ ht).trans (scale_radiation N θ _)
  rw [intervalIntegral.integral_congr_uIoo he, intervalIntegrable_congr_uIoo he]
  refine ⟨((slots θ).continuous.comp_continuousOn hdc).intervalIntegrable, ?_⟩
  refine ((slots θ).intervalIntegral_comp_comm hi).trans ?_
  exact (congrArg _ (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi)).trans
    ((slots θ).map_sub _ _)

end

variable (R : ℕ → Scale) (o : ℕ → Offset)
variable (U : ℕ → Set cyl) (τ : ℕ → cyl → Mat 3 3) (p : Pol) (θ : sph 2)

/-- Wall inputs multiplied by m. Keep cylinder frames for all sampling. -/
def sample (t : ℝ) (n : ℕ) : Mat 3 3 :=
  (R n).m • τ n (stamp (R n).m p (o n p) (t, θ))

/-- The integrand for news, from stress limits. Endpoint values immaterial. -/
def integrand (t : ℝ) : Mat 3 3 :=
  (3 / 2 : ℝ) • limUnder atTop (sample R o τ p θ t)

def Arrives (t : ℝ) (F : Mat 3 3) : Prop :=
  (∀ᶠ n in atTop, stamp (R n).m p (o n p) (t, θ) ∈ U n) ∧
  Tendsto (sample R o τ p θ t) atTop (𝓝 F)

/-- Validity and result of recovery. Samples eventually available and
converging, pointwise in the open interval from a to b. Thus arbitrary
values outside U cannot affect the result. -/
structure Receives (B : Box) (a b : ℝ) : Prop where
  arrives (t) : t ∈ uIoo a b → Arrives R o U τ p θ t (radiation B.news (t, θ))
  integrable : IntervalIntegrable (integrand R o τ p θ) volume a b
  news : (∫ t in a..b, integrand R o τ p θ t) = slots θ (B.news (cylMap (b, θ)))

variable {R o U τ p θ}
variable {B : Box} {a b : ℝ} {k : ℕ∞ω}

lemma receives (hk : k ≠ 0) (hc : B.Calibration k) (ha : a ≤ B.early)
    (hs : ∀ t ∈ uIcc a b, ContDiffAt ℝ k B.news (cylMap (t, θ)))
    (hp : ∀ t ∈ uIoo a b, Arrives R o U τ p θ t (radiation B.news (t, θ))) :
    Receives R o U τ p θ B a b := by
  have ha₀ : B.news (cylMap (a, θ)) = 0 := hc.news_zero (sph.incl_ne_zero θ) ha
  have h := from_radiation B.news hk hs (g := integrand R o τ p θ)
    (fun t ht => congrArg ((3 / 2 : ℝ) • ·) (hp t ht).2.limUnder_eq)
  rw [ha₀, map_zero, sub_zero] at h
  exact ⟨hp, h.1, h.2⟩

lemma receives_future (hk : k ≠ 0) (hc : B.WindowCalibration k)
    {d : ℝ} (hd : d ≤ B.final θ.1)
    (ha : a ≤ B.early) (ha' : a ≤ d) (hb : b ≤ d)
    (hp : ∀ t < d, Arrives R o U τ .future θ t (radiation B.news (t, θ))) :
    Receives R o U τ .future θ B a b :=
  have h : max a b ≤ d := max_le ha' hb
  receives hk hc.toCalibration ha
    (fun _ ht => hc.news_cd (sph.incl_ne_zero θ) (le_trans (le_trans ht.2 h) hd))
    (fun t ht => hp t (lt_of_lt_of_le ht.2 h))

section

variable {E : Experiment} {O : ℕ → Offset} {X : ℕ → Universe} {s : AFSeed}

lemma arrives (h : E.Occurs R O X o) {w : Waveform} (hw : w ∈ E.waves)
    {t : ℝ} (ht : (t, θ) ∈ w.dom) :
    Arrives R o (wallTimes ∘ X) (Universe.stress ∘ X) w.pol θ t (w.signal (t, θ)) :=
  let probe : E.Test := ⟨w, hw, {(t, θ)}, isCompact_singleton, singleton_subset_iff.mpr ht⟩
  ⟨(h.radiation probe 0).mono (fun _ hn => (hn _ rfl).1), h.pointwise hw ht⟩

variable (θ)

/-- Recovery of incoming news at any finite retarded time, integrating from
a static time. Use with past calibration. -/
theorem incoming (h : s.experiment.Occurs R O X o) (hB : s.Quiet B)
    (hc : B.PastCalibration) (ha : a ≤ B.early) (b : ℝ) :
    Receives R o (wallTimes ∘ X) (Universe.stress ∘ X) .past θ B a b :=
  receives (by simp) hc.toCalibration ha (fun _ _ => hc.news_cd (sph.incl_ne_zero θ))
    (fun _ _ => arrives h (w := B.wave .past) (.inl ⟨B, hB, rfl⟩) trivial)

variable {θ}

/-- Recovery of outgoing news up to the top of any regular test box,
integrating from a static time. Use with window calibration. -/
theorem outgoing (h : s.experiment.Occurs R O X o) (hB : s.Test B)
    (hc : B.WindowCalibration ∞) (ha : a ≤ B.early) (hb : b ≤ B.final θ.1) :
    Receives R o (wallTimes ∘ X) (Universe.stress ∘ X) .future θ B a b :=
  receives_future (by simp) hc le_rfl ha (ha.trans (hc.early_lt_final (sph.incl_ne_zero θ)).le) hb
    (fun _ ht => arrives h (w := B.wave .future) (.inr ⟨B, hB, rfl⟩) ht)

end

/-- Recovery of outgoing news in the singular experiment — up to and
including the final cut of the seed. Input traces and domains use the stress
and wall through the deadline, as in the through-comparison. -/
theorem outgoing_fold (hk : k ≠ 0) (hc : B.FoldCalibration k)
    {K : ℕ} {last : ℕ → sph 2 → ℝ}
    (h : ∀ᶠ n in atTop, Through (U n) (τ n) (R n).m (o n .future) (last n)
      (fun φ => B.last φ.1) (B.wave .future).dom (radiation B.news) K (n+1))
    (ha : a ≤ B.early) (hb : b ≤ B.last θ.1) :
    Receives R o U τ .future θ B a b := by
  have hd := hc.last_between (sph.incl_ne_zero θ)
  refine receives_future hk hc.toWindowCalibration hd.2.le ha (ha.trans hd.1.le) hb (fun t ht => ?_)
  have hε (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, tol (n+1) < ε :=
    (tendsto_tol.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds he)
  have ht₁ : ∀ᶠ n : ℕ in atTop, -t ≤ ↑(n+1) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop _)
  have hp : ∀ᶠ n in atTop,
      Pulse (U n) (τ n) (R n).m .future (o n .future)
        (radiation B.news) K (tol (n+1)) (t, θ) := by
    filter_upwards [h, ht₁, hε _ (sub_pos.mpr ht)] with n hn ht₁ ht₂
    refine (hn.pulse _ (neg_le.mpr ht₁) ?_).2
    have ht₃ := (hn.deadline.dist_lt θ).trans ht₂
    rw [Real.dist_eq, abs_lt, neg_sub] at ht₃
    exact (sub_lt_sub_iff_right _ |>.mp ht₃.1).le
  refine ⟨hp.mono (fun _ hn => hn.1), Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  exact (hp.and (hε ε he)).mono fun _ hn => hn.1.2.dist_lt.trans hn.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Recovery
