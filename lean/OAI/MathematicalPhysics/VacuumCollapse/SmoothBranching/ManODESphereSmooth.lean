module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphereFlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Higher regularity for spherical flows

Basic consequences of smooth dependence for the `SphereField` API.

We also prove an invariant-graph transport lemma, used to upgrade
regularity of the closed null graph along each regular generator:
propagate the slice by smooth characteristic ODE to obtain a
smooth parametrization, then use nonsingularity of angular
projection (already available using the C¹ ODE on the graph).
This implements the final paragraph of Aj2.3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

/-! ## Invariant graphs -/

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma descend [FiniteDimensional ℝ E] {f g : E → E} {u : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x)
    (hg : DifferentiableAt ℝ g (f x))
    (he : g ∘ f =ᶠ[𝓝 x] id)
    (hu : ContDiffAt ℝ ∞ (u ∘ f) x) :
    ContDiffAt ℝ ∞ u (f x) := by
  have hk : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hd := (hf.differentiableAt hk).hasFDerivAt
  have eq := (hg.hasFDerivAt.comp x hd).unique ((hasFDerivAt_id _).congr_of_eventuallyEq he)
  have left : Function.LeftInverse (fderiv ℝ g (f x)) (fderiv ℝ f x) :=
    fun v => DFunLike.congr_fun eq v
  let L := (fderiv ℝ f x).toLinearMap
  have hi : Function.Injective L := left.injective
  let e := (LinearEquiv.ofBijective L
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt f (e : E →L[ℝ] E) x := hd
  have hs := hf.hasStrictFDerivAt' hd' hk
  let p := hf.localInverse hd' hk
  have hp : ContDiffAt ℝ ∞ p (f x) := hf.to_localInverse hd' hk
  have hpx : p (f x) = x := hs.localInverse_apply_image
  have hu' : ContDiffAt ℝ ∞ (u ∘ f) (p (f x)) := by rwa [hpx]
  refine (hu'.comp _ hp).congr_of_eventuallyEq ?_
  have he' : ∀ᶠ y in 𝓝 (f x), f (p y) = y := hs.eventually_right_inverse
  exact he'.mono fun _ hy => congrArg u hy.symm

variable [FiniteDimensional ℝ E] [CompleteSpace F]

/-- Transport smoothness of an invariant graph. Only require
smoothness for the lifted field at points of one trajectory, and
invariance in a neighborhood. -/
public lemma smooth_graph_of_invariant {v : ℝ × E → E} {u : ℝ × E → F}
    {rhs : ℝ × E × F → E × F} {s t : ℝ} {x : E}
    (hl : (odeC v).Lives s x t)
    (hseed : ContDiffAt ℝ ∞ (fun x => u (s, x)) x)
    (hc : ∀ r ∈ uIcc s t,
      ContDiffAt ℝ ∞ rhs (r, (odeC v).flow s x r, u (r, (odeC v).flow s x r)))
    (hi : ∀ r ∈ uIcc s t, ∀ᶠ p in 𝓝 (r, (odeC v).flow s x r),
      DifferentiableAt ℝ u p ∧
      rhs (p.1, p.2, u p) = (v p, fderiv ℝ u p (1, v p))) :
    ContDiffAt ℝ ∞ u (t, (odeC v).flow s x t) := by
  have g := odeC_good v
  have g' := odeC_good rhs
  let f (p : ℝ × E) := (odeC v).flow s p.2 p.1
  let lift (p : ℝ × E) := (f p, u (p.1, f p))
  -- Propagate the lifted solution, also for nearby initial points.
  let A := {p | DifferentiableAt ℝ u p ∧
    rhs (p.1, p.2, u p) = (v p, fderiv ℝ u p (1, v p)) ∧ ContDiffAt ℝ 1 rhs (p.1, p.2, u p)}
  have hA (r) (hr : r ∈ uIcc s t) : A ∈ 𝓝 (r, f (r, x)) := by
    have hu : ContinuousAt (fun p => (p.1, p.2, u p)) (r, f (r, x)) :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk ((hi r hr).self_of_nhds.1.continuousAt))
    have hc₁ := (hc r hr).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    filter_upwards [hi r hr, hu.eventually (hc₁.eventually (by simp))] with p hp hc'
    exact ⟨hp.1, hp.2, hc'⟩
  have ti : Continuous (fun p : ℝ × E => (s, p.2, p.1)) :=
    continuous_const.prodMk (continuous_snd.prodMk continuous_fst)
  have ev : ∀ᶠ p in 𝓝 (t, x), (odeC v).Lives s p.2 p.1 :=
    ti.continuousAt (g.isOpen_flowSet.mem_nhds (show (s, x, t) ∈ _ from hl))
  have sol : ∀ᶠ p in 𝓝 (t, x), (odeC rhs).Sol (fun r => lift (r, p.2)) (uIcc s p.1) := by
    filter_upwards [ev, ti.continuousAt.eventually (g.eventually_segment hl hA)] with p hl' hp r hr
    obtain ⟨du, eq, cd⟩ := hp r hr
    have hd := g.hasDerivAt (g.uIcc_life hl' hr)
    have hd' := du.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk hd)
    exact ⟨cd, eq.symm ▸ (hd.prodMk hd').hasDerivWithinAt⟩
  -- Thus the lift has smooth joint dependence by the smooth lifted ODE.
  have init (y : E) : lift (s, y) = (y, u (s, y)) := by
    simp only [lift, f, Evolution.flow_self]
  have high : ContDiffAt ℝ ∞ lift (t, x) := by
    have sol₀ := sol.self_of_nhds
    have hl₀ : (odeC rhs).Lives s (x, u (s, x)) t := ⟨_, sol₀, init x⟩
    have cd : ContDiffAt ℝ ∞ (odeC rhs).flowMap (s, (x, u (s, x)), t) := by
      refine g'.contDiffAt_flowMap hl₀ (by simp) (by simp) ?_
      intro r hr
      have he := g'.eq_of_sol isPreconnected_uIcc sol₀ left_mem_uIcc hr
      rw [← odeC, ← init, he]
      exact hc r hr
    let data (p : ℝ × E) := (s, (p.2, u (s, p.2)), p.1)
    have cd' : ContDiffAt ℝ ∞ data (t, x) :=
      contDiffAt_const.prodMk ((contDiffAt_snd.prodMk (hseed.comp (t, x) contDiffAt_snd)).prodMk
        contDiffAt_fst)
    refine (cd.comp (f := data) _ cd').congr_of_eventuallyEq ?_
    filter_upwards [sol] with p hp
    have he := g'.eq_of_sol isPreconnected_uIcc hp left_mem_uIcc right_mem_uIcc
    rw [init] at he
    exact he.symm
  -- Descend through the angular map, which already has a C¹ left inverse.
  let F (p : ℝ × E) := (p.1, f p)
  let G (p : ℝ × E) := (p.1, (odeC v).flow p.1 p.2 s)
  have hF : ContDiffAt ℝ ∞ F (t, x) := contDiffAt_fst.prodMk high.fst
  refine descend (g := G) hF ?_ ?_ high.snd
  · have cd : ContDiffAt ℝ 1 (odeC v).flowMap (t, f (t, x), s) :=
      odeC_contDiffAt_flowMap hl.symm
    have back : ContDiffAt ℝ 1 (fun p => (p.1, p.2, s)) (F (t, x)) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
    have hG : ContDiffAt ℝ 1 G (F (t, x)) :=
      contDiffAt_fst.prodMk (cd.comp (f := fun p => (p.1, p.2, s)) (F (t, x)) back)
    exact hG.differentiableAt one_ne_zero
  · exact ev.mono fun _ hl' => Prod.ext rfl (g.flow_back hl')

end

namespace SphereField

variable {n : ℕ} {v : ℝ × V n → V n} {k : ℕ∞ω} {I : Set ℝ}
  {s t : ℝ} {x : V n}

lemma cd_φ_of (hc : ContDiffAt ℝ k (odeC v).flowMap (0, x, t)) :
    ContDiffAt ℝ k (φ v) (t, x) :=
  hc.comp (f := fun p => (0, p.2, p.1)) (t, x)
    (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst))

lemma cd_label_of (hc : ContDiffAt ℝ k (odeC v).flowMap (t, x, 0)) :
    ContDiffAt ℝ k (label v) (t, x) :=
  hc.comp (f := fun p => (p.1, p.2, 0)) (t, x)
    (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

namespace Good

variable (h : Good v k I)
include h

public lemma cd_flow (hs : s ∈ I) (ht : t ∈ I) (hx : rad x = 1) :
    ContDiffAt ℝ k (odeC v).flowMap (s, x, t) := by
  have hk : k ≠ ω := (h.le_infty.trans_lt (by simp : (∞ : ℕ∞ω) < ω)).ne
  refine (odeC_good v).contDiffAt_flowMap (h.lives hs ht hx) h.one_le hk (fun r hr => ?_)
  have hr' := h.interval.ordConnected.uIcc_subset hs ht hr
  exact h.cd hr' (h.rad_flow hs hr' hx)

public lemma cd_φ (ht : t ∈ I) (hx : rad x = 1) : ContDiffAt ℝ k (φ v) (t, x) :=
  cd_φ_of (h.cd_flow h.zero_mem ht hx)

public lemma cd_label (ht : t ∈ I) (hx : rad x = 1) : ContDiffAt ℝ k (label v) (t, x) :=
  cd_label_of (h.cd_flow ht h.zero_mem hx)

public lemma d_label (ht : t ∈ I) (hx : rad x = 1) :
    fderiv ℝ (label v) (t, x) (1, v (t, x)) = 0 := by
  let F r := (odeC v).flow t x r
  have e : F t = x := Evolution.flow_self ..
  rw [← e]
  have hd := h.hasDerivAt_flow ht ht hx
  have dl : DifferentiableAt ℝ (label v) (t, F t) :=
    e.symm ▸ (h.one.cd_label ht hx).differentiableAt one_ne_zero
  refine (dl.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hd)).unique ?_
  refine (hasDerivAt_const t (label v (t, x))).congr_of_eventuallyEq ?_
  have g := odeC_good v
  filter_upwards [(g.isOpen_life t x).mem_nhds (h.lives ht ht hx)] with r hr
  exact g.flow_flow hr (h.lives ht h.zero_mem hx)

/-- Upgrade regularity along an individual generator from one seed
slice via a smooth lift of the ODE. -/
public lemma smooth_invariant {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {u : ℝ × V n → Y} {rhs : ℝ × V n × Y → V n × Y} {a : V n}
    (ha : rad a = 1)
    (hrhs : ∀ t ∈ I,
      ContDiffAt ℝ ∞ rhs (t, φ v (t, a), u (t, φ v (t, a))))
    (hinv : ∀ t ∈ I, ∀ᶠ q in 𝓝 (t, φ v (t, a)),
      DifferentiableAt ℝ u q ∧ rhs (q.1, q.2, u q) = (v q, fderiv ℝ u q (1, v q)))
    (hseed : ∃ t ∈ I, ContDiffAt ℝ ∞ (fun x => u (t, x)) (φ v (t, a)))
    {t : ℝ} (ht : t ∈ I) :
    ContDiffAt ℝ ∞ u (t, φ v (t, a)) ∧ ContDiffAt ℝ ∞ (φ v) (t, a) ∧
      ContDiffAt ℝ ∞ (label v) (t, φ v (t, a)) := by
  have cu (t) (ht : t ∈ I) : ContDiffAt ℝ ∞ u (t, φ v (t, a)) := by
    obtain ⟨s, hs, hseed⟩ := hseed
    rw [← h.flow_φ hs ht ha]
    have sub := h.interval.ordConnected.uIcc_subset hs ht
    refine smooth_graph_of_invariant (rhs := rhs) (h.lives hs ht (h.rad_φ hs ha)) hseed ?_ ?_
    · intro r hr
      rw [h.flow_φ hs (sub hr) ha]
      exact hrhs _ (sub hr)
    · intro r hr
      rw [h.flow_φ hs (sub hr) ha]
      exact hinv _ (sub hr)
  have cv (r) (hr : r ∈ I) : ContDiffAt ℝ ∞ v (r, φ v (r, a)) := by
    have cl : ContDiffAt ℝ ∞ (fun q => (q.1, q.2, u q)) (r, φ v (r, a)) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (cu _ hr))
    have cr := (hrhs _ hr).comp (f := fun q => (q.1, q.2, u q)) (r, φ v (r, a)) cl
    exact cr.fst.congr_of_eventuallyEq ((hinv _ hr).mono fun _ hi => congrArg Prod.fst hi.2.symm)
  refine ⟨cu t ht, cd_φ_of ?_, cd_label_of ?_⟩
  · exact (odeC_good v).contDiffAt_flowMap (h.lives h.zero_mem ht ha) (by simp) (by simp) fun r hr =>
      cv r (h.interval.ordConnected.uIcc_subset h.zero_mem ht hr)
  · refine (odeC_good v).contDiffAt_flowMap (h.lives ht h.zero_mem (h.rad_φ ht ha))
      (by simp) (by simp) ?_
    intro r hr
    have hr' := h.interval.ordConnected.uIcc_subset ht h.zero_mem hr
    rw [← odeC, h.flow_φ ht hr' ha]
    exact cv _ hr'

end Good

end SphereField

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
