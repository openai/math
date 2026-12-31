module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Studio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereTarget
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Instrument

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-!
# Prescribe stationary pole data

The main result `Instrument.perform` uses a prepared instrument (see
`Prepare`) to prescribe continuous families of stationary solutions.
At each sphere, the retraction fixes tangent perturbations to first
order in a strict (secant) sense. This and high-mode control will let
us dial the readings continuously. We'll do so around two-scale
deformations to get additional geometric properties like escape.
-/

open Solve Drive Cyl Filter Topology Set

/-! ## Tangent control of notes -/

variable [Cut] {n : ℕ} (I : Instrument n)

omit [Cut] in
private theorem nice (h : Canvas (high n)) : Nice h.g :=
  h.nice (by unfold high fee; omega)

include I

private def drift (t : ℝ) : Canvas (high n) →ₗ[ℝ] Response where
  toFun h := I.out t h.g
  map_add' h k := (I.studio t).output.add _ _ (nice h) (nice k)
  map_smul' a h := (I.studio t).output.smul _ (nice h) a

private theorem drift_diff (t : ℝ) (h : Canvas (high n)) (b : Bool) :
    DifferentiableAt ℝ (I.drift t h .inner) (stereoPole b) :=
  ((I.studio t).smooth _ (nice h) _ _ (ne_zero_of_mem_shell (stereoPole_mem b))).differentiableAt
    (by simp)

private def linear (t : ℝ) : Canvas (high n) →ₗ[ℝ] Notes where
  toFun h := reply (I.drift t h)
  map_add' h k := by
    rw [map_add]
    funext b
    simp only [Pi.add_apply, reply, pd,
      fderiv_add (I.drift_diff t h b) (I.drift_diff t k b)]
    rfl
  map_smul' a h := by
    rw [map_smul]
    funext b
    simp only [Pi.smul_apply, reply, pd,
      fderiv_const_smul (I.drift_diff t h b)]
    rfl

private theorem drive_pair (t : ℝ) :
    ∃ M, ∀ f ∈ Spin.high M, ∀ g ∈ Spin.high M,
      ∃ h ∈ I.tangent t, I.drift t h .inner = f ∧ I.drift t h .outer = g := by
  obtain ⟨M, hM⟩ := I.drives t
  refine ⟨M, fun f hf g hg => ?_⟩
  let w : Response := fun s => match s with
    | .inner => f
    | .outer => g
  obtain ⟨-, ⟨h, hh, rfl⟩, he⟩ := hM w (by rintro (_|_) <;> assumption)
  exact ⟨h, hh, congrFun he .inner, congrFun he .outer⟩

private theorem right (t : ℝ) :
    ∃ T : Notes →L[ℝ] Canvas (high n), ∀ a,
      T a ∈ I.tangent t ∧ I.linear t (T a) = a := by
  let V := I.tangent t
  let f := (I.linear t).comp V.subtype
  have onto : Function.Surjective f := by
    intro y
    let v (b : Bool) := X.cons (y b).1 (X.cons 0 (y b).2.1)
    obtain ⟨M, hM⟩ := I.drive_pair t
    obtain ⟨g, hg, hv, hd⟩ := Spin.high_poles M v (fun b => (y b).2.2) (by simp [v])
    obtain ⟨h, hh, hi, -⟩ := hM g hg 0 (Submodule.zero_mem _)
    refine ⟨⟨h, hh⟩, show reply (I.drift t h) = y from ?_⟩
    funext b
    simp [reply, hi, hv, hd, v]
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  exact ⟨(V.subtype.comp g).toContinuousLinearMap, fun a =>
    ⟨(g a).2, DFunLike.congr_fun hg a⟩⟩

-- Seam tangent opens both poles and passes the Lyapunov and swing tests,
-- using joint high-mode control on the two horizons.

private theorem special :
    ∃ t h N θ, h ∈ I.tangent t ∧
      I.linear t h = tune opening ∧
      Lyapunov (I.drift t h) ∧
      Passage.Swing (toPair (I.x t).g) (stereoPole true) θ (I.drift t h .outer θ).tail N := by
  obtain ⟨t, θ, w, N, hs⟩ := I.swing
  obtain ⟨M, hM⟩ := I.drive_pair t
  obtain ⟨f, hf, φ, h0, hd, hφ⟩ := Spin.high_witness M
  obtain ⟨g, hg, hv⟩ := Spin.high_value M hs.target_shell (X.cons 0 w)
    (by simpa using hs.tangent)
  obtain ⟨h, hh, hi, ho⟩ := hM f hf g hg
  refine ⟨t, h, N, θ, hh, ?_, ?_, ?_⟩
  · change reply (I.drift t h) = _
    funext b
    simp only [reply, hi, h0, hd, X.tail_smul, tune]
    refine Prod.ext (by simp [opening, Rates.κ]) (Prod.ext rfl ?_)
    funext i j
    have ax (k) : axis (X 3) k = Pi.single k 1 := rfl
    fin_cases i <;> fin_cases j <;> simp [X.tail, ax, opening, Rates.b, Rates.ω]
  · rw [Lyapunov, hi]
    exact ⟨φ, hφ⟩
  · simpa [ho, hv] using hs

/-! ## Secant inversion -/

private def playback (a : Input n) : Notes := I.read (I.r a).g

private theorem playback_step {t : ℝ} {d : ℋ ℝ} {a b : ℋ (Input n)} {v}
    (hv : v ∈ I.tangent t) (s : CvStep d a b (t, I.x t) (0, v)) :
    Cv (d⁻¹ • (I.playback b - I.playback a)) (I.linear t v) :=
  (I.studio t).secant (I.fixes hv s)

private theorem adjust : ∃ F, ∀ t, Dial.Adjusts I.playback F (t, I.x t) := by
  obtain ⟨F, h⟩ := Dial.select I.playback
  refine ⟨F, fun t => h _ ?_ ?_⟩
  · have near := (I.studio t).cont
    rw [← I.ref t] at near
    filter_upwards [(I.warm t).near, (I.warm t).cont.eventually near]
      with a w c using c.comp w.cont
  · obtain ⟨T, hT⟩ := I.right t
    refine ⟨(0 : Notes →L[ℝ] ℝ).prod T, ?_⟩
    intro a b d v s
    rw [← (hT v).2]
    exact I.playback_step (hT v).1 s

/-!
## A two-scale performance

Take the special tangent h at the seam. Extend it as a constant
(it's OK if no longer tangent outside the seam, thanks to the radial bias):

* Larger displacement η in a radial direction: ensure horizon rises.
* Small displacement μ = ηr along h.
* Adjust so that the notes change by exactly μ (times the specification).
* At the seam, this adjustment needn't disturb first-order behavior at
  all in the relevant limit (even at the small scale); this gives the
  extra generator dynamics there.
-/

private theorem drift_zero (t) : I.drift t (I.radial t) = 0 := (I.radial_ok t).2.1

private theorem linear_zero (t) : I.linear t (I.radial t) = 0 := by
  rw [← map_zero (I.linear t)]
  exact congrArg reply ((I.drift_zero t).trans (map_zero (I.drift t)).symm)

omit [Cut] I in
private theorem continuous_fundamental : Continuous fundamental := by
  unfold fundamental
  fun_prop

omit [Cut] I in
private theorem continuous_tune : Continuous tune := by
  unfold tune
  dsimp only [Rates.κ, Rates.b, Rates.ω]
  apply continuous_pi
  intro b
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private abbrev Control := ℝ × ℝ × ℝ × Score

private def request (h : Canvas (high n)) (p : Control) : Input n × Notes :=
  let (y, r, η, s) := p
  ((y, I.x y) + η • ((0, I.radial y + r • h) : Input n),
   fundamental (I.κ y) + η • (r • tune s))

private theorem request_cont (h) : Continuous (I.request h) := by
  have := I.cr
  have := I.cx
  have := I.cκ
  have := continuous_fundamental
  have := continuous_tune
  unfold request
  dsimp only
  fun_prop

private def input (h : Canvas (high n)) : Control → Input n :=
  I.adjust.choose ∘ I.request h

variable {h : Canvas (high n)}

/-- First-order behavior throughout: if our aim is right to order η for
the limiting r₀, the adjusted step retains our tangent. -/
private theorem behavior {t r₀ : ℝ} {s₀ : Score}
    {y r η : ℋ ℝ} {s : ℋ Score}
    (cy : Cv y t) (cr : Cv r r₀) (cη : Cv η 0) (cs : Cv s s₀)
    (pr : Ev (0 < r)) (pη : Ev (0 < η)) (gap : Ev (Gap s.1 2))
    (hv : r₀ • h ∈ I.tangent t) (aim : I.linear t (r₀ • h) = r₀ • tune s₀) :
    let p : ℋ Control := (y, r, η, s)
    let a : ℋ (Input n) := I.input h p
    CvStep η (thin (I.x y)) (I.r a) (thin (I.x t)) (thin (I.radial t + r₀ • h)) ∧
    Ev (ContinuousAt (I.input h) p ∧ Warm I.r a ∧
      InTune I.read (I.r a).g (I.κ y) (η*r) s) := by
  intro p a
  have step : CvStep η (y, I.x y) (I.request h p).1 (t, I.x t) (0, I.radial t + r₀ • h) :=
    .line cη pη (cy.prodMk_nhds (cy.post I.cx.continuousAt))
      (cv_const.prodMk_nhds ((cy.post I.cr.continuousAt).add (cr.smul cv_const)))
  have f (z) : I.playback (z, I.x z) = fundamental (I.κ z) := by
    rw [playback, I.ref]
    exact (I.studio z).ref
  have target : CvStep η (I.playback (y, I.x y)) (I.request h p).2 (I.playback (t, I.x t))
      (I.linear t (I.radial t + r₀ • h)) := by
    simp only [f, map_add, I.linear_zero, zero_add, aim]
    exact .line cη pη
      (cy.post (continuous_fundamental.comp I.cκ).continuousAt)
      (cr.smul (cs.post continuous_tune.continuousAt))
  have vel := add_mem (I.radial_ok t).1 hv
  obtain ⟨adjusted, ok⟩ := (I.adjust.choose_spec t).step step (I.playback_step vel step) target
  refine ⟨by simpa only [I.ref] using! I.fixes vel adjusted, ?_⟩
  evt [ok, adjusted.right.ev (I.warm t).near, pr, pη, gap] with ok warm pr pη gap
  refine ⟨ok.1.comp (f := I.request h) (I.request_cont h).continuousAt,
    warm, gap, mul_pos pη pr, ?_⟩
  rw [mul_smul]
  exact ok.2

/-! ## Choosing the scale ratio and the tolerances -/

omit [Cut] I in
private theorem radius (P : ℝ → ℝ → Prop)
    (h : ∀ {t : ℝ} {y r : ℋ ℝ}, Cv y t → Cv r 0 → Ev (0 < r) → Ev (P y r)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ (∀ x, P x (f x)) := by
  let S := {p : ℝ × ℝ | 0 < p.2 → P p.1 p.2}
  by_cases all : S = univ
  · exact ⟨_, continuous_const, fun _ => one_pos, fun x =>
      (show (x, 1) ∈ S by rw [all]; trivial) one_pos⟩
  let d x := Metric.infDist (x, 0) Sᶜ
  have pos (x) : 0 < d x := by
    apply (Metric.infDist_pos_iff_notMem_closure (nonempty_compl.mpr all)).mp
    rw [closure_compl, notMem_compl_iff, mem_interior_iff_mem_nhds]
    exact eventually_of_follows fun p c => Ev.imp_iff.mpr (h c.fst_nhds c.snd_nhds)
  refine ⟨fun x => d x / 2, by unfold d; fun_prop, fun x => half_pos (pos x), fun x => ?_⟩
  have : dist (x, 0) (x, d x/2) < d x := by
    simpa [Prod.dist_eq, abs_of_pos (pos x)] using pos x
  exact notMem_compl_iff.mp (Metric.notMem_of_dist_lt_infDist this) (half_pos (pos x))

-- First the generic tests (no Escape etc.), assuming the ratio r
-- is small enough and both amplitudes are sufficiently small.

private def BaseOK (h : Canvas (high n)) (N : ℕ) (y r : ℝ) :=
  ∀ η ∈ Ioc 0 r, ∀ s ∈ Metric.closedBall opening 1, Gap s.1 2 →
    let p := (y, r, η, s)
    ContinuousAt (I.input h) p ∧ Warm I.r (I.input h p) ∧
    Dialed (I.r (I.input h p)).frame (I.κ y) (η*r)
      (planned s.1 (I.κ y) (η*r)) (southern s.2 (I.κ y) (η*r)) False N

private theorem base_radius (h) (N) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, 0 < f t) ∧
      (∀ t, I.BaseOK h N t (f t)) := by
  apply radius
  intro t y r cy cr pr
  unfold BaseOK
  refine Ev.forall_imp.mpr fun η hη => Ev.forall_imp.mpr fun s hs => Ev.imp_iff.mpr fun gap => ?_
  have pos : Ev (0 < η) := hη.mono fun h => h.1
  have cη : Cv η 0 := squeeze_zero' (pos.mono fun h => h.le) (hη.mono fun h => h.2) cr
  obtain ⟨_, -, cs⟩ := exists_cv_mem (isCompact_closedBall ..) hs
  -- As r→0, step direction is radial: this ensures the rise.
  obtain ⟨step, ok⟩ := I.behavior (h := h) cy cr cη cs pr pos gap (by simp) (by simp)
  simp only [zero_smul, add_zero] at step
  have rise := (I.studio t).rise (μ := η*r) step
    (Ev.all (I.studio _).sphere) (I.radial_ok t).2.2
    (cr.congr_ev (by evt [pos]; rw [mul_comm, mul_div_cancel_right₀ _ pos.ne']))
  have crest := Cv.ev (step.right.prodMk_nhds (cy.post I.cκ.continuousAt)) (I.studio t).crest
  evt [ok, rise, crest, step.right.ev (I.studio t).peaks] with ok rise crest peaks
  exact ⟨ok.1, ok.2.1, crest.1, crest.2, rise, peaks _ _ _ ok.2.2 N⟩

private theorem seam_radius {t : ℝ} {N : ℕ} {θ : X 3}
    (hh : h ∈ I.tangent t)
    (ho : I.linear t h = tune opening)
    (hl : Lyapunov (I.drift t h))
    (hw : Passage.Swing (toPair (I.x t).g) (stereoPole true) θ
      (I.drift t h .outer θ).tail N)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ p in 𝓝 ((0:ℝ), opening), 0 < p.1 → Gap p.2.1 2 →
      let b := I.r (I.input h (t, r, p.1, p.2))
      let μ := p.1 * r
      TwinPeaks (toPair b.g) μ (planned p.2.1 (I.κ t) μ)
        (southern p.2.2 (I.κ t) μ) True N := by
  refine eventually_of_follows fun p hp => Ev.imp_iff.mpr fun pos => Ev.imp_iff.mpr fun gap => ?_
  obtain ⟨step, ok⟩ := I.behavior cv_const cv_const hp.fst_nhds hp.snd_nhds
    (Ev.all hr) pos gap (Submodule.smul_mem _ _ hh) (by rw [map_smul, ho])
  -- As η→0 with fixed r, at scale μ we retain the special response:
  -- even a large multiple of the radial variation doesn't affect it.
  have rescaled := step.mul hr
  rw [← map_smul] at rescaled
  have vel : I.drift t (r⁻¹ • (I.radial t + r • h)) = I.drift t h := by
    rw [map_smul, map_add, I.drift_zero, zero_add, map_smul, inv_smul_smul₀ hr.ne']
  rw [← vel] at hl hw
  exact (I.studio t).seam rescaled hl hw (ok.mono fun h => h.2.2)

/-- A continuous family of successful stationary prescriptions.
The seam is the distinguished sphere parameter `t`; the number of
escape-test patches is `N`. Parameter s near opening records desired
marks per unit amplitude μ; see `tune`. Each sphere y gets a radius
below which amplitudes work; this freedom will let us separately tune
the schedule (e.g. plateau fraction) and the amplitudes in `Station`. -/
public theorem perform :
    ∃ (t : ℝ) (N : ℕ) (δ : ℝ) (R : ℝ → ℝ)
      (F : ℝ × ℝ × Score → Input n),
      0 < δ ∧ Continuous R ∧ (∀ y, 0 < R y) ∧
      (∀ y μ, μ ∈ Ioo 0 (R y) →
       ∀ s, dist s opening < δ → Gap s.1 2 →
       ContinuousAt F (y, μ, s) ∧ Warm I.r (F (y, μ, s)) ∧
         Dialed (I.r (F (y, μ, s))).frame (I.κ y) μ
           (planned s.1 (I.κ y) μ) (southern s.2 (I.κ y) μ) (y=t) N) := by
  obtain ⟨t, h, N, θ, hh, ho, hl, hw⟩ := I.special
  obtain ⟨r, cr, rpos, hr⟩ := I.base_radius h N
  obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.mp
    (I.seam_radius hh ho hl hw (rpos t))
  let build (p : ℝ × ℝ × Score) := (p.1, r p.1, p.2.1 / r p.1, p.2.2)
  have hc : Continuous build := by
    unfold build
    fun_prop (disch := exact fun x => (rpos _).ne')
  refine ⟨t, N, min 1 ε, fun y => min (r y) ε * r y, I.input h ∘ build,
    lt_min one_pos hε, (cr.min continuous_const).mul cr,
    fun y => mul_pos (lt_min (rpos y) hε) (rpos y), ?_⟩
  intro y μ hμ s hdist gap
  let η := μ / r y
  have small : η < min (r y) ε := (div_lt_iff₀ (rpos y)).mpr hμ.2
  have pos : 0 < η := div_pos hμ.1 (rpos y)
  have eqn : η * r y = μ := div_mul_cancel₀ _ (rpos y).ne'
  obtain ⟨cont, warm, dial⟩ := hr y η ⟨pos, (lt_min_iff.mp small).1.le⟩
    s (lt_min_iff.mp hdist).1.le gap
  rw [eqn] at dial
  refine ⟨cont.comp (f := build) hc.continuousAt, warm, dial.crest,
    dial.bright, dial.raised, ?_⟩
  by_cases eq : y = t
  · subst y
    have near : dist (η, s) (0, opening) < ε := by
      rw [Prod.dist_eq]
      simpa [abs_of_pos pos] using
        And.intro (lt_min_iff.mp small).2 (lt_min_iff.mp hdist).2
    have success := hs near pos gap
    dsimp only at success
    rw [eqn] at success
    rw [eq_self]
    exact success
  · rw [eq_false eq]
    exact dial.poles

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Instrument
