module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersClean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.LayersSeries
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI

/-!
# Exterior source layers

Extraction and bounds for the PRS III.E outer equations. We prove the needed properties at
each power (`Exposure` for general histories, `Sharp` for histories
which have cancelled lower orders appropriately), including the
price when evaluating at actual wavelength scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.JGrow

open Cyl Ultra Stab.Laser Stab.Laser.GlobalK WJ EAlg
open Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed
open scoped ContDiff Topology

sb_fix_matrix

local notation "X4" => V 4
local notation "Cd" => ContDiffAt ℝ ∞

/-!
## Price of the oscillations

Everything here is local at a chamber point. The oscillations have two prices:
ordinary, and an improved decay price when the point is reached along a lane.
`PulseLayers` handles both at once (while keeping the separate weight for
twisted coefficients).

We will cancel the mean coefficients exactly throughout the exterior,
oscillatory coefficients on young lanes, and rely on decay elsewhere.
`PulseLayers.eval` is the key actual error estimate in the tails.
-/

section Oscillation

variable {X E F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Oscillations can be charged an additional decay factor d. We capture
them by subtracting a frozen value at angle zero (not forming Fourier
coefficients until we read off layers). -/
structure PulseLayers (σ : Scale) (y : Hy X) (wt d : Hy ℝ)
    (n : ℕ) (f : Hy (ℝ → X × ℝ → E)) : Prop where
  layers : Layers σ y wt n f
  swing : Layers σ y (wt * d) n (fun b z => f b z - f b (z.1, 0))

variable {σ : Scale} {y : Hy X} {wt d : Hy ℝ} {m n : ℕ}
  {f g : Hy (ℝ → X × ℝ → E)}

namespace PulseLayers

lemma mono (hf : PulseLayers σ y wt d m f) (hn : n ≤ m) :
    PulseLayers σ y wt d n f :=
  ⟨hf.layers.mono hn, hf.swing.mono hn⟩

lemma congr (hf : PulseLayers σ y wt d n f)
    (he : Ev (∀ᶠ x in 𝓝 y, ∀ θ b, f b (x, θ) = g b (x, θ))) :
    PulseLayers σ y wt d n g :=
  ⟨hf.layers.congr he, hf.swing.congr (he.mono fun h => h.mono fun _ h θ b =>
    congrArg₂ _ (h θ b) (h 0 b))⟩

lemma slow {p : Hy (ℝ → X → E)}
    (hp : Layers σ y wt n (fun b z => p b z.1)) :
    PulseLayers σ y wt d n (fun b z => p b z.1) :=
  ⟨hp, by simp only [sub_self]; exact .zero⟩

lemma zero : PulseLayers σ y wt d n (fun _ _ => (0 : E)) :=
  slow (p := fun _ _ => 0) .zero

lemma gust (hf : Layers σ y wt n f) (hd : Layers σ y (wt * d) n f) :
    PulseLayers σ y wt d n f :=
  ⟨hf, hd.sub (hd.freeze 0)⟩

lemma add (hf : PulseLayers σ y wt d n f) (hg : PulseLayers σ y wt d n g) :
    PulseLayers σ y wt d n (fun b z => f b z + g b z) :=
  ⟨hf.layers.add hg.layers, by simp only [add_sub_add_comm]; exact hf.swing.add hg.swing⟩

lemma neg (hf : PulseLayers σ y wt d n f) :
    PulseLayers σ y wt d n (fun b z => -f b z) :=
  ⟨hf.layers.neg, by simpa only [neg_sub, neg_sub_neg] using hf.swing.neg⟩

lemma sub (hf : PulseLayers σ y wt d n f) (hg : PulseLayers σ y wt d n g) :
    PulseLayers σ y wt d n (fun b z => f b z - g b z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma pair {q : Hy (ℝ → X × ℝ → F)}
    (hf : PulseLayers σ y wt d n f) (hq : PulseLayers σ y wt d n q) :
    PulseLayers σ y wt d n (fun b z => (f b z, q b z)) :=
  ⟨hf.layers.prodMk hq.layers, hf.swing.prodMk hq.swing⟩

lemma clm_apply {p : Hy (ℝ → X × ℝ → E →L[ℝ] F)}
    (hp : PulseLayers σ y 1 d 0 p) (hf : PulseLayers σ y wt d n f) :
    PulseLayers σ y wt d n (fun b z => p b z (f b z)) where
  layers := by simpa only [zero_add, one_mul] using hp.layers.clm_apply hf.layers
  swing := by
    have h := hp.swing.clm_apply hf.layers
    simp only [one_mul, zero_add, sub_apply] at h
    have e : (d * wt : Hy ℝ) = (wt * d : Hy ℝ) := by funext; exact mul_comm ..
    rw [e] at h
    have g := (hp.layers.freeze 0).clm_apply hf.swing
    simp only [one_mul, zero_add, map_sub] at g
    simpa only [sub_add_sub_cancel] using h.add g

variable [CompleteSpace F]

lemma post {z₀ : Hy (X → E)} {p : Hy (E → F)}
    (hf : PulseLayers σ y 1 d 0 f)
    (hs : Stem σ y z₀ f) (hp : LayerHalo σ (z₀ y) 1 p) :
    PulseLayers σ y 1 d 0 (fun b z => p (f b z)) :=
  ⟨hs.post hp, hs.comp_sub (hs.freeze 0) prox_refl hp hf.swing⟩

end PulseLayers

variable [FiniteDimensional ℝ E]

/-! ### Angle averages -/

lemma mean_samples {g : ℝ → E} (ht : Trig m g) :
    circleMean g = ∑ i : Trig.Index m, circleMean (Trig.wt i) • g (Trig.node i) := by
  have h := circleMean_sum (s := Finset.univ)
    (h := fun i : Trig.Index m => fun θ => Trig.wt i θ • g (Trig.node i))
    (fun i _ => (Trig.trig_wt i).continuous.smul continuous_const)
  simpa only [ht.reconstruct, circleMean_smul_const] using h

omit [FiniteDimensional ℝ E] in
lemma slice_sj {b : Budget} {p : Hy (X × ℝ → E)} {θ : Hy ℝ}
    (h : SmoothJetAt b wt p (y, θ)) :
    SmoothJetAt b wt (fun x => p (x, θ)) y :=
  h.comp_centered (f := fun x => (x, θ)) ((sj_offset _).prodMk
    (by simp only [sub_self]; exact .zero))

lemma Flake.mean (hf : Flake σ y wt f) {l : Hy ℝ} (hl : l ≲[σ.sub] 1) :
    SmoothJetAt σ.sub wt (fun x => circleMean (fun θ => f l (x, θ))) y := by
  obtain ⟨j, hj⟩ := hf.trig
  have h (i : Trig.Index j) :
      SmoothJetAt σ.sub wt (fun x => circleMean (Trig.wt i) • f l (x, Trig.node i)) y := by
    jgrow [slice_sj (hf.sj hl (Trig.node i))]
  exact (JAt.sum (f := fun i x => circleMean (Trig.wt i) • f l (x, Trig.node i))
    (t := Finset.univ) (fun i _ => h i)).congr (hj.mono fun he =>
      he.mono fun _ ht => mean_samples (ht l))

/-- The oscillatory part of a coefficient has the additional decay. -/
lemma PulseLayers.oscillation (hf : PulseLayers σ y wt d m f)
    (k : ℕ) {l : Hy ℝ} (hl : l ≲[σ.sub] 1) (θ : Hy ℝ) :
    SmoothJetAt σ.sub (wt * d)
      (fun z => cf k (fun b => f b z) l -
        circleMean (fun θ => cf k (fun b => f b (z.1, θ)) l)) (y, θ) := by
  obtain ⟨j, hj⟩ := (hf.layers.flake k).trig
  have h := hf.swing.flake k
  simp only [cf_sub] at h
  refine ((h.sj hl θ).sub ((h.mean hl).comp_centered (f := Prod.fst)
    (sj_offset (y, θ)).fst)).congr ?_
  filter_upwards [hj] with i hj
  filter_upwards [continuousAt_fst.eventually hj] with z hz
  rw [circleMean_sub (hz l).continuous continuous_const, circleMean_const,
    sub_sub_sub_cancel_right]

/-- Evaluate in the tails at the actual carrier. Only the mean
coefficients through the order in question need vanish. -/
lemma PulseLayers.eval (hf : PulseLayers σ y wt d m f) {k : ℕ}
    (hd : d ≲[σ.sub] σ.a ^ k)
    (hm : ∀ i < k, Ev (∀ᶠ x in 𝓝 y, ∀ l,
      circleMean (fun θ => cf i (fun b => f b (x, θ)) l) = 0))
    (θ : Hy ℝ) :
    SmoothJetAt σ.sub (wt * σ.a ^ k) (f σ.a) (y, θ) := by
  have h : SmoothJetAt σ.sub (wt * σ.a ^ k)
      (fun z => ∑ i ∈ Finset.range k, σ.a ^ i • cf i (fun b => f b z) (Real.log σ.a)) (y, θ) := by
    refine .sum (f := fun i z => σ.a ^ i • cf i (fun b => f b z) (Real.log σ.a)) fun i hi => ?_
    have g : SmoothJetAt σ.sub (wt * d)
        (fun z => cf i (fun b => f b z) (Real.log σ.a)) (y, θ) :=
      (hf.oscillation i (costLog _) θ).congr ((hm i (Finset.mem_range.mp hi)).mono fun h =>
        (continuousAt_fst.eventually h).mono fun _ e => (sub_eq_self.mpr (e _)).symm)
    have ha : σ.a ^ i ≲[σ.sub] 1 := by
      have ha : σ.a ≲[σ.sub] 1 := by ugrow [σ.a_sub]
      simpa using ha.pow i
    jgrow [g, ha, hd]
  simpa only [sub_add_cancel] using ((hf.layers.rem k).eval θ).add h

end Oscillation

/-!
## Chamber layers of the deleted residual

Near an exterior chamber point the modulated-wave operator takes
slow-field, phase and amplitude jets. For histories of finite order,
all these arguments have layers; the swings can be priced additionally
at any fading rate valid along an incoming ray. Smooth substitution
gives layers for the deleted wave residual and the phase residual.
Finally, we check that coefficients are chart-independent.
-/

section Pull

variable {w : Theater} {r : Ask}
  {c : Hy Bool} {y : Hy X4}
  {m n : ℕ} {u : Hist (Duo Film)} {d : Hy ℝ}

structure FramePt (w : Theater) (c : Hy Bool) (y : Hy X4) : Prop where
  op : Ev (IsOpen w.site.exterior)
  ext : Ev (w.site.exterior ⊆ Cyl.X)
  radius : Ev (rad (sp y) ≤ 0.139)
  mem : Ev (putAt c y ∈ w.site.exterior)

lemma FramePt.radius' (h : FramePt w c y) : Ev (rad (sp y) ≤ 0.14) :=
  h.radius.mono fun hy => hy.trans (by norm_num)

lemma FramePt.near (h : FramePt w c y) :
    Ev (∀ᶠ y' in 𝓝 y, putAt c y' ∈ w.site.exterior) :=
  (h.op.and h.mem).mono fun ⟨ho, hx⟩ =>
    (contDiff_putAt _).continuous.continuousAt.eventually (ho.eventually_mem hx)

/-- Any lane reaching a point gives such a rate d. -/
def FadingPrice (w : Theater) (x : Hy X4) (d : Hy ℝ) : Prop :=
  ∀ (r : Ask) (v : Hy (Duo WaveFn)), Roll w r v →
    ∀ (i : Bool) (θ : Hy ℝ),
      CJfast w.scale.sub (w.site.weight r.z x * d) (v i) x θ

lemma FadingPrice.unit {x : Hy X4} (hx : Ev (x ∈ w.site.exterior)) :
    FadingPrice w x 1 := by
  intro r v hv i θ
  simpa only [mul_one] using hv.jets i x θ hx

lemma FadingPrice.lane {b : Bool} {i : Hy UnitID}
    (h : Ev (putAt b y ∈ w.site.exterior ∧ ∃ l, w.site.way.On b i l y)) :
    FadingPrice w (putAt b y) (fading (i.age (y 0))) :=
  fun _ _ hv e θ => hv.decay e b i y θ h

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {scale : Scale} {A : Hy ℝ}

lemma Layers.monomial_static {a : Hy (X4 → E)} {k : ℕ} {p : ℝ → ℝ}
    (hp : P1 k p) (ha : SmoothJetAt scale.sub A a y) :
    Layers scale y A n (fun b z => b ^ n • p (Real.log b) • a z.1) :=
  .monomial hp ⟨0, .of_forall (.of_forall fun x => .const (a x))⟩
    (fun θ => ha.comp_centered (f := Prod.fst) (sj_offset (y, θ)).fst)

lemma PulseLayers.monomial_static {a : Hy (X4 → E)} {k : ℕ} {p : ℝ → ℝ}
    (hp : P1 k p) (ha : SmoothJetAt scale.sub A a y) :
    PulseLayers scale y A d n (fun b z => b ^ n • p (Real.log b) • a z.1) :=
  slow (p := fun b x => b ^ n • p (Real.log b) • a x) (.monomial_static hp ha)

variable [FieldAPI]
lemma FramePt.jets (h : FramePt w c y) {f : Hy (Duo (X4 → E))}
    (hf : Slow w r f) (i : Bool) :
    SmoothJetAt w.scale.sub (w.site.weight r.z (putAt c y)) (f i ∘ putAt c) y :=
  (cj_put h.radius').mp (hf.jets i _ h.mem)

lemma FramePt.wide (h : FramePt w c y) {f : Hy (Duo (X4 → E))}
    (hf : Wide w r f) (i : Bool) :
    SmoothJetAt w.scale.sub (w.site.weight r.z (putAt c y)) (f i ∘ putAt c) y :=
  (cj_put h.radius').mp (hf.jets i _ ((h.ext.and h.mem).mono fun ⟨he, hx⟩ => he hx))

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {A : Hy ℝ}

private lemma sj_D {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : Hy F} {f : Hy (F → E)} (hf : SmoothJetAt b A f z) (v : F) :
    SmoothJetAt b A (fun z => fderiv ℝ f z v) z := by
  jgrow [hf.fderiv]

lemma sj_j2 {f : Hy (X4 → E)} (hf : SmoothJetAt b A f y) :
    SmoothJetAt b A (j2 f) y := by
  unfold j2 j1 grad hess pd
  exact .prodMk (.prodMk hf (.pi fun i => sj_D hf _))
    (.pi fun i => .pi fun j => sj_D (sj_D hf _) _)

lemma sj_jCov {f : Hy (X4 → ℝ)} (hf : SmoothJetAt b A f y) :
    SmoothJetAt b A (jCov f) y :=
  (sj_j2 hf).fst.snd.prodMk (sj_j2 hf).snd

lemma sj_jFast {z : Hy (X4 × ℝ)} {f : Hy (X4 × ℝ → E)}
    (hf : SmoothJetAt b A f z) :
    SmoothJetAt b A (jFast f) z := by
  unfold jFast dTheta dSpace
  exact .prodMk (.prodMk (.prodMk hf (.pi fun i => sj_D hf _))
    (.pi fun i => .pi fun j => sj_D (sj_D hf _) _))
    (.prodMk (.prodMk (sj_D hf _) (.pi fun i => sj_D (sj_D hf _) _))
      (sj_D (sj_D hf _) _))

lemma trig_jFast {x : X4} {f : X4 × ℝ → E}
    (ht : ∀ᶠ y in 𝓝 x, Trig m (fun θ => f (y, θ)))
    (hd : ∀ᶠ y in 𝓝 x, ∀ θ, Cd f (y, θ)) :
    Trig m (fun θ => jFast f (x, θ)) := by
  have h (v) : ∀ᶠ y in 𝓝 x, Trig m (fun θ => fderiv ℝ f (y, θ) v) := by
    filter_upwards [ht.eventually_nhds, hd] with y ht hd
    exact (trig_fderiv ht (fun θ => (hd θ).differentiableAt (by simp))).clm
      (ContinuousLinearMap.apply ℝ _ v)
  have d (v w) : Trig m (fun θ =>
      fderiv ℝ (fun z => fderiv ℝ f z v) (x, θ) w) := by
    refine (trig_fderiv (h v) ?_).clm (ContinuousLinearMap.apply ℝ _ w)
    exact fun θ => ((hd.self_of_nhds θ).fderiv_right (m := ∞) (by simp)
      |>.clm_apply contDiffAt_const).differentiableAt (by simp)
  unfold jFast dTheta dSpace
  exact .prodMk
    (.prodMk (.prodMk ht.self_of_nhds (.pi fun i => (h _).self_of_nhds))
      (.pi fun i => .pi fun j => d ..))
    (.prodMk (.prodMk (h _).self_of_nhds (.pi fun i => d ..)) (d ..))

end

section

variable [FieldAPI]

lemma Wave.chart_pulse {v : Hy (Duo WaveFn)} {k : ℕ} {p : ℝ → ℝ}
    (hv : Wave w r n v) (h : FramePt w c y)
    (hd : FadingPrice w (putAt c y) d) (hp : P1 k p) (i : Bool) :
    PulseLayers w.scale y (w.site.weight r.z (putAt c y)) d n
      (fun b z => b ^ n • p (Real.log b) • jFast (fun z => v i (putAt c z.1, z.2)) z) := by
  obtain ⟨m, ht⟩ := hv.music
  have t : Ev (∀ᶠ y' in 𝓝 y, Trig m (fun θ =>
      jFast (fun z => v i (putAt c z.1, z.2)) (y', θ))) := by
    filter_upwards [h.near, ht, hv.sm] with _ hn ht hs
    filter_upwards [hn.eventually_nhds] with x hx
    refine trig_jFast (hx.mono fun y hy => (ht _ hy i).trig) ?_
    filter_upwards [hx] with y hy θ
    have f : ContDiffAt ℝ ∞ (fun z => (putAt c z.1, z.2)) (y, θ) :=
      ((contDiff_putAt c).contDiffAt.fun_comp _ contDiffAt_fst).prodMk contDiffAt_snd
    exact (hs _ hy (putAt_ne c y) i θ).fun_comp (y, θ) f
  refine .gust (.monomial hp ⟨_, t⟩ (fun θ => sj_jFast ?_))
    (.monomial hp ⟨_, t⟩ (fun θ => sj_jFast ?_))
  · exact (cjfast_put h.radius').mp (hv.jets i _ θ h.mem)
  · exact (cjfast_put h.radius').mp (hd _ _ hv.toRoll i θ)

variable [Bank.SafeAPI]

lemma Row.chart_pulse {u : Hy (Duo Film)} {k : ℕ} {p : ℝ → ℝ}
    (hu : Row w r n u) (h : FramePt w c y)
    (hd : FadingPrice w (putAt c y) d) (hp : P1 k p) (i : Bool) :
    PulseLayers w.scale y (w.site.weight r.z (putAt c y)) d n
      (fun b z => b ^ n • p (Real.log b) • (u i).dargs c z) := by
  have dg := sj_j2 (h.jets hu.g i)
  have dp := sj_jCov (h.jets hu.p.toSound i)
  have ds := Bank.dp_jets w.level_le_sub h.radius
    (h.wide hu.β.toWide i) (τ := -(u i).j) (h.wide hu.j.toWide i).neg
  simp only [Film.dargs, Bank.dargs, Prod.smul_mk, smul_zero]
  exact .pair (.pair .zero (.pair (.monomial_static hp ds) (.monomial_static hp dg)))
    (.pair (.monomial_static hp dp) (hu.v.chart_pulse h hd hp i))

variable [Bank.API]

lemma Shift.chart_pulse (hu : Shift w r n (@u)) (h : FramePt w c y)
    (hd : FadingPrice w (putAt c y) d) (i : Bool) :
    PulseLayers w.scale y (w.site.weight r.z (putAt c y)) d n
      (fun b => (u b i).dargs c) := by
  induction hu with
  | zero =>
    exact PulseLayers.zero.congr
      (.of_forall (.of_forall fun x θ b => (Film.dargs_zero ..).symm))
  | mono lm hp u =>
    refine ((u.chart_pulse h hd hp i).mono lm).congr ?_
    filter_upwards [h.near, u.clean h.ext] with _ hn hu
    filter_upwards [hn] with y hy θ b
    simp only [Pi.smul_apply]
    rw [Film.dargs_smul (z := (y, θ)) ((hu i _ hy θ).smul _), Film.dargs_smul (z := (y, θ)) (hu i _ hy θ)]
  | add u v pu pv =>
    refine (pu.add pv).congr ?_
    filter_upwards [h.near, u.clean h.ext, v.clean h.ext] with _ hn hu hv
    filter_upwards [hn] with y hy θ b
    exact (Film.dargs_add (z := (y, θ)) (hu b i _ hy θ) (hv b i _ hy θ)).symm
  | congr _ e p =>
    exact p.congr (e.mono fun e => .of_forall fun _ _ _ => by simp only [e])

lemma Shift.dargs_layers (hu : Shift w r n u) (hop : Ev (IsOpen w.site.exterior))
    (hX : Ev (w.site.exterior ⊆ Cyl.X)) (i : Bool) (c : Hy Bool) (y : Hy (V 4))
    (hy : Ev (rad (sp y) ≤ 0.139)) (hx : Ev (putAt c y ∈ w.site.exterior)) :
    Layers w.scale y (w.site.weight r.z (putAt c y)) n (fun b => (u b i).dargs c) :=
  (hu.chart_pulse ⟨hop, hX, hy, hx⟩ (.unit hx) i).layers

end

/-! ### Layers of the residuals -/

/-- Ordinary geometry and regularity at all exterior points needed in extraction. -/
structure Backdrop (s : Site) : Prop where
  op : IsOpen s.exterior
  ext : s.exterior ⊆ Cyl.X
  dy_mem {x} : x ∈ s.exterior → dy s.ticks x ∈ s.exterior
  carrier_cd {x} : x ∈ s.exterior → Cd s.carrier x
  carrier_echo {x} : x ∈ s.exterior → s.carrier (dy s.ticks x) = s.carrier x

/-- Hypotheses for layer extraction. -/
structure Exposure (w : Theater) (r : Ask) (bg : Hist Film) (u : Hist (Duo Film)) : Prop where
  active : Shift w r 1 u
  back : Shift w .run 1 (fun b _ => bg b)
  force : Wide w r r.f
  post {q : Hy ℂ} (hq : ‖q‖ ≲[w.scale.sub] 1) : Tape w r (plug w r q)
  backdrop : Ev (Backdrop w.site)
  carrier {x : Hy X4} (hx : Ev (x ∈ w.site.exterior)) :
    CJ w.scale.sub 1 w.site.carrier x
  safe : Bank.Safe w.site.mint w.site.ticks

variable {bg : Hist Film}

lemma Exposure.frame (e : Exposure w r bg u)
    (hy : Ev (rad (sp y) ≤ 0.139)) (hx : Ev (putAt c y ∈ w.site.exterior)) :
    FramePt w c y :=
  ⟨e.backdrop.mono (·.op), e.backdrop.mono (·.ext), hy, hx⟩

def staticArgs (s : Site) (c : Bool) (y : X4) : DelArgs :=
  ((0, s.mint.par c y, 0), jCov (s.carrier ∘ putAt c) y, 0)

lemma weight_run_unit (w : Theater) (x : Hy X4) :
    (w.site.weight Ask.run.z x : Hy ℝ) = (1 : Hy ℝ) := by
  funext
  simp [Site.weight, Site.bias, Ask.z]

lemma PulseLayers.basic_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Scale} {wt : Hy ℝ} {p : Hy (X4 → E)}
    (hp : SmoothJetAt s.sub wt p y) :
    PulseLayers s y wt d n (fun b z => b ^ n • p z.1) := by
  simpa only [one_smul] using
    monomial_static (n := n) (d := d) (k := 0) (.const (1 : ℝ)) hp

lemma Film.args_sub_static [Bank.API] {s : Site} {u : Film} {c : Bool} {z : X4 × ℝ}
    (hp : Cd s.carrier (putAt c z.1)) (hu : u.Clean (putAt c z.1) z.2) (b : ℝ) :
    u.args s c b z - staticArgs s c z.1 = b ^ 4 • ((1, 0, 0), 0, 0) + u.dargs c z := by
  rw [show u.args s c b z =
      (0 : Film).args s c b z + u.dargs c z from by rw [← args_add hp (.zero ..) hu, zero_add]]
  rw [add_sub_right_comm, args_zero]
  simp only [staticArgs, Prod.mk_sub_mk, sub_zero, sub_self,
    Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rfl

lemma SlowRow.knob_bound {a : Hy (Duo Film)} (ha : SlowRow w r a) :
    ‖knob a‖ ≲[w.scale.sub] 1 :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (Complex.norm_le_abs_re_add_abs_im _))).trans
    ((ha.q false).abs.add (ha.q true).abs)

namespace Exposure
variable [FieldAPI]
variable (e : Exposure w r bg u) (h : FramePt w c y)
include e h

lemma post_layers {v : Hist (Duo Film)} (hv : Shift w r n (@v)) (i : Bool) :
    PulseLayers w.scale y (w.site.weight r.z (putAt c y)) d n
      (fun b z => plug w r (knob (v b)) i (putAt c z.1)) := by
  induction hv with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact PulseLayers.zero
  | mono hm hp hv =>
    simp only [map_smul, Pi.smul_apply]
    exact (PulseLayers.monomial_static hp (h.wide (e.post hv.knob_bound).toWide i)).mono hm
  | add _ _ x y =>
    simp only [Pi.add_apply, map_add]
    exact x.add y
  | congr _ ev x =>
    exact x.congr (ev.mono fun e => .of_forall fun _ _ _ => by simp only [e])

lemma static : SmoothJetAt w.scale.sub 1 (staticArgs w.site c) y :=
  .prodMk (.prodMk .zero (.prodMk
    ((e.safe.chamber c h.radius).par.mono_budget w.level_le_sub) .zero))
    (.prodMk (sj_jCov ((cj_put h.radius').mp (e.carrier h.mem))) .zero)

lemma halo :
    LayerHalo w.scale (staticArgs w.site c y) 1 Bank.qform.Del ∧
    LayerHalo w.scale (staticArgs w.site c y) 1 Bank.Eik := by
  have hs := (e.static h).snd.fst.val
  constructor
  · exact fun z hz => ((e.safe.chamber c h.radius).halo w.level_le_sub hs (fun b => w.scale.a_sub (b.trans hz))).1
  · exact fun z hz => ((e.safe.chamber c h.radius).halo w.level_le_sub hs (fun b => w.scale.a_sub (b.trans hz))).2

variable [Bank.SafeAPI] [Bank.API]

lemma residual (hd : FadingPrice w (putAt c y) d)
    {v : Hist (Duo Film)} (hv : Shift w .run 1 v) (i : Bool) :
    PulseLayers w.scale y 1 d 1
      (fun b z => (v b i).args w.site c b z - staticArgs w.site c z.1) := by
  have dv := hv.chart_pulse h hd i
  rw [weight_run_unit] at dv
  have f : SmoothJetAt w.scale.sub 1 (fun _ => (((1, 0, 0), 0, 0) : DelArgs)) y := .const (.const _)
  refine (((PulseLayers.basic_pow f).mono (by decide : 1 ≤ 4)).add dv).congr ?_
  filter_upwards [e.backdrop, h.near, hv.clean h.ext] with _ he hn hv
  filter_upwards [hn] with y hy θ b
  exact (Film.args_sub_static (z := (y, θ)) (he.carrier_cd hy) (hv b i _ hy θ) _).symm

lemma stem {v : Hist (Duo Film)} (hv : Shift w .run 1 v) (i : Bool) :
    Stem w.scale y (staticArgs w.site c) (fun b => (v b i).args w.site c b) :=
  ⟨e.static h, (e.residual h (.unit h.mem) hv i).layers⟩

lemma pulse (hd : FadingPrice w (putAt c y) d)
    {v : Hist (Duo Film)} (hv : Shift w .run 1 v) (i : Bool) :
    PulseLayers w.scale y 1 d 0 (fun b => (v b i).args w.site c b) := by
  simpa only [sub_add_cancel] using
    ((e.residual h hd hv i).mono (Nat.zero_le _)).add
      (PulseLayers.slow (p := fun _ => staticArgs w.site c) (.static (e.static h)))

lemma wave (hd : FadingPrice w (putAt c y) d) (i : Bool) :
    PulseLayers w.scale y (w.site.weight r.z (putAt c y)) d 0
      (fun b => (head w r).wave c b (bg b) (u b) i) := by
  cases r with
  | run =>
    rw [weight_run_unit]
    exact (e.pulse h hd e.active i).post (e.stem h e.active i) (e.halo h).1
  | reply =>
    have p := (e.pulse h hd e.back i).post (e.stem h e.back i) (e.halo h).1.deriv
    exact ((p.clm_apply (e.active.chart_pulse h hd i)).sub
      (((PulseLayers.basic_pow (h.wide e.force i)).mono (by decide : 1 ≤ 4)).add
        (e.post_layers h e.active i))).mono (Nat.zero_le 1)

lemma phase (i : Bool) :
    Layers w.scale y (w.site.weight r.z (putAt c y)) 0
      (fun b z => (head w r).phase c b (bg b) (u b) i z.1) := by
  cases r with
  | run =>
    rw [weight_run_unit]
    exact ((e.stem h e.active i).post (e.halo h).2).freeze 0
  | reply =>
    have p := (e.pulse h (.unit h.mem) e.back i).post
      (e.stem h e.back i) (e.halo h).2.deriv
    exact ((p.clm_apply (e.active.chart_pulse h (.unit h.mem) i)).layers.mono
      (Nat.zero_le 1)).freeze 0

end Exposure

/-! ### Merging

All further coefficient manipulations can be done on ordinary points,
given a few facts about a "shot" (head together with inputs).
-/

structure Shot extends Head where
  bg : ℝ → Film
  u : ℝ → Duo Film

def shot (w : Theater) (r : Ask) (bg : Hist Film) (u : Hist (Duo Film)) : Hy Shot :=
  ⟨head w r, bg, u⟩

/-- A cartesian exterior point with a chamber representation.
Strict bound so the property is open. -/
structure Look (s : Site) (c : Bool) (y : X4) : Prop where
  radius : rad (sp y) < 0.139
  mem : putAt c y ∈ s.exterior

lemma Look.near {s : Site} (hop : IsOpen s.exterior) {c : Bool} {y : X4} (h : Look s c y) :
    ∀ᶠ z in 𝓝 y, Look s c z :=
  (((continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds h.radius)).and ((contDiff_putAt c).continuous.continuousAt.eventually
      (hop.eventually_mem h.mem))).mono fun _ ⟨h, g⟩ => ⟨h, g⟩

lemma Exposure.of_look (e : Exposure w r bg u) (hy : Ev (Look w.site c y)) :
    FramePt w c y :=
  e.frame (hy.mono fun h => h.radius.le) (hy.mono fun h => h.mem)

lemma Backdrop.center {s : Site} (hs : Backdrop s) {x : X4} (hx : x ∈ s.exterior) :
    Look s (chart x) (getAt (chart x) x) ∧ putAt (chart x) (getAt (chart x) x) = x := by
  have e := chart_put (hs.ext hx)
  exact ⟨⟨(chart_radius (hs.ext hx)).trans_lt (by norm_num), by rwa [e]⟩, e⟩

structure Cold (s : Site) (u : ℝ → Film) : Prop where
  clean {x} (hx : x ∈ s.exterior) (θ b : ℝ) : (u b).Clean x θ
  g (x) : Tendsto (fun b => (u b).g x) (𝓝[≠] 0) (𝓝 0)
  v (x) : Tendsto (fun b => (u b).v x) (𝓝[≠] 0) (𝓝 0)

private lemma Shift.tendsto_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : Shift w r 1 (@u)) :
    Ev (∀ (i : Bool) (L : Film →ₗ[ℝ] E), Tendsto (fun b => L (u b i)) (𝓝[≠] 0) (𝓝 0)) := by
  induction hu with
  | zero =>
    filter_upwards with _ i L
    simp only [Pi.zero_apply, map_zero]
    exact tendsto_const_nhds
  | mono hm hp _ =>
    filter_upwards with _ i L
    simp only [Pi.smul_apply, map_smul]
    exact ((Trace.monomial _ (hp.smul_const _)).weak.mono hm).tendsto
  | add _ _ x y =>
    filter_upwards [x, y] with _ hx hy i L
    simpa only [Pi.add_apply, map_add, add_zero] using (hx i L).add (hy i L)
  | congr _ e x =>
    filter_upwards [x, e] with _ hx e
    simpa only [← e] using hx

lemma Shift.cold (hu : Shift w r 1 u) (hX : Ev (w.site.exterior ⊆ Cyl.X)) :
    Ev (∀ i, Cold w.site (fun b => u b i)) := by
  filter_upwards [hu.clean hX, hu.tendsto_map (E := Ten ℝ)] with _ hc ht i
  exact ⟨fun hx θ b => hc b i _ hx θ,
    fun x => ht i ((LinearMap.proj x).comp Film.g),
    fun x => ht i ((LinearMap.proj x).comp Film.v)⟩

lemma Cold.aired [Bank.API] {s : Site} {u : ℝ → Film} (hu : Cold s u)
    {c : Bool} {y : X4} (hy : s.mint.Here c y) (θ : ℝ) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), s.mint.Open c (b ^ 4) (u b).g (u b).v y θ := by
  have h := Bank.isOpen_sound.eventually_mem
    (x := (s.mint.par c y, 0)) hy.laws.sound
  have t := (hu.g (putAt c y)).add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 4
    |>.smul (hu.v (putAt c y, θ)))
  rw [smul_zero, add_zero] at t
  exact ((tendsto_const_nhds.prodMk_nhds (hu.g (putAt c y))).eventually h).and
    ((tendsto_const_nhds.prodMk_nhds t).eventually h)

lemma Film.Clean.regular {u : Film} {x : X4} {θ : ℝ} (hu : u.Clean x θ) :
    Bank.Regular u.g u.p u.v u.β x θ :=
  ⟨hu.g, hu.p, hu.v, hu.β⟩

lemma Film.Clean.regular_add {u : Film} {x : X4} {θ : ℝ} (hu : u.Clean x θ)
    {p : PhaseFn} (hp : Cd p x) :
    Bank.Regular u.g (p + u.p) u.v u.β x θ :=
  ⟨hu.g, hp.add hu.p, hu.v, hu.β⟩

namespace Shot

variable (q : Shot)

def W (c : Bool) (i : Bool) (b : ℝ) : WaveFn :=
  q.wave c b (q.bg b) (q.u b) i

def P (c : Bool) (i : Bool) (b : ℝ) : PhaseFn :=
  q.phase c b (q.bg b) (q.u b) i

def wc (n : ℕ) : ℝ → Duo WaveFn := q.waveCf n q.bg q.u
def pc (n : ℕ) : ℝ → Duo PhaseFn := q.phaseCf n q.bg q.u
def src (n : ℕ) : ℝ → Duo View := q.source n q.bg q.u

structure Fine : Prop extends Backdrop q.site where
  domain : q.site.mint.Domain
  back : Cold q.site q.bg
  active (i) : Cold q.site (fun b => q.u b i)

lemma dEik_inert {x x' v v' : DelArgs} (ex : x.1 = x'.1) (ep : x.2.1 = x'.2.1)
    (ev : v.1 = v'.1) (ed : v.2.1 = v'.2.1) :
    Bank.dEik x v = Bank.dEik x' v' := by
  have e : (fun z => Bank.Eik (x+z)) = (fun z => Bank.Eik (x'+z)) := by
    funext z
    simp only [Bank.Eik, Prod.fst_add, Prod.snd_add, ex, ep]
  have f : fderiv ℝ Bank.Eik x = fderiv ℝ Bank.Eik x' := by
    simpa only [fderiv_comp_add_left, add_zero] using congrArg (fun g => fderiv ℝ g 0) e
  rw [Bank.dEik, Bank.dEik, f]
  by_cases h : DifferentiableAt ℝ Bank.Eik x'
  · have l := (Varies.line x' v).map h
    have r := (Varies.line x' v').map h
    exact l.unique (r.congr (.of_forall fun s => by
      simp only [Bank.Eik, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, ev, ed]))
  · simp only [fderiv_zero_of_not_differentiableAt h, zero_apply]

lemma P_eq (c i : Bool) (b : ℝ) (y : X4) (θ : ℝ) :
    q.P c i b y = if q.linear then Bank.dEik ((q.bg b).args q.site c b (y, θ))
      ((q.u b i).dargs c (y, θ)) else Bank.Eik ((q.u b i).args q.site c b (y, θ)) := by
  rw [P, Head.phase]
  split
  · exact dEik_inert rfl rfl rfl rfl
  · rfl

namespace Fine

variable {q} (h : q.Fine) {c c' : Bool} {y y' : X4} (hy : Look q.site c y)
include h hy

lemma here : q.site.mint.Here c y := ⟨h.domain, hy.radius.le⟩

variable [Bank.API]

lemma merge (hy' : Look q.site c' y') (he : putAt c y = putAt c' y') (i : Bool) (θ : ℝ) :
    ∀ᶠ b in 𝓝[≠] (0 : ℝ), q.W c i b (y, θ) = q.W c' i b (y', θ) ∧ q.P c i b y = q.P c' i b y' := by
  have g := (h.here hy).merge (h.here hy') he
  have hc := h.carrier_cd hy.mem
  have a := h.active i
  filter_upwards [h.back.aired (h.here hy) θ, h.back.aired (h.here hy') θ,
    a.aired (h.here hy) θ, a.aired (h.here hy') θ] with b s t s' t'
  rw [q.P_eq _ _ _ _ θ, q.P_eq _ _ _ _ θ, W, W, Head.wave, Head.wave]
  split
  · have e := g.dmodulated ((h.back.clean hy.mem θ b).regular_add hc) s t
      (a.clean hy.mem θ b).regular (-(q.bg b).j) (-(q.u b i).j)
    exact ⟨congrArg₂ _ e.1 (congrArg _ he), e.2⟩
  · exact g.modulated ((a.clean hy.mem θ b).regular_add hc) s' t' _

lemma wc_eq (i : Bool) (l θ : ℝ) :
    q.wc n l i (putAt c y, θ) = cf n (fun b => q.W c i b (y, θ)) l :=
  have ⟨ht, e⟩ := h.center hy.mem
  congrFun (cf_congr n ((h.merge ht hy e i θ).mono fun _ h => h.1)) l

lemma pc_eq (i : Bool) (l : ℝ) :
    q.pc n l i (putAt c y) = cf n (fun b => q.P c i b y) l :=
  have ⟨ht, e⟩ := h.center hy.mem
  congrFun (cf_congr n ((h.merge ht hy e i 0).mono fun _ h => h.2)) l

end Fine
end Shot

lemma Exposure.fine (e : Exposure w r bg u) :
    Ev ((shot w r bg u).Fine) := by
  have x := e.backdrop.mono (·.ext)
  filter_upwards [e.backdrop, e.back.cold x, e.active.cold x, e.safe.domain] with _ h b a d
  exact ⟨h, d, b false, a⟩

end Pull

/-!
## Symmetries and support

* twist (inputs at dilation are rotated by a complex multiplier),
* shape (pinned problem),
* sign of the auxiliary parameter and half-turn on the fast circle,
* confinement of oscillations to the beam.

The first three pass to the sources by pointwise identities on coefficients.
Confinement is also germinal, by locality. All this can be checked at ordinary
points under simple hypotheses on the shot.
-/

section Pattern

open scoped Real

variable {w : Theater} {r : Ask} {n : ℕ} {u : Hist (Duo Film)} {bg : Hist Film}

namespace Shot

variable (q : Shot)

/-- Slow target in the linear problem. -/
def target (b : ℝ) : Duo Fabric := b^4 • q.force + q.post (knob (q.u b))

structure Stamp (z : ℂ) (c : Cue) : Prop extends q.Fine where
  pixel_input (b θ) : Pattern q.site z c (fun i x => pixel x θ (q.u b i))
  pixel_half (b) (x) (hx : x ∈ q.site.exterior) (i) (θ) :
    pixel x (θ+π) (q.u b i) = pixel x θ (q.u (-b) i)
  bg_echo (b) (x) (hx : x ∈ q.site.exterior) (θ) :
    pixel (dy q.site.ticks x) θ (q.bg b) = pixel x θ (q.bg b)
  bg_half (b) (x) (hx : x ∈ q.site.exterior) (θ) :
    pixel x (θ+π) (q.bg b) = pixel x θ (q.bg (-b))
  slow (b) : Pattern q.site z c (q.target b)
  slow_half (b) : q.target (-b) = q.target b
  nonlinear : ¬q.linear → z = 1 ∧ c.shape = Set.univ
  echo : q.site.mint.Echo q.site.ticks

def Hush (x : X4) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ b i θ, (q.u b i).v (y, θ) = 0 ∧ (q.bg b).v (y, θ) = 0

end Shot

namespace Exposure

variable (e : Exposure w r bg u)
include e

lemma columns :
    Ev (∀ a : ℂ, Pattern w.site r.z r.cue (plug w r a) ∧
      ∀ x ∈ w.settle.reserve r.pin, ∀ i, plug w r a i x = 0) := by
  have p := e.post (q := 1) (.const _)
  have q := e.post (q := Complex.I) (.const _)
  have hx := e.backdrop.mono (·.ext)
  filter_upwards [p.pattern hx, q.pattern hx, p.quiet, q.quiet]
    with _ p q hp hq a
  rw [← (show a.re • (1:ℂ) + a.im • Complex.I = a by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]),
    map_add, map_smul, map_smul]
  refine ⟨(p.smul _).add (q.smul _), fun x hx i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, hp x hx, hq x hx, smul_zero, add_zero]

lemma stamp : Ev ((shot w r bg u).Stamp r.z r.cue) := by
  have h := e.backdrop.mono (·.ext)
  filter_upwards [e.fine, e.active.pattern h, e.active.pixel_half,
    e.back.pattern h, e.back.pixel_half, e.active.knob_even, e.columns,
    e.force.pattern h, e.safe.echo] with _ fine p ph g gh k c f t
  refine ⟨fine, p, ph, ?_, fun b x hx => gh b x hx false,
    fun b => (f.smul _).add (c _).1, ?_, ?_, t⟩
  · exact fun b x hx θ => ((g b θ).twist x hx false).trans (Spin.unit _ _)
  · intro b
    change _ + plug w r (knob (u (-b))) = _
    rw [k b, show (-b)^4 = b^4 by ring]
    rfl
  · cases r
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun h => (h rfl).elim

lemma hush {d : ℝ} (hd : 0 < d) :
    Ev (∀ x ∈ w.site.exterior, x ∉ w.site.beam d → (shot w r bg u).Hush x) := by
  filter_upwards [e.active.off_beam hd, e.back.off_beam hd] with _ h g x hx he
  exact ((h x hx he).and (g x hx he)).mono fun _ ⟨h, g⟩ b i θ => ⟨h b i θ, g b i θ⟩

end Exposure

section
variable {c : Bool} {y : X4} {k : ℤ}
variable [Bank.API] {A B : Film}

lemma Film.args_eq {s : Site} {θ : ℝ}
    (hc : Cd s.carrier (putAt c y)) (ha : A.Clean (putAt c y) θ) (b : ℝ) :
    A.args s c b (y, θ) = b ^ 4 • ((1, 0, 0), 0, 0) + A.dargs c (y, θ) + staticArgs s c y :=
  sub_eq_iff_eq_add.mp (Film.args_sub_static (z := (y, θ)) hc ha b)

end

lemma Look.dilate {s : Site} (h : Backdrop s) {c : Bool} {y : X4} (hy : Look s c y) :
    Look s c (y + tx (shift s.ticks) 0) :=
  ⟨by simpa only [sp_add, sp_tx, add_zero] using hy.radius,
    by rw [putAt_dy]; exact h.dy_mem hy.mem⟩

/-! ### Passing patterns to sources -/

namespace Shot

lemma W_eq (q : Shot) (c i : Bool) (b : ℝ) (z : X4 × ℝ) :
    q.W c i b z = if q.linear then
        Bank.qform.dDel ((q.bg b).args q.site c b z) ((q.u b i).dargs c z) -
          q.target b i (putAt c z.1)
      else Bank.qform.Del ((q.u b i).args q.site c b z) := rfl

namespace Stamp

variable [Bank.API] {q : Shot} {z : ℂ} {cue : Cue} (h : q.Stamp z cue)
  {c : Bool} {y : X4} (hy : Look q.site c y)
include h hy

lemma half (b : ℝ) (i : Bool) (θ : ℝ) :
    q.W c i b (y, θ+π) = q.W c i (-b) (y, θ) ∧ q.P c i b y = q.P c i (-b) y := by
  have hc := h.carrier_cd hy.mem
  have nh := h.op.eventually_mem hy.mem
  have hu := Film.dargs_angle (nh.mono fun x hx => h.pixel_half b x hx i) θ
  have hg := Film.dargs_angle (nh.mono fun x hx => h.bg_half b x hx) θ
  rw [q.W_eq, q.W_eq, q.P_eq _ _ _ _ (θ+π), q.P_eq _ _ _ _ θ]
  split
  · rw [hu, h.slow_half, Film.args_eq hc (h.back.clean hy.mem (θ+π) b),
      Film.args_eq hc (h.back.clean hy.mem θ (-b)), hg, show (-b)^4 = b^4 by ring]
    exact ⟨rfl, rfl⟩
  · rw [Film.args_eq hc ((h.active i).clean hy.mem (θ+π) b),
      Film.args_eq hc ((h.active i).clean hy.mem θ (-b)), hu, show (-b)^4 = b^4 by ring]
    exact ⟨rfl, rfl⟩

lemma hush_support (he : putAt c y ∉ cue.shape) (b : ℝ) (i : Bool) (θ : ℝ) :
    q.W c i b (y, θ) = 0 ∧ q.P c i b y = 0 := by
  have lin : q.linear := by
    by_contra g
    rw [(h.nonlinear g).2] at he
    exact he (Set.mem_univ _)
  have nh : ∀ᶠ x in 𝓝 (putAt c y), x ∉ cue.shape := by
    unfold Cue.shape at *
    split at he
    · next hp =>
        rw [ite_eq_left hp]
        exact ((isOpen_diff_zone _ _).eventually_mem
          ⟨putAt_ne c y, he⟩).mono fun _ h => h.2
    · exact (he (Set.mem_univ _)).elim
  have u0 : (q.u b i).dargs c (y, θ) = 0 := by
    have e : ∀ᶠ x in 𝓝 (putAt c y), ∀ θ,
        pixel x (θ+0) (q.u b i) = pixel x θ 0 := by
      filter_upwards [nh, h.op.eventually_mem hy.mem] with x hx hm θ
      rw [map_zero]
      exact (h.pixel_input b _).support _ hm hx i
    simpa only [add_zero, Film.dargs_zero] using Film.dargs_angle e θ
  rw [q.W_eq, q.P_eq _ _ _ _ θ, ite_eq_left lin, ite_eq_left lin, u0, map_zero, map_zero,
    (h.slow b).support _ hy.mem he i, sub_zero]
  exact ⟨rfl, rfl⟩

local notation "jump" => tx (shift q.site.ticks) 0

lemma static_dilate : staticArgs q.site c (y+jump) = staticArgs q.site c y := by
  unfold staticArgs
  rw [h.echo.echoes.par, ← shift_jCov, jCov_congr (shift_put_germ
    ((h.op.eventually_mem hy.mem).mono fun _ hx => h.carrier_echo hx))]

lemma bg_dilate (b θ : ℝ) :
    (q.bg b).args q.site c b (y+jump, θ) = (q.bg b).args q.site c b (y, θ) := by
  have mem := (hy.dilate h.toBackdrop).mem
  have e : ∀ᶠ x in 𝓝 (putAt c y), ∀ θ,
      pixel (dy q.site.ticks x) (θ+0) (q.bg b) = pixel x θ (q.bg b) := by
    simp only [add_zero]
    exact (h.op.eventually_mem hy.mem).mono fun x hx => h.bg_echo b x hx
  rw [Film.args_eq (h.carrier_cd mem) (h.back.clean mem θ b),
    Film.args_eq (h.carrier_cd hy.mem) (h.back.clean hy.mem θ b),
    h.static_dilate hy]
  have u := Film.dargs_translate e θ
  rw [add_zero] at u
  rw [u]

lemma u_dilate (b θ : ℝ) (i : Bool) :
    (q.u b i).dargs c (y+jump, θ) = rotate z (fun j => (q.u b j).dargs c (y, θ)) i := by
  have e : ∀ᶠ x in 𝓝 (putAt c y), ∀ θ,
      pixel (dy q.site.ticks x) (θ+0) (q.u b i) = pixel x θ (rotate z (q.u b) i) := by
    filter_upwards [h.op.eventually_mem hy.mem] with x hx θ
    rw [add_zero, rotate, map_sub, map_smul, map_smul]
    exact (h.pixel_input b θ).twist x hx i
  have u := Film.dargs_translate e θ
  rw [add_zero] at u
  exact u.trans (Film.rotate_dargs (w := (y, θ)) (c := c) (u := q.u b)
    (fun i => (h.active i).clean hy.mem θ b) z i)

lemma dilate (b θ : ℝ) (i : Bool) :
    q.W c i b (y+jump, θ) = rotate z (fun j => q.W c j b (y, θ)) i ∧
    q.P c i b (y+jump) = rotate z (fun j => q.P c j b y) i := by
  simp only [q.W_eq, fun j y => q.P_eq c j b y θ]
  split
  · rw [h.bg_dilate hy, h.u_dilate hy, putAt_dy,
      (h.slow b).twist _ hy.mem, Spin.sub]
    simp only [rotate, map_sub, map_smul, and_self]
  · next nl =>
      have mem := (hy.dilate h.toBackdrop).mem
      rw [(h.nonlinear nl).1, Spin.unit, Spin.unit,
        Film.args_eq (h.carrier_cd mem) ((h.active i).clean mem θ b),
        Film.args_eq (h.carrier_cd hy.mem) ((h.active i).clean hy.mem θ b),
        h.static_dilate hy, h.u_dilate hy, (h.nonlinear nl).1, Spin.unit]
      exact ⟨rfl, rfl⟩

omit hy
lemma wc_half {x : X4} (hx : x ∈ q.site.exterior) (i : Bool) (θ ℓ : ℝ) :
    q.wc n ℓ i (x, θ+π) = (-1 : ℝ)^n • q.wc n ℓ i (x, θ) := by
  have ⟨hy, e⟩ := h.center hx
  rw [← e, h.wc_eq hy, h.wc_eq hy]
  simp only [fun b => (h.half hy b i θ).1]
  exact congrFun (cf_comp_neg n
    (fun b => q.W (chart x) i b (getAt (chart x) x, θ))) ℓ

lemma pc_half {x : X4} (hx : x ∈ q.site.exterior) (i : Bool) (ℓ : ℝ) :
    q.pc n ℓ i x = (-1:ℝ)^n • q.pc n ℓ i x := by
  have ⟨hy, e⟩ := h.center hx
  rw [← e, h.pc_eq hy]
  have a := congrFun (cf_comp_neg n
    (fun b => q.P (chart x) i b (getAt (chart x) x))) ℓ
  simpa only [← fun b => (h.half hy b i 0).2] using a

lemma wc_pattern (n : ℕ) (ℓ θ : ℝ) :
    Pattern q.site z cue (fun i x => q.wc n ℓ i (x, θ)) where
  twist x hx i := by
    have ⟨hy, e⟩ := h.center hx
    dsimp only
    rw [← e, ← putAt_dy, h.wc_eq (hy.dilate h.toBackdrop)]
    simp only [fun b => (h.dilate hy b θ i).1, h.wc_eq hy,
      rotate, cf_sub, cf_const_smul]
  support x hx he i := by
    have ⟨hy, e⟩ := h.center hx
    rw [← e, h.wc_eq hy]
    rw [← e] at he
    simp only [fun b => (h.hush_support hy he b i θ).1, cf_zero]

lemma pc_pattern (n : ℕ) (ℓ : ℝ) :
    Pattern q.site z cue (q.pc n ℓ) where
  twist x hx i := by
    have ⟨hy, e⟩ := h.center hx
    rw [← e, ← putAt_dy, h.pc_eq (hy.dilate h.toBackdrop)]
    simp only [fun b => (h.dilate hy b 0 i).2, h.pc_eq hy,
      rotate, cf_sub, cf_const_smul]
  support x hx he i := by
    have ⟨hy, e⟩ := h.center hx
    rw [← e, h.pc_eq hy]
    rw [← e] at he
    simp only [fun b => (h.hush_support hy he b i 0).2, cf_zero]

end Stamp

variable {q : Shot} {c : Bool} {y : X4}

lemma Hush.near {x} (h : q.Hush x) : ∀ᶠ z in 𝓝 x, q.Hush z :=
  (show ∀ᶠ _ in 𝓝 x, _ from h).eventually_nhds

lemma hush_fast {v : WaveFn}
    (hv : ∀ᶠ x in 𝓝 (putAt c y), ∀ θ, v (x, θ) = 0) (θ : ℝ) :
    jFast (fun z => v (putAt c z.1, z.2)) (y, θ) = 0 := by
  rw [← jFast_zero]
  apply jFast_congr
  filter_upwards [continuousAt_fst.eventually
    ((contDiff_putAt _).continuous.continuousAt.eventually hv)] with z h
  exact h _

lemma Hush.bg_hush {x} (h : q.Hush x) (b : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ θ, (q.bg b).v (y, θ) = 0 := by
  filter_upwards [h] with _ e θ
  exact (e b false θ).2

lemma Hush.u_hush {x} (h : q.Hush x) (b : ℝ) (i : Bool) :
    ∀ᶠ y in 𝓝 x, ∀ θ, (q.u b i).v (y, θ) = 0 := by
  filter_upwards [h] with _ e θ
  exact (e b i θ).1

lemma Hush.eq (h : q.Hush (putAt c y)) (i : Bool) (b θ θ' : ℝ) :
    q.W c i b (y, θ) = q.W c i b (y, θ') := by
  simp only [W_eq, Film.args, Film.dargs, Bank.Mint.args, Bank.dargs,
    hush_fast (h.bg_hush b), hush_fast (h.u_hush b i)]

lemma Fine.wc_hush [Bank.API] (h : q.Fine) {x} (hx : x ∈ q.site.exterior) (hh : q.Hush x)
    (i : Bool) (θ θ' ℓ : ℝ) :
    q.wc n ℓ i (x, θ) = q.wc n ℓ i (x, θ') := by
  have ⟨hy, e⟩ := h.center hx
  rw [← e, h.wc_eq hy, h.wc_eq hy]
  rw [← e] at hh
  simp only [fun b => hh.eq i b θ θ']

end Shot

end Pattern

/-!
## Extraction and rate

Through the whole exterior at each order: polynomial in log, trigonometric,
decaying oscillatory part, odd orders purely oscillatory; twist and shape.
If the lower sources are cancelled as prescribed, actual evaluation has
the corresponding rate, and the coefficients give genuine traces in the
aperture (phase) and on young lanes or off the beam (wave).
-/

section Extract

open scoped Real

namespace Shot

variable {q : Shot} {x : X4} {n d : ℕ}

structure Notes (q : Shot) (n d : ℕ) (i : Bool) (x : X4) : Prop where
  phase : P1 d (fun ℓ => q.pc n ℓ i x)
  wave (θ) : P1 d (fun ℓ => q.wc n ℓ i (x, θ))
  trig (ℓ) : Trig d (fun θ => q.wc n ℓ i (x, θ))

lemma Notes.mono {d' : ℕ} {i} (h : q.Notes n d i x) (hd : d ≤ d') :
    q.Notes n d' i x :=
  ⟨h.phase.mono hd, fun θ => (h.wave θ).mono hd, fun ℓ => (h.trig ℓ).mono hd⟩

def Score (q : Shot) (n d : ℕ) : Prop :=
  ∀ i x, x ∈ q.site.exterior → q.Notes n d i x

section
variable (hx : x ∈ q.site.exterior)
include hx

lemma mean (i : Bool) (ℓ : ℝ) :
    (q.src n ℓ i).1 x = average (fun θ => q.wc n ℓ i (x, θ)) :=
  ite_eq_left hx

lemma phase_src (i : Bool) (ℓ : ℝ) :
    (q.src n ℓ i).2.1 x = q.pc n ℓ i x :=
  ite_eq_left hx

lemma wave_src (i : Bool) (ℓ θ : ℝ) :
    (q.src n ℓ i).2.2 (x, θ) = q.wc n ℓ i (x, θ) - (q.src n ℓ i).1 x := by
  rw [mean hx]
  exact ite_eq_left hx

end

lemma Score.poly (h : q.Score n d) : P1 d (q.src n) := by
  refine .pi fun i => ?_
  have m {x} (hx : x ∈ q.site.exterior) : P1 d (fun ℓ => (q.src n ℓ i).1 x) := by
    simp only [mean hx]
    exact (P1.pi (f := fun ℓ θ => q.wc n ℓ i (x, θ)) (h i x hx).wave).map average
  refine P1.prodMk (f := fun ℓ => (q.src n ℓ i).1) (.pi fun x => ?_)
    (P1.prodMk (f := fun ℓ => (q.src n ℓ i).2.1) (g := fun ℓ => (q.src n ℓ i).2.2)
      (.pi fun x => ?_) (.pi fun ⟨x, θ⟩ => ?_))
  all_goals
    by_cases hx : x ∈ q.site.exterior
    swap
    · exact P1.zero.congr fun _ => (ite_eq_right hx).symm
  · exact m hx
  · simp only [phase_src hx]; exact (h i x hx).phase
  · simp only [wave_src hx]; exact ((h i x hx).wave θ).sub (m hx)

lemma Score.mean_eq (h : q.Score n d) (hx : x ∈ q.site.exterior) (i : Bool) (ℓ : ℝ) :
    (q.src n ℓ i).1 x = circleMean (fun θ => q.wc n ℓ i (x, θ)) := by
  rw [mean hx, average_eq ((h i x hx).trig ℓ).continuous]

lemma odd_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} (ho : Odd n) (h : a = (-1:ℝ)^n • a) : a = 0 := by
  rw [ho.neg_one_pow, neg_one_smul] at h
  have z : (2:ℝ) • a = 0 := (two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.mp h)
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

variable [Bank.API]

lemma Fine.wave_hush (h : q.Fine) (hx : x ∈ q.site.exterior) (hh : q.Hush x)
    (i : Bool) (ℓ θ : ℝ) :
    (q.src n ℓ i).2.2 (x, θ) = 0 := by
  rw [wave_src hx, mean hx]
  have e : (fun θ' => q.wc n ℓ i (x, θ')) = fun _ => q.wc n ℓ i (x, θ) :=
    funext fun θ' => h.wc_hush hx hh i θ' θ ℓ
  rw [e, average_const, sub_self]

namespace Stamp

variable {z : ℂ} {c : Cue} (h : q.Stamp z c)
include h

lemma mean_half (s : q.Score n d) (hx : x ∈ q.site.exterior) (i : Bool) (ℓ : ℝ) :
    (q.src n ℓ i).1 x = (-1:ℝ)^n • (q.src n ℓ i).1 x := by
  rw [s.mean_eq hx]
  nth_rw 1 [← circleMean_add_right ((s i x hx).trig ℓ).periodic π]
  simp only [h.wc_half hx, circleMean_smul]

lemma odd (s : q.Score n d) (ho : Odd n) (ℓ : ℝ) (i : Bool) :
    (q.src n ℓ i).1 = 0 ∧ (q.src n ℓ i).2.1 = 0 := by
  constructor <;> funext x
  · by_cases hx : x ∈ q.site.exterior
    · exact odd_zero ho (h.mean_half s hx i ℓ)
    · exact ite_eq_right hx
  · by_cases hx : x ∈ q.site.exterior
    · rw [phase_src hx]
      exact odd_zero ho (h.pc_half hx i ℓ)
    · exact ite_eq_right hx

lemma musical (s : q.Score n d) (hx : x ∈ q.site.exterior) (i : Bool) (ℓ : ℝ) :
    Musical d n (fun θ => (q.src n ℓ i).2.2 (x, θ)) := by
  simp only [wave_src hx]
  have ht := (s i x hx).trig ℓ
  refine ⟨ht.sub (.const _), ?_, fun θ => ?_⟩
  · rw [circleMean_sub ht.continuous continuous_const, circleMean_const, s.mean_eq hx, sub_self]
  · rw [h.wc_half hx, smul_sub, ← h.mean_half s hx]

variable (n) (ℓ : ℝ)

lemma mean_pattern : Pattern q.site z c (fun i => (q.src n ℓ i).1) where
  twist x hx i := by
    simp only [mean (h.dy_mem hx), mean hx]
    let f j θ := q.wc n ℓ j (x, θ)
    have e : (fun θ => q.wc n ℓ i (dy q.site.ticks x, θ)) = rotate z f i :=
      funext fun θ => (h.wc_pattern n ℓ θ).twist x hx i
    rw [e, rotate, map_sub, map_smul, map_smul]
    rfl
  support x hx he i := by
    simp only [mean hx, fun θ => (h.wc_pattern n ℓ θ).support x hx he i, average_const]

lemma phase_pattern : Pattern q.site z c (fun i => (q.src n ℓ i).2.1) where
  twist x hx i := by
    simp only [phase_src (h.dy_mem hx), phase_src hx]
    exact (h.pc_pattern n ℓ).twist x hx i
  support x hx he i := by
    rw [phase_src hx]
    exact (h.pc_pattern n ℓ).support x hx he i

lemma wave_pattern (θ : ℝ) : Pattern q.site z c (fun i x => (q.src n ℓ i).2.2 (x, θ)) where
  twist x hx i := by
    simp only [wave_src (h.dy_mem hx), wave_src hx, Spin.sub,
      (h.mean_pattern n ℓ).twist x hx i, (h.wc_pattern n ℓ θ).twist x hx i]
  support x hx he i := by
    rw [wave_src hx, (h.mean_pattern n ℓ).support x hx he i,
      (h.wc_pattern n ℓ θ).support x hx he i, sub_zero]

end Stamp
end Shot

variable {w : Theater} {r : Ask} {bg : Hist Film} {u : Hist (Duo Film)}
  {c : Hy Bool} {y x : Hy X4} {n : ℕ}

lemma Exposure.center (e : Exposure w r bg u) (hx : Ev (x ∈ w.site.exterior)) :
    ∃ (c : Hy Bool) (y : Hy X4), Ev (Look w.site c y) ∧ Ev (putAt c y = x) := by
  have h := (e.backdrop.and hx).mono fun ⟨h, hx⟩ => h.center hx
  exact ⟨_, _, h.mono (·.1), h.mono (·.2)⟩

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Budget} {A A' : Hy ℝ} {θ : Hy ℝ}

lemma cj_relabel {f : Hy (X4 → E)} (he : Ev (x = y)) (ha : Ev (A = A'))
    (hf : CJ b A f x) : CJ b A' f y :=
  ((hf.congr_point (he.mono (congrArg dir))).mono (.of_ev_eq ha)).congr
    (he.mono fun e => by dsimp only; rw [e])

lemma cjfast_relabel {f : Hy (X4 × ℝ → E)} (he : Ev (x = y)) (ha : Ev (A = A'))
    (hf : CJfast b A f x θ) : CJfast b A' f y θ :=
  ((hf.congr_point (he.mono (congrArg fun x => (dir x, θ)))).mono (.of_ev_eq ha)).congr
    (he.mono fun e => by dsimp only; rw [e])

lemma FadingPrice.relabel {d : Hy ℝ} (h : FadingPrice w y d) (he : Ev (x = y)) :
    FadingPrice w x d :=
  fun _ _ hv i θ => cjfast_relabel (he.mono Eq.symm) (he.mono fun e => by dsimp only; rw [e])
    (h _ _ hv i θ)

end

namespace Exposure

variable [Bank.API] [Bank.SafeAPI] [FieldAPI]

variable (e : Exposure w r bg u)
include e

local notation "Q" => shot w r bg u

lemma notes (hx : Ev (x ∈ w.site.exterior)) (n : ℕ) (i : Bool) :
    ∃ d, Ev ((Q).Notes n d i x) := by
  obtain ⟨c, y, hy, eq⟩ := e.center hx
  have h := e.of_look hy
  obtain ⟨a, hp⟩ := ((e.phase h i).flake n).poly
  have f := (e.wave h (.unit h.mem) i).layers.flake n
  obtain ⟨b, hw⟩ := f.poly
  obtain ⟨d, ht⟩ := f.trig
  use max (max a b) d
  filter_upwards [e.fine, hy, eq, hp, hw, ht] with _ h hy eq p w t
  rw [← eq]
  constructor
  · simp only [h.pc_eq hy]
    exact (p.self_of_nhds 0).mono (le_sup_of_le_left le_sup_left)
  · intro θ
    simp only [h.wc_eq hy]
    exact (w.self_of_nhds θ).mono (le_sup_of_le_left le_sup_right)
  · intro ℓ
    simp only [h.wc_eq hy]
    exact (t.self_of_nhds ℓ).mono le_sup_right

lemma score (n : ℕ) : ∃ d, Ev ((Q).Score n d) := by
  have h : ∃ d, Ev (∀ x, x ∈ w.site.exterior → ∀ i, (Q).Notes n d i x) := by
    refine uniformize (fun d x => x ∈ w.site.exterior → ∀ i, (Q).Notes n d i x)
      (.of_forall fun _ _ _ hd h hx i => (h hx i).mono hd) fun x => ?_
    by_cases hx : Ev (x ∈ w.site.exterior)
    · obtain ⟨a, p⟩ := e.notes hx n false
      obtain ⟨b, q⟩ := e.notes hx n true
      use max a b
      filter_upwards [p, q] with _ p q _ i
      cases i
      · exact p.mono le_sup_left
      · exact q.mono le_sup_right
    · exact ⟨0, ev_imp.mpr fun h => (hx h).elim⟩
  exact h.imp fun _ h => h.mono fun h i x hx => h x hx i

local notation "S" => source w r
lemma poly (n : ℕ) : ∃ d, Ev (P1 d (S n bg u)) :=
  (e.score n).imp fun _ h => h.mono (·.poly)

lemma odd (ho : Odd n) :
    Ev (∀ ℓ i, (S n bg u ℓ i).1 = 0 ∧ (S n bg u ℓ i).2.1 = 0) := by
  obtain ⟨_, h⟩ := e.score n
  exact (e.stamp.and h).mono fun ⟨h, s⟩ => h.odd s ho

local notation "wt" => w.site.weight r.z

lemma cost (hx : Ev (x ∈ w.site.exterior)) (n : ℕ) (i : Bool) (ℓ : ℝ) :
    CJ w.scale.sub (wt x) ((Q).src n ℓ i).1 x ∧
    CJ w.scale.sub (wt x) ((Q).src n ℓ i).2.1 x ∧
    ∀ d : Hy ℝ, FadingPrice w x d → ∀ θ : Hy ℝ,
      CJfast w.scale.sub (wt x * d) ((Q).src n ℓ i).2.2 x θ := by
  obtain ⟨c, y, hy, eq⟩ := e.center hx
  have h := e.of_look hy
  have a : Ev (wt (putAt c y) = wt x) := eq.mono (congrArg _)
  obtain ⟨_, s⟩ := e.score n
  refine ⟨cj_relabel eq a ((cj_put h.radius').mpr ?_),
    cj_relabel eq a ((cj_put h.radius').mpr ?_), fun d hd θ => ?_⟩
  · refine (((e.wave h (.unit h.mem) i).layers.flake n).mean (.const ℓ)).congr ?_
    filter_upwards [hy, e.fine, s] with _ hy f s
    filter_upwards [hy.near f.op] with z hz
    simp only [Function.comp_apply, s.mean_eq hz.mem, f.wc_eq hz]
    rfl
  · refine (slice_sj (((e.phase h i).flake n).sj (.const ℓ) 0)).congr ?_
    filter_upwards [hy, e.fine] with _ hy f
    filter_upwards [hy.near f.op] with z hz
    exact (Shot.phase_src hz.mem i ℓ).trans (f.pc_eq hz i ℓ)
  · refine cjfast_relabel eq (a.mono (congrArg (· * d)))
      ((cjfast_put h.radius').mpr ?_)
    refine ((e.wave h (hd.relabel eq) i).oscillation n (.const ℓ) θ).congr ?_
    filter_upwards [hy, e.fine, s] with _ hy f s
    filter_upwards [continuousAt_fst.eventually (hy.near f.op)] with z hz
    simp only [Shot.wave_src hz.mem, s.mean_eq hz.mem, f.wc_eq hz]
    rfl

lemma mean_style (n : ℕ) (ℓ : ℝ) : Slow w r (fun i => (S n bg u ℓ i).1) where
  twist := e.stamp.mono fun h => (h.mean_pattern n ℓ).twist
  support := e.stamp.mono fun h => (h.mean_pattern n ℓ).support
  jets i _ hx := (e.cost hx n i ℓ).1

lemma phase_style (n : ℕ) (ℓ : ℝ) : Slow w r (fun i => (S n bg u ℓ i).2.1) where
  twist := e.stamp.mono fun h => (h.phase_pattern n ℓ).twist
  support := e.stamp.mono fun h => (h.phase_pattern n ℓ).support
  jets i _ hx := (e.cost hx n i ℓ).2.1

lemma wave_style (n : ℕ) (ℓ : ℝ) : Wave w r n (fun i => (S n bg u ℓ i).2.2) where
  twist := e.stamp.mono fun h θ => (h.wave_pattern n ℓ θ).twist
  support := e.stamp.mono fun h x hx he i θ => (h.wave_pattern n ℓ θ).support x hx he i
  jets i _ θ hx := by simpa only [mul_one] using! (e.cost hx n i ℓ).2.2 1 (.unit hx) θ
  lane d hd := by
    filter_upwards [e.fine, e.hush hd] with _ h g x hx hb
    filter_upwards [h.op.eventually_mem hx, (g x hx hb).near] with y hy hh i θ
    exact h.wave_hush hy hh i ℓ θ
  decay i _ _ _ θ h := (e.cost (h.mono (·.1)) n i ℓ).2.2 _ (.lane h) θ
  music := (e.score n).imp fun _ s =>
    (e.stamp.and s).mono fun ⟨h, s⟩ _ hx i => h.musical s hx i ℓ

end Exposure

/-! ### Evaluation -/

lemma beam_tail {s : Site} {x} (hx : x ∈ s.beam 1) (ho : x ∉ s.young) :
    ∃ c y i, putAt c y = x ∧
      (∃ l, s.way.On c i l y) ∧ s.has i ∧ s.H i ≤ i.age (y 0) := by
  obtain ⟨hx, c, y, i, l, h, eq, sm, _⟩ := hx
  exact ⟨c, y, i, eq, ⟨l, h⟩, h.has, le_of_not_gt fun g =>
    ho ⟨hx, c, y, i, l, h, eq, sm.trans (by norm_num), g⟩⟩

private lemma ev_exists_bool {p : Hy (Bool → Prop)} (h : Ev (∃ c, p c)) :
    ∃ c : Bool, Ev (p c) := by
  simpa only [Bool.exists_bool, ev_or] using h

lemma tail_price (h : w.Fair) (hx : Ev (x ∈ w.site.beam 1)) (ho : Ev (x ∉ w.site.young))
    (n : ℕ) :
    ∃ d : Hy ℝ, FadingPrice w x d ∧ d ≲[w.scale.sub] w.scale.a ^ n := by
  have g := (hx.and ho).mono fun ⟨hx, ho⟩ => beam_tail hx ho
  obtain ⟨c, g⟩ := ev_exists_bool g
  simp only [ev_exists, ev_and] at g
  obtain ⟨y, i, eq, ⟨l, on⟩, hi, ge⟩ := g
  have hd : FadingPrice w (putAt c y) (fading (i.age (y 0))) := by
    apply FadingPrice.lane
    filter_upwards [eq, on, hx] with _ eq on hx
    exact ⟨by rw [eq]; exact hx.1, l, on⟩
  have t := h.H_negl hi (by norm_num : (0:ℝ) < 0.8)
  have u : Real.exp (-(0.8 * w.site.H i)) ≲[w.scale.sub] w.scale.a ^ n := by
    have s : 1 ≲[w.scale.poly] w.scale.a ^ n := by simpa using w.scale.a_poly.2.pow n
    ugrow [t, s]
  refine ⟨_, hd.relabel (eq.mono Eq.symm),
    (Budget.Bound.of_le (.of_forall (Real.exp_pos _).le) ?_).trans u⟩
  filter_upwards [ge] with _ g
  exact Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left g (by norm_num)))

def Shot.Fresh (q : Shot) (x : X4) : Prop :=
  x ∈ q.site.young ∨ q.Hush x

lemma Shot.Fresh.near {q : Shot} (ho : IsOpen q.site.young)
    {c : Bool} {y : X4} (h : q.Fresh (putAt c y)) :
    ∀ᶠ z in 𝓝 y, q.Fresh (putAt c z) := by
  apply (contDiff_putAt _).continuous.continuousAt.eventually
  rcases h with h|h
  · exact (ho.eventually_mem h).mono fun _ => Or.inl
  · exact h.near.mono fun _ => Or.inr

private lemma ev_all_lt {p : Hy (ℕ → Prop)} (h : ∀ k < n, Ev (p k)) :
    Ev (∀ k < n, p k) :=
  (eventually_all_finite (Set.finite_Iio n)).mpr h

structure Sharp (w : Theater) (r : Ask) (bg : Hist Film) (u : Hist (Duo Film)) (n : ℕ)
    : Prop extends Exposure w r bg u, Accuracy w r n n bg u where
  fair : w.Fair
  young : Ev (IsOpen w.site.young)
  aperture : Ev (IsOpen w.site.aperture)

variable [Bank.API] [Bank.SafeAPI] [FieldAPI]

namespace Sharp

variable (e : Sharp w r bg u n) (hy : Ev (Look w.site c y))
include e hy

local notation "Q" => shot w r bg u
local notation "wt" => w.site.weight r.z (putAt c y)

lemma phase_layers (ha : Ev (putAt c y ∈ w.site.aperture)) (i : Bool) :
    Layers w.scale y wt n (fun b z => (Q).P c i b z.1) := by
  apply (e.toExposure.phase (e.of_look hy) i).bump
  filter_upwards [ev_all_lt e.toAccuracy.phase, e.fine, hy, ha, e.aperture] with _ a h hy ha o
  filter_upwards [hy.near h.op, (contDiff_putAt _).continuous.continuousAt.eventually
    (o.eventually_mem ha)] with z hz haz θ k hk
  funext ℓ
  exact (h.pc_eq hz i ℓ).symm.trans
    ((Shot.phase_src hz.mem i ℓ).symm.trans (a k hk ℓ i _ haz))

lemma wave_layers (hf : Ev ((Q).Fresh (putAt c y))) (i : Bool) :
    Layers w.scale y wt n ((Q).W c i) := by
  have p := e.of_look hy
  apply (e.toExposure.wave p (.unit p.mem) i).layers.bump
  filter_upwards [ev_all_lt e.mean, ev_all_lt e.toAccuracy.wave, e.fine, hy, hf, e.young]
    with _ m a h hy hf o
  filter_upwards [hy.near h.op, Shot.Fresh.near (q := Q) o hf] with z hz hf θ k hk
  funext ℓ
  have hw : ((Q).src k ℓ i).2.2 (putAt c z, θ) = 0 :=
    hf.elim (fun hx => a k hk ℓ i _ hx θ) (fun hh => h.wave_hush hz.mem hh i ℓ θ)
  rw [Shot.wave_src hz.mem, sub_eq_zero] at hw
  exact (h.wc_eq hz i ℓ θ).symm.trans (hw.trans (congrFun (m k hk ℓ i) _))

lemma wave_eval (i : Bool) (θ : Hy ℝ) :
    SmoothJetAt w.scale.sub (wt * w.scale.a ^ n) ((Q).W c i w.scale.a) (y, θ) := by
  by_cases hf : Ev ((Q).Fresh (putAt c y))
  · exact (e.wave_layers hy hf i).eval θ
  have hn := ev_not.mpr hf
  have p := e.of_look hy
  have hb : Ev (putAt c y ∈ w.site.beam 1) := by
    filter_upwards [hn, e.hush one_pos, p.mem] with _ h g hx
    exact of_not_not fun t => h (.inr (g _ hx t))
  obtain ⟨d, hd, t⟩ := tail_price e.fair hb (hn.mono fun h f => h (.inl f)) n
  have v : PulseLayers w.scale y wt d 0 ((Q).W c i) := e.toExposure.wave p hd i
  refine v.eval t (fun k hk => ?_) θ
  obtain ⟨_, s⟩ := e.score k
  filter_upwards [e.fine, s, hy, e.mean k hk] with _ h s hy m
  filter_upwards [hy.near h.op] with z hz ℓ
  simp only [← h.wc_eq hz i ℓ, ← s.mean_eq hz.mem]
  exact congrFun (m ℓ i) _

omit hy
lemma rate : DelRate w r n (bg w.scale.a) (u w.scale.a) where
  wave c i y θ h := by
    have hy : Ev (Look w.site c y) := h.mono fun h =>
      ⟨lt_trans (show rad (sp y) < 0.138 from h.1) (by norm_num), c, y, h, rfl⟩
    exact (e.wave_eval hy i θ).mono (.of_ev_eq (.of_forall (mul_comm ..)))
  phase c i y h := by
    have hy : Ev (Look w.site c y) := h.mono fun h =>
      ⟨lt_trans (show rad (sp y) < 0.138 from h.1) (by norm_num), h.2.1⟩
    exact (slice_sj ((e.phase_layers hy (h.mono (·.2)) i).eval 0)).mono
      (.of_ev_eq (.of_forall (mul_comm ..)))

end Sharp

structure Shot.Captured (q : Shot) (n : ℕ) : Prop extends q.Fine where
  score : ∃ d, q.Score n d
  hush {x : X4} : x ∈ q.site.exterior → x ∉ q.site.beam 1 → q.Hush x
  wave (i c : Bool) (y : X4) (hy : Look q.site c y) (hf : q.Fresh (putAt c y)) (θ) :
    Trace n (fun b => q.W c i b (y, θ)) (fun ℓ => q.wc n ℓ i (putAt c y, θ))
  phase (i c : Bool) (y : X4) (hy : Look q.site c y) (ha : putAt c y ∈ q.site.aperture) :
    Trace n (fun b => q.P c i b y) (fun ℓ => q.pc n ℓ i (putAt c y))

lemma Sharp.captured (e : Sharp w r bg u n) : Ev ((shot w r bg u).Captured n) := by
  let q : Hy Shot := shot w r bg u
  have a : Ev (∀ i c y, Look q.site c y → q.Fresh (putAt c y) → ∀ θ,
      Trace n (fun b => q.W c i b (y, θ)) (fun ℓ => q.wc n ℓ i (putAt c y, θ))) := by
    refine eventually_all.mpr fun i => ev_forall.mpr fun c => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy => ev_imp.mpr fun hf => ?_
    filter_upwards [(e.wave_layers hy hf i).trace, hy, e.fine] with _ t hy h θ
    change q.Fine at h
    simp only [h.wc_eq hy]
    exact t.self_of_nhds θ
  have p : Ev (∀ i c y, Look q.site c y → putAt c y ∈ q.site.aperture →
      Trace n (fun b => q.P c i b y) (fun ℓ => q.pc n ℓ i (putAt c y))) := by
    refine eventually_all.mpr fun i => ev_forall.mpr fun c => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy => ev_imp.mpr fun ha => ?_
    filter_upwards [(e.phase_layers hy ha i).trace, hy, e.fine] with _ t hy h
    change q.Fine at h
    simp only [h.pc_eq hy]
    exact t.self_of_nhds 0
  obtain ⟨d, s⟩ := e.score n
  filter_upwards [e.fine, s, e.hush one_pos, a, p] with _ h s g v p
  exact ⟨h, ⟨d, s⟩, g _, v, p⟩

end Extract

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
