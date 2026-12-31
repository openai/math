module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx.Baseline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Envelopes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSpot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Observing a pattern

PRS III.G2. We verify single-phase descriptions at two scales:

* in the exterior, unit scale;
* in the focal chart under radar magnification.

At both scales we either see a lane (then we have an approximate eikonal),
or see no leading carrier. In the latter case under magnification we use
radar time as demodulating phase. Thus uniform observation scales,
including for the tail through the diffraction core.

Finally we apply these results and those of Baseline and Preflight in
an online theater.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open WJ Ultra EAlg Stab.Laser Stab.Laser.Focus
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {l : Loc} {b : Bool} {P : Hy Pattern}
local notation "β" => l.scale.sub
local notation "K" => l.scale.K
local notation "k" => l.scale
local notation "a" => l.scale.a
local notation "W" => l.site.way

/-! ## Recentering -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section
variable {σ τ q : Hy (X → X)} {x : Hy X} {c d : Hy ℝ}

/-- A low-cost change of variables, centering a chart at 0. -/
structure Reframe (l : Loc) (σ : Hy (X → X)) (x : Hy X) (τ : Hy (X → X))
    (q : Hy (X → X)) : Prop where
  origin : Ev (q 0 = x)
  offset : SmoothJetAt l.scale.sub 1 (fun y => q y - q 0) 0
  aligns : Ev (τ = σ ∘ q)

namespace Reframe

variable (r : Reframe l σ x τ q)
include r

theorem apply (f : Hy (X → E)) (h : SmoothJetAt β d (f ∘ σ) x) :
    SmoothJetAt β d (fun y => f (τ y)) 0 := by
  apply ((h.congr_point (r.origin.mono Eq.symm)).comp_centered r.offset).congr
  filter_upwards [r.aligns] with _ e
  rw [e]
  exact .rfl

theorem angle (g : Hy (X → ℝ → E)) (hd : d ≲[β] c) (θ : Hy ℝ)
    (h : SmoothJetAt β d (fun v : X × ℝ => g (σ v.1) v.2) (x, θ)) :
    SmoothJetAt β c (fun v : X × ℝ => g (τ v.1) v.2) (0, θ) := by
  apply ((h.mono hd |>.congr_point _).comp_centered (f := fun v : X × ℝ => (q v.1, v.2)) _).congr
  · filter_upwards [r.aligns] with _ e
    rw [e]
    exact .rfl
  · exact r.origin.mono fun e => Prod.ext e.symm rfl
  · exact (Encoding.fst_sj r.offset θ).prodMk (Encoding.offset β ((0 : X), θ)).snd

theorem leading (hd : d ≲[β] c) (h : Pattern.Match l P σ x d) : Pattern.Match l P τ 0 c where
  odd θ := r.angle (fun y u => P.oddFluc y (u - K * P.Φ y) - (a / K) • wavelet (P.A y) u)
    (by ugrow [hd]) θ (h.odd θ)
  even θ := r.angle (fun y u => P.evenFluc y (u - K * P.Φ y)) (by ugrow [hd]) θ (h.even θ)

theorem dim {f : Hy (X → ℝ)} (hd : d ≲[β] c) (h : Pattern.Dim l P σ x d f) :
    Pattern.Dim l P τ 0 c f where
  odd θ := r.angle (fun y u => P.oddFluc y (u - K * f y)) (by ugrow [hd]) θ (h.odd θ)
  even θ := r.angle (fun y u => P.evenFluc y (u - K * f y)) (by ugrow [hd]) θ (h.even θ)

end Reframe

/-! ## Shifting a rapidly decreasing tail -/

variable {p : Hy ℝ} {f g : Hy (X → ℝ)}

theorem pan (U : Hy (X → ℝ → E)) (hp : Ev (p ≠ 0)) (hl : p ≲[β] 1)
    (diff : SmoothJetAt β p⁻¹ (fun y => K * (f (σ y) - g (σ y))) 0)
    (h : ∀ (θ : Hy ℝ) (n : ℕ), SmoothJetAt β (c * (d * p ^ n))
      (fun v : X × ℝ => U (σ v.1) (v.2 - K * f (σ v.1))) (0, θ)) (θ : Hy ℝ) :
    SmoothJetAt β (c * d) (fun v : X × ℝ => U (σ v.1) (v.2 - K * g (σ v.1))) (0, θ) := by
  let e : Hy (X → ℝ) := fun y => K * (f (σ y) - g (σ y))
  let F : Hy (X × ℝ → X × ℝ) := fun v => (v.1, v.2 + e v.1)
  have hf : SmoothJetAt β p⁻¹ (fun v => F v - F (0, θ)) (0, θ) := by
    have a₁ := (Encoding.offset β ((0 : X), θ)).mono (B := p⁻¹) (by ugrow [hp, hl])
    have a₂ := diff.sub (JAt.const diff.val)
    apply (a₁.fst.prodMk (a₁.snd.add (Encoding.fst_sj a₂ θ))).congr
    exact .of_forall (.of_forall fun v => Prod.ext rfl (add_sub_add_comm ..))
  have q := compose_rapid hp hl hf (A := c * d)
    (fun n => ((h (θ + e 0) n).mono (by ugrow [])))
  exact q.congr (.of_forall (.of_forall fun v => congrArg (U (σ v.1)) (by simp [F, e]; ring)))

theorem shift (hp : Ev (p ≠ 0)) (hl : p ≲[β] 1)
    (diff : SmoothJetAt β p⁻¹ (fun y => K * (f (σ y) - g (σ y))) 0)
    (h : ∀ n : ℕ, Pattern.Dim l P σ 0 (d * p ^ n) f) :
    Pattern.Dim l P σ 0 d g where
  odd := pan _ hp hl diff (fun θ n => (h n).odd θ)
  even := pan _ hp hl diff (fun θ n => (h n).even θ)

end

/-! ## Envelope criteria -/

variable (l) in
/-- Remainder weight (before the parity factors). -/
abbrev weight (r : Hy ℝ) : Hy ℝ :=
  (l.scale.K * r)⁻¹ * ((l.scale.K * r)⁻¹ + l.scale.a ^ 2)

variable (l b P) in
abbrev MeanEstimate (σ : Hy (X → X)) :=
  SmoothJetAt l.scale.sub (l.scale.a ^ 2)
    (fun y => P.V (σ y) - l.site.way.base b (σ y)) 0

section
variable {σ : Hy (X → X)} {φ : Hy (X → ℝ)} {x : Hy X} {r : Hy ℝ}

theorem hit_env (m : Mount k x r σ P.Φ) (v : MeanEstimate l b P σ)
    (amp : SmoothJetAt β r⁻¹ (P.A ∘ σ) 0)
    (h : Pattern.Match l P σ 0 (weight l r)) : Envelope l b P x r σ P.Φ P.A :=
  ⟨m, v, amp, h.odd, h.even⟩

theorem miss_env (m : Mount k x r σ φ) (v : MeanEstimate l b P σ)
    (h : Pattern.Dim l P σ 0 (weight l r) φ) : Envelope l b P x r σ φ 0 where
  mount := m
  mean := v
  amp := .zero
  odd θ := by simpa only [Pi.zero_apply, wavelet_zero, smul_zero, sub_zero] using h.odd θ
  even := h.even

end

/-! ## Mounts in radar charts -/

theorem near_diff {f : X → E} {x : X} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ v in 𝓝 x, DifferentiableAt ℝ f v :=
  (cd_two h).mono fun _ h => h.differentiableAt (by simp)

theorem pd_unzoom {f : X → X} {x : X} (h : DifferentiableAt ℝ f x)
    (s r : ℝ) (y : X) (i j : Fin 4) :
    grad (unzoom s r y ∘ f) x i j = (factor s r j)⁻¹ * grad f x i j := by
  unfold grad
  rw [← pd_apply (((cd_unzoom (n := ∞) s r y).differentiable (by simp) _).comp _ h)]
  simp only [Function.comp_apply, unzoom_apply, div_eq_inv_mul]
  rw [pd_const_mul, pd_sub_const, pd_apply h]

section
open scoped Ultra.JGrow
variable {i : Hy UnitID} {δ : Hy ℝ} {d : Hy Radar} {y : Hy X}
local notation "χ" => d.χ l.site.way i
local notation "κ" => d.κ l.site.way i
local notation "R" => rr l.scale.K y
local notation "σ" => d.χ l.site.way i ∘ zoom 1 (rr l.scale.K y) y
local notation "z" => d.back y
local notation "T" => (fun v => d.κ l.site.way i v 0)

namespace Scene
variable (s : Scene l i δ d y)
include s

theorem diff_near : Ev (∀ᶠ v in 𝓝 y, DifferentiableAt ℝ κ (χ v)) := by
  filter_upwards [s.view.cd] with _ h using h.1.continuousAt.eventually (near_diff h.2)

theorem factor_bound (j : Fin 4) : (factor 1 R j)⁻¹ ≲[β] R⁻¹ := by
  cases j using Fin.cases <;> simp [factor]
  all_goals ugrow [rr_ne k y, length_bound k s.cost]

theorem inverse_slope :
    Soft k y R⁻¹ (grad (unzoom 1 R y ∘ κ) ∘ χ) := by
  apply Lens.replace (u := fun v i j => (factor 1 R j)⁻¹ * grad κ (χ v) i j)
  · have h := s.inverse.slope
    simp only [Function.comp_def] at h
    refine .pi fun i => .pi fun j => ?_
    jgrow [h, s.factor_bound j]
  · filter_upwards [s.diff_near] with _ h
    filter_upwards [h] with v h
    exact funext fun i => funext fun j => pd_unzoom h _ _ _ _ _

theorem mount {φ : Hy (X → ℝ)} (cd : Ev (ContDiffAt ℝ ∞ φ (χ y)))
    (slope : Soft k y 1 (grad φ ∘ χ)) :
    Mount k (χ y) R (σ) φ := by
  refine ⟨unzoom 1 R y ∘ κ, ?_⟩
  refine ⟨?_, ?_, ?_, .of_forall (by intro; simp), ?_, ?_, ?_, s.path, s.inverse_slope, cd, slope⟩
  · exact (rr_size k y).2.mono And.left
  · ugrow [length_bound k s.cost]
  · ugrow [rr_size k y, l.scale.K_pos]
  · filter_upwards [s.left, rr_ne k y] with _ e r
    have t : Tendsto (zoom 1 R y) (𝓝 0) (𝓝 y) := by
      simpa using (cd_zoom (n := ∞) 1 R y).continuous.tendsto 0
    filter_upwards [t.eventually e] with v e
    simp only [Function.comp_apply] at e ⊢
    rw [e, id_eq, unzoom_zoom one_ne_zero r, id_eq]
  · filter_upwards [s.right, rr_ne k y] with _ e r
    filter_upwards [e] with v e
    simp only [Function.comp_apply, zoom_unzoom one_ne_zero r]
    exact e
  · filter_upwards [s.view.cd] with _ h using (cd_unzoom _ _ _).contDiffAt.comp _ h.2

theorem clock : Mount k (χ y) R (σ) T := by
  apply s.mount
  · filter_upwards [s.view.cd] with _ h using contDiffAt_pi.mp h.2 0
  · apply Lens.replace (u := fun v i => grad κ (χ v) i 0)
    · exact .pi fun i => (s.inverse.slope.apply i).apply 0
    · filter_upwards [s.diff_near] with _ h
      filter_upwards [h] with _ h
      exact funext fun _ => pd_apply h 0

theorem dialed {φ : Hy (X → ℝ)} (g : Beam l y) (j : Bool)
    (e : Ev (φ ∘ χ =ᶠ[𝓝 y] cone j)) :
    Mount k (χ y) R (σ) φ ∧ 1 ≲[β] ‖grad φ (χ y)‖ := by
  have cd : Ev (ContDiffAt ℝ ∞ φ (χ y)) := by
    filter_upwards [s.descend e, s.view.cd, s.view.left_inv, g.pos] with _ h cd left pos
    exact (ContDiffAt.comp _ (cd_cone (by rwa [left]) j) cd.2).congr_of_eventuallyEq h
  constructor
  · apply s.mount cd
    apply Lens.replace (u := fun v => (jacmat κ (χ v))ᵀ *ᵥ grad (cone j) v)
    · have q : Soft k y 1 (grad (cone j)) :=
        mag_grad_cone 1 g.pos (by ugrow [g.radius_eq]) j
      simpa only [one_mul] using!
        (s.inverse.jac.map FCalc.tr).bilinear FCalc.mulVec q
    · filter_upwards [s.descend e, s.continuous, s.left, s.diff_near, g.pos]
        with _ e c left diff pos
      filter_upwards [c.eventually e.eventuallyEq_nhds, left, diff,
        near_diff (cd_cone pos j)] with v h left diff pos
      change κ (χ v) = v at left
      rw [Function.comp_apply, grad_congr h, pull_grad (by rwa [left]) diff, left]
  · have r : Ev (1 ≤ ‖(jacmat χ y)ᵀ *ᵥ grad φ (χ y)‖) := by
      filter_upwards [cd, s.view.cd, e, g.pos] with _ h c e pos
      rw [← pull_grad (h.differentiableAt (by simp)) (c.1.differentiableAt (by simp)),
        grad_congr e, grad_cone pos, norm_tx]
      simp
    have h : Soft k y ‖grad φ (χ y)‖ (fun _ => grad φ (χ y)) := .const (.refl _)
    have u : Soft k y _ (fun v => (jacmat χ v)ᵀ *ᵥ grad φ (χ y)) :=
      (s.strain.jac.map FCalc.tr).bilinear FCalc.mulVec h
    have t : ‖(jacmat χ y)ᵀ *ᵥ grad φ (χ y)‖ ≲[β] 1 * ‖grad φ (χ y)‖ :=
      Magnify.value (u := fun v => (jacmat χ v)ᵀ *ᵥ grad φ (χ y)) u
    ugrow [r, t]

end Scene

/-! ## Reading a magnified signal -/

structure Watch (l : Loc) (b : Bool) (P : Hy Pattern) (i : Hy UnitID) (δ : Hy ℝ)
    (d : Hy Radar) (y : Hy X) : Prop extends Scene l i δ d y where
  here' : Ev (‖y‖ ≤ Way.L / 4)
  packet : Core l b P i

local notation "r" => rr l.scale.K (d.back y)
local notation "p" => (l.scale.K * rr l.scale.K y)⁻¹
local notation "d₀" => weight l (rr l.scale.K y)

namespace Watch
variable (w : Watch l b P i δ d y)
include w

theorem width : r ≐ R := w.back.width y

theorem change : ∃ q : Hy (X → X), Reframe l (lens l.site i z) 0 (σ) q := by
  refine ⟨(unzoom 1 r z ∘ d.back) ∘ zoom 1 R y, .of_forall (by intro; simp),
    Center.of_sj ((w.back.align w.cost).mono_budget (Budget.base_le _)), ?_⟩
  filter_upwards [rr_ne k z] with _ nz
  funext v
  exact congrArg ((W).chart i) (zoom_unzoom one_ne_zero nz z _).symm

theorem stage : Ev (‖z‖ ≤ Way.L) := by
  filter_upwards [w.here', w.back.norm y] with _ h n
  refine n.trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_)
  norm_num [Way.L]

theorem data : Pattern.At l b ((W).base b) P.g P i z :=
  w.packet.at_z _ w.stage

theorem mean : MeanEstimate l b P (σ) :=
  w.change.choose_spec.apply (fun v => P.V v - (W).base b v) w.data.mean

section
variable (far : Ev (Far l.scale.K (d.back y)))
include far

theorem amp : SmoothJetAt β R⁻¹ (P.A ∘ σ) 0 :=
  (w.change.choose_spec.apply _ (w.data.far far).amp).mono
    (by ugrow [w.width, far_length far])

variable (ap : Ev (Aperture l.site b (d.χ l.site.way i y)))
include ap

theorem leading : Pattern.Match l P (σ) 0 d₀ :=
  w.change.choose_spec.leading (by unfold weight; ugrow [w.width, rr_size k y, l.scale.K_pos])
    ((w.data.far far).leading ap)

theorem branch :
    ∃ j : Bool, Ev (incoming l.site b (χ y) = j) ∧ Ev (P.Φ =ᶠ[𝓝 (χ y)] P.φ i j) := by
  obtain ⟨j, e⟩ := from_lane l b (χ y)
  have u : Ev (P.Φ =ᶠ[𝓝 (χ y)] P.φ i (incoming l.site b (χ y))) :=
    (w.data.far far).branch ap
  refine ⟨j, e, ?_⟩
  filter_upwards [u, e] with _ u e; rwa [e] at u

end

theorem hit (hc : Radar.Clear l b P i d) (h : Ev (FarY K y ∧ Aperture l.site b (χ y))) :
    Chief l b P (χ y) R (σ) := by
  have g : Beam l y := w.here'.and (h.mono And.left)
  have ap := h.mono And.right
  have far := g.lit w.tuning
  obtain ⟨j, e, u⟩ := w.branch far ap
  obtain ⟨mt, st⟩ := w.dialed (φ := P.Φ) g j (by
    filter_upwards [e, ((hc.sharp y g).carrier ap).1] with _ e q; rwa [e] at q)
  refine ⟨hit_env mt w.mean (w.amp far) (w.leading far ap), st, ?_⟩
  have q : symb (P.g (χ y)) (grad (P.φ i j) (χ y)) ≲[β] _ :=
    (w.data.far far).eik j
  have eq : Ev (symb (P.g (χ y)) (grad P.Φ (χ y)) =
      symb (P.g (χ y)) (grad (P.φ i j) (χ y))) :=
    u.mono fun e => by rw [grad_congr e]
  ugrow [eq, q, w.width]

/-! ## No observed carrier

The tails away from aperture beat any power of `1 / (K R)`,
so we are free to change phase to radar time. Through the diffraction
core the same argument works (with no gain or loss from powers).
-/

local notation "t" => (fun v => l.site.way.loc i v 0)

theorem drift :
    Soft k y R (fun v => t (χ v) - T (χ v)) := by
  apply Lens.replace (u := fun v => d.back v 0 - v 0)
  · exact ((w.back.delta y).mono_budget (Budget.base_le _)).apply 0
  · filter_upwards [w.loc_back, w.left] with _ e h
    filter_upwards [e, h] with _ e h
    simp only [Function.comp_apply] at e h
    rw [e, h, id_eq]

theorem pan_time {f : Hy (X → ℝ)} (diff : Soft k y R (fun v => f (χ v) - t (χ v)))
    (dim : ∀ n : ℕ, Pattern.Dim l P (σ) 0 (d₀ * p ^ n) f) :
    Pattern.Dim l P (σ) 0 d₀ T := by
  have hp : Ev (p ≠ 0) := by ugrow [l.scale.K_pos, rr_size k y]
  have diff : Soft k y R (fun v => f (χ v) - T (χ v)) := by
    simpa only [sub_add_sub_cancel] using (diff.add w.drift)
  refine shift hp (by ugrow [width_bound l y]) ?_ dim
  simp only [Function.comp_apply]
  jgrow [diff]

omit w in
theorem dense (hy : Ev (¬FarY K y)) (n : ℕ) : 1 ≲[β] d₀ * p ^ n := by
  have hp : 1 ≲[β] p := by ugrow [core_width hy]
  have u : 1 ≲[β] p ^ n := by simpa using hp.pow n
  unfold weight
  ugrow [hp, u, rr_size k y, l.scale.K_pos]

theorem center (h : Ev (¬Far K z)) : Pattern.Dim l P (σ) 0 d₀ T := by
  have hy : Ev (¬FarY K y) := by
    apply ev_not.mpr
    intro e
    exact ev_not.mp h (Beam.lit (w.here'.and e) w.tuning)
  refine w.pan_time (f := t) ?_
    (fun n => w.change.choose_spec.dim (dense hy n) (w.data.core h))
  simp only [sub_self]
  exact .zero

theorem tail (far : Ev (Far K z)) (ap : Ev (¬Aperture l.site b (χ y))) :
    Pattern.Dim l P (σ) 0 d₀ T := by
  obtain ⟨f, diff, rapid⟩ := (w.data.far far).tail ap
  apply w.pan_time (f := f)
  · exact (w.change.choose_spec.apply (fun v => f v - t v) diff).mono
      (by ugrow [far_length far, w.width])
  · intro n
    refine w.change.choose_spec.dim ?_ (rapid (2 + n))
    have hp : (K * r)⁻¹ ≲[β] p := by ugrow [w.width]
    simp only [pow_add]
    unfold weight
    ugrow [hp, hp.pow n, rr_size k y, l.scale.K_pos]

section
variable (fees : Route.Charges l (pair l.site P i))
include fees

/-- Cost of the phase change at the edge of the diffraction core. -/
theorem fringe (far : Ev (Far K z)) (ap : Ev (Aperture l.site b (χ y))) :
    Soft k y R (fun v => P.Φ (χ v) - t (χ v)) := by
  obtain ⟨j, -, u⟩ := w.branch far ap
  have len := far_length far
  have rise : Soft k z r (fun v => cone j v - v 0) := by
    have q : Soft k z (radius z) radius := mag_radius 1 (len.mono And.right) (by ugrow [len])
    simp only [cone, add_sub_cancel_left]
    jgrow [q, len]
  have diff : Soft k z r (fun v => pair l.site P i j v - v 0) := by
    have u := fees.rate z (w.stage.and far) j
    have v := (relax u (by ugrow [length_bound k w.price, l.scale.a_sub])).add rise
    simp only [Route.excess, sub_add_sub_cancel] at v
    exact v
  refine Lens.replace (relax (w.back.pull w.cost diff) (by ugrow [w.width])) ?_
  filter_upwards [u, w.continuous, w.loc_back] with _ h c e
  exact (h.comp_tendsto c).sub (e.fun_comp (fun v => v 0))

theorem transition (far : Ev (Far K z)) (ap : Ev (Aperture l.site b (χ y)))
    (hy : Ev (¬FarY K y)) : Pattern.Dim l P (σ) 0 d₀ T := by
  refine w.pan_time (w.fringe fees far ap) fun n =>
    Encoding.dim_of_match ?_ ?_ (w.amp far) (w.leading far ap)
  · have q : d₀ ≲[β] 1 := by unfold weight; ugrow [width_bound l y, l.scale.a_sub]
    exact q.trans (dense hy n)
  · ugrow [width_bound l y, dense hy n]

theorem miss (h : Ev (¬(FarY K y ∧ Aperture l.site b (χ y)))) :
    Envelope l b P (χ y) R (σ) T 0 := by
  apply miss_env w.clock w.mean
  by_cases far : Ev (Far K z)
  · by_cases ap : Ev (Aperture l.site b (χ y))
    · exact w.transition fees far ap (ev_not.mpr fun e => ev_not.mp h (e.and ap))
    · exact w.tail far (ev_not.mpr ap)
  · exact w.center (ev_not.mpr far)

end
end Watch

theorem magnified (h : Dais l i δ) (c : Core l b P i)
    (wet : Ev (∃ f, (W).Wet i f)) (hc : Radar.Clear l b P i d)
    (hy : Ev (‖y‖ ≤ Way.L / 6)) : Zoom l b P i d y := by
  have w : Watch l b P i δ d y :=
    ⟨⟨h, hc.globe.tuning, hy.mono fun h => h.trans (by norm_num [Way.L])⟩,
      hy.mono (fun h => h.trans (by norm_num [Way.L])), c⟩
  exact ⟨w.hit hc, w.miss (charges h c wet)⟩

end

/-! ## Observation in the exterior -/

namespace Outer
open scoped RealLinear

theorem far {s : Site} (g : s.way.Good) {i l x} (on : s.way.On b i l x)
    (hx : ¬ThinBox s b x) : s.way.Far b i (x 0) := by
  rintro rfl
  by_contra! q
  have size := g.short_bound on.has on.small (q.le.trans (by norm_num [Way.L]))
  rw [on.eq] at size
  exact hx ⟨i, _, on.has, rfl, size.trans_lt (by rlinear [q, Route.len_pos]),
    (g.chart_loc on.has (q.le.trans (by norm_num [Way.L]))).symm⟩

variable {x : Hy X}

local notation "ψ" => l.site.way.phase b

theorem raw (h : l.Climate) (hx : Ev (¬ThinBox l.site b x))
    (ap : Ev (Aperture l.site b x)) :
    SmoothJetAt β 1 ψ x ∧ 1 ≲[β] ‖grad ψ x‖ := by
  obtain ⟨i, hi⟩ := ev_exists.mp ap
  obtain ⟨lab, hl⟩ := ev_exists.mp hi
  have on := hl.mono And.left
  have u := h.rig.lane on (by
    filter_upwards [h.rig.good, on, hx] with _ g on hx using far g on hx) (by
    filter_upwards [hl, (h.H_huge (on.mono fun g => g.has)).one_lt] with _ hl q
    rlinear [hl.2.2, q])
  exact ⟨u.phase, u.phase_grad.2⟩

theorem phase (h : l.Climate) (hx : Ev (¬ThinBox l.site b x))
    (ap : Ev (Aperture l.site b x)) (u : Pattern.Regular l b P.g P x) :
    SmoothJetAt β 1 P.Φ x ∧ 1 ≲[β] ‖grad P.Φ x‖ := by
  obtain ⟨base, st⟩ := raw h hx ap
  have full := sj_stitch (by ugrow [l.scale.a_sub]) base u.phase
  refine ⟨full, ?_⟩
  have d : SmoothJetAt β (a ^ 2) (grad (fun v => P.Φ v - ψ v)) x :=
    .pi fun i => u.phase.pd i
  have e : Ev (|‖grad P.Φ x‖ - ‖grad ψ x‖| ≤ ‖grad (fun v => P.Φ v - ψ v) x‖) := by
    filter_upwards [full.sm, base.sm] with _ p q
    have v : grad (fun v => P.Φ v - ψ v) x = grad P.Φ x - grad ψ x :=
      funext fun i => pd_fun_sub (p.differentiableAt (by simp)) (q.differentiableAt (by simp))
    rw [v]
    exact abs_norm_sub_norm_le _ _
  ugrow [st, e, d.val, l.scale.a_sub]

local notation "σ" => (fun v => x + v)

variable (l x) in
theorem frame : Reframe l id x σ σ where
  origin := .of_forall (by intro; simp)
  offset := by simpa using Encoding.offset β (0 : Hy X)
  aligns := .of_forall rfl

theorem center {f : Hy (X → E)} {c : Hy ℝ} (h : SmoothJetAt β c f x) :
    SmoothJetAt β c (f ∘ σ) 0 :=
  (frame l x).apply f h

theorem mount {φ : Hy (X → ℝ)} (p : SmoothJetAt β 1 φ x) :
    Mount k x 1 σ φ := by
  refine ⟨fun v => v - x, ?_⟩
  refine ⟨.of_forall one_pos, .refl _, ?_, (frame l x).origin, ?_, ?_, ?_, ?_, ?_, p.sm,
    center (Center.of_sj p).slope⟩
  · ugrow [l.scale.huge.one_lt]
  · exact .of_forall (.of_forall (by simp))
  · exact .of_forall (.of_forall (by simp))
  · exact .of_forall (contDiffAt_id.sub contDiffAt_const)
  · simpa using (frame l x).offset
  · simpa only [inv_one] using center (Center.of_sj (Encoding.offset β x)).slope

variable (o : Pattern.Outer l b (l.site.way.base b) P.g P x)
include o

theorem mean : MeanEstimate l b P σ := center o.mean

theorem hit (h : l.Climate) (hx : Ev (¬ThinBox l.site b x)) (ap : Ev (Aperture l.site b x)) :
    Chief l b P x 1 σ := by
  have u := o.regular ap
  obtain ⟨p, st⟩ := phase h hx ap u
  refine ⟨hit_env (mount p) (mean o) ?_ ?_, st, ?_⟩
  · simpa only [inv_one] using center u.amp
  · exact (frame l x).leading (by unfold weight; ugrow [l.scale.K_pos]) u.leading
  · ugrow [u.eik]

theorem quiet (ap : Ev (¬Aperture l.site b x)) (c : Hy ℝ) :
    Pattern.Dim l P id x c 0 := by
  have q := o.quiet (ap.mono fun h ac => h ac.aperture)
  constructor
  · intro θ
    apply JAt.zero.congr
    filter_upwards [q] with _ q
    filter_upwards [continuous_fst.continuousAt.eventually q.2] with v e
    simp [Pattern.oddFluc, e]
  · intro θ
    apply JAt.zero.congr
    filter_upwards [q] with _ q
    filter_upwards [continuous_fst.continuousAt.eventually q.2] with v e
    simp only [Pattern.evenFluc, id_eq, e, smul_add, ← add_smul, add_halves, one_smul, sub_self]

theorem miss (ap : Ev (¬Aperture l.site b x)) : Envelope l b P x 1 σ 0 0 :=
  miss_env (mount .zero) (mean o) ((frame l x).dim (.refl _) (quiet o ap _))

end Outer

theorem outside (h : l.Climate) (can : Pattern.Canon l b P) {x : Hy X}
    (hx : Ev (x ∈ Way.field ∧ ¬ThinBox l.site b x)) :
    Outside l b P x := by
  have o := (can.edge x (hx.mono And.left)).outer (hx.mono And.right)
  exact ⟨Outer.hit o h (hx.mono And.right), Outer.miss o⟩

/-! ## Preparations for the main theorems -/

open Matrix

theorem sliced_neg {m : ℕ} {G : Mat (m+1) (m+1)} (h : Sliced G) : G.det < 0 := by
  have adj : G.adjugate 0 0 = (sliceMetric G).det := by
    rw [adjugate_fin_succ_eq_det_submatrix]
    simp [sliceMetric]
  have n := h.inv_neg
  rw [inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, adj] at n
  refine inv_neg''.mp (neg_of_mul_neg_left n ?_)
  rw [← cholesky_spec h.sliceMetric_posDef, det_mul, det_transpose]
  exact mul_self_nonneg _

theorem psym_neg {v} (h : Reduced.Good v) : (Reduced.psym v).det < 0 := by
  let G := Reduced.psym v
  have s : Sliced G⁻¹ := by
    refine ⟨h.goodA.1.inv, ?_⟩
    rw [h.goodA.1.inv_inv, h.goodA.2]
    norm_num
  simpa [det_nonsing_inv] using sliced_neg s

local notation "Λ" => Budget.level 1
local notation "G" => Ten ℝ

/-- Near a level-one standard good state. -/
def Buoy (u : Hy G) : Prop :=
  ∃ v : Hy G, Ev (Reduced.Good v) ∧ NearStd 1 v u

namespace Buoy
open SmoothBranching.Extensions

open EAlg.Reduced
variable {u : Hy G} (h : Buoy u)
include h

theorem close {v : Hy G} (d : ‖v - u‖ ≺[Λ] 1) : Buoy v :=
  h.imp fun _ p => ⟨p.1, p.2.of_close (by simp only [dist_eq_norm]; exact d)⟩

theorem good : Ev (Good u) := by
  obtain ⟨_, g, n⟩ := h
  exact n.ev (.const _) (g.mono fun g => isOpen_good.mem_nhds g)

theorem smooth : SmoothJetAt Λ 1 psym u := by
  obtain ⟨_, g, n⟩ := h
  exact ⟨fun j => (n.nearJet (.const j) (.const _) (g.mono (psym_cd contDiffAt_id))).jet,
    fun _ => n.ev (.const _) (g.mono fun g =>
      (isOpen_good.eventually_mem g).mono fun _ => psym_cd contDiffAt_id)⟩

theorem det :
    Ev ((psym u).IsSymm ∧ (psym u).det < 0) ∧ 1 ≲[Λ] (psym u).det := by
  refine ⟨h.good.mono fun g => ⟨psym_sym _, psym_neg g⟩, ?_⟩
  obtain ⟨_, g, n⟩ := h
  have n := n.map (.const (fun v => (psym v).det)) (g.mono fun g =>
    (psym_diff g).continuousAt.matrix_det)
  exact (n.order_one (g.mono fun g => (psym_neg g).ne)).2

end Buoy

theorem separate {s : Site} (g : s.way.Good) {i z}
    (hi : s.has i ∧ b = i.origin ∧ ‖z‖ ≤ 0.2 ∧ Way.L < ‖z‖) :
    ¬ThinBox s b (s.way.chart i z) := by
  obtain ⟨hi, rfl, h, l⟩ := hi
  have hz := h.trans_lt (by norm_num : (0.2 : ℝ) < 0.21)
  rintro ⟨j, y, hj, o, k', e⟩
  have hy : ‖y‖ < 0.21 := k'.trans (by norm_num [Way.L])
  have p : Patch s.way i := ⟨g, hi⟩
  obtain rfl := g.tile_unique hi hj o (p.tile hz) (by rw [e]; exact Patch.tile ⟨g, hj⟩ hy)
  have d := congrArg (s.way.loc i) e
  rw [p.left hz, p.left hy] at d
  rw [d] at l
  exact l.not_ge (k'.le.trans (by norm_num [Way.L]))

/-! ## Applying the bank, and main theorems -/

section
variable [Bank.API] [Bank.SafeAPI]
variable {w : Theater} (h : w.Online) (b)

local notation "m" => w.site.mint
local notation "B" => w.site.way.base b

include h

theorem foundry : Foundry w.toLoc b := by
  have zero : Ev (∀ x ∈ Way.field, Bank.encode ((m).frame b x) 0 = B x) := by
    filter_upwards [h.safe.domain] with _ d x hx
    exact (Bank.Mint.Here.laws ⟨d, (show rad (sp x) < 0.138 from hx).le.trans
      (by norm_num)⟩).encode_zero
  have quoted (x : Hy X) (hx : Ev (x ∈ Way.field)) : Bank.Quote m b x :=
    h.safe.chamber b (hx.mono fun hx =>
      (show rad (sp x) < 0.138 from hx).le.trans (by norm_num))
  have well (x : Hy X) (hx : Ev (x ∈ Way.field)) : Buoy (B x) := by
    obtain ⟨v, g, n⟩ := ((quoted x hx).margin (u := 0)
      (by simp only [norm_zero]; ugrow [])).near_code
    refine ⟨v, g, n.congr ?_⟩
    filter_upwards [zero, hx] with _ e hx using e x hx
  exact {
    zero := zero
    echo := h.safe.echo.mono fun e x _ => e.echoes.frame b x
    clear x hx :=
      let q := quoted x hx
      ⟨q.frame.mono_budget w.level_le_sub, fun {v} hv =>
        (q.margin (by ugrow [hv, w.level_le_sub])).encoding.mono_budget w.level_le_sub⟩
    base x hx := (quoted x hx).base
    psym x hx _ hu := ((well x hx).close hu).smooth
    rawDet x hx := (well x hx).det
    anchored _ hi := (dais h.climate (hi.mono And.left)).choose_spec.anchored
    separate i z hi := by
      filter_upwards [h.climate.rig.good, hi] with _ g hi using separate g hi
  }

end

theorem wet [Bank.SpotAPI] {w : Theater} (h : w.Online)
    (i : Hy UnitID) (hi : Ev (w.site.has i)) :
    Ev (∃ f, w.site.way.Wet i f) := by
  filter_upwards [h.equipped, hi] with _ e hi using ⟨_, e.wet hi⟩

theorem canonical [Bank.API] [Bank.SafeAPI] : Canonical where
  canon _ h b _ := (foundry b h).canon
  bounds _ h b _ := (foundry b h).bounds

theorem radarTheory [Bank.SpotAPI] [Canonical] : RadarTheory where
  exists_radar w h b P can := ⟨_, radar h.climate can (Canonical.bounds w h b P can) (wet h)⟩

theorem envelopes [Bank.SpotAPI] : Envelopes where
  outside _ h _ _ can _ := outside h.climate can
  zoom _ h _ _ can i hi _ hc _ hy := by
    obtain ⟨_, d⟩ := dais h.climate (hi.mono And.left)
    exact magnified d (can.core i hi) (wet h _ (hi.mono And.left)) hc hy

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.Munx.canonical
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.Munx.radarTheory
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Control.Forward.Munx.envelopes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Munx
