module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus.Algebra

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Radar

[V] L4.1. Calibration of two phases and geometry at the focusing node.
The wave estimates use one chart adapted to both signs. Rather than also
introducing the "base radar" change of variables, we transport the base
phase, amplitude and operator through this same chart and estimate them
directly.

Three coordinate systems: Euler (native to the equation); local (fixed
node chart); radar. Under the packet hypotheses, assemble data into a
`Rig`:

* `front` is the change local to radar, inverse `back`.
* `Z` is radar to Euler, `T` Euler to radar. `jet`: jet of T pulled to radar.
* Work at hyperpoints in the halo of the node, measuring smoothness in
  spatially magnified charts (`Clear` = uniform bounds; `Soft` = subpower
  losses; `Frame` = also values near a fixed center).
* The rate of convergence we need for phase and packet data is a² with
  subpower losses. Cover all losses at once by using a fixed slightly larger
  bound α. `Point` records the relevant bounds; `point_on` gives a suitable α.
* In the exterior we take over the amplitudes `amp`, absorbing change in
  radial factor. Base phase `pole` is approximately (actual phase exactly)
  the corresponding cone.

All assertions here local, independent of cutoff to any zone of work.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow Ultra.JGrow

open WJ Ultra
open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ### Conormal estimates -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {W : Scale} {x : Hy X}

abbrev Lens (W : Scale) (b : Budget) (x : Hy X) :=
  Magnify (E := E) b 1 (rr W.K x) x

abbrev Clear (W : Scale) := Lens (E := E) W Budget.base
abbrev Soft (W : Scale) := Lens (E := E) W W.sub

lemma hz_one : Ev ((1 : ℝ) ≠ 0) := .of_forall one_ne_zero

lemma halo_iff : Halo x ↔ ‖x‖ ≺ 1 := by
  simp only [Halo, near_nhds_iff, dist_zero_right]

lemma Halo.small (h : Halo x) : ‖x‖ ≺ 1 := halo_iff.mp h

lemma Halo.rr (W : Scale) (h : Halo x) : rr W.K x ≺ 1 := by
  ugrow [h.small, radius_le x, W.K_sub, rr_size W x]

lemma Halo.rr_le (W : Scale) (h : Halo x) (b : Budget) :
    Focus.rr W.K x ≲[b] 1 := by ugrow [h.rr W]

lemma rr_radius (W : Scale) (x : Hy X) :
    radius x ≲ rr W.K x := by ugrow [rr_size W x, W.K_pos]

lemma rr_inv (W : Scale) (x : Hy X) :
    W.K⁻¹ ≲ rr W.K x := by ugrow [rr_size W x, W.K_pos]

lemma Lens.id (W : Scale) (h : Halo x) : Clear W x 1 (fun y => y) :=
  Magnify.of_sj (.id (by ugrow [h.small])) (by ugrow []) (h.rr_le W _)

variable {b : Budget} {A : Hy ℝ} {u : Hy (X → E)}

lemma Lens.smAt (h : Lens W b x A u) : Ev (ContDiffAt ℝ ∞ u x) :=
  h.cd hz_one (rr_ne W x)

lemma Lens.grad_est (h : Lens W b x A u) (hx : Halo x) :
    Lens W b x (A / rr W.K x) (grad u) :=
  h.grad hz_one (rr_ne W x) (hx.rr_le W _)

lemma Lens.hess_est (h : Lens W b x A u) (hx : Halo x) :
    Lens W b x (A / rr W.K x ^ 2) (hess u) :=
  h.hess hz_one (rr_ne W x) (hx.rr_le W _)

lemma Lens.center (W : Scale) (x : Hy X) :
    Ev (zoom 1 (rr W.K x) x 0 = x) := .of_forall (zoom_zero ..)

lemma Lens.apply_sj (h : Lens W b x 1 u) {f : Hy (E → F)}
    (hf : SmoothJetAt b A f (u x)) :
    Lens W b x A (fun y => f (u y)) := by
  refine h.comp_left ?_
  simp only [zoom_zero]
  exact hf

lemma Lens.spatial (W : Scale) (x : Hy X) :
    Clear W x (rr W.K x) sp :=
  Magnify.sp 1 (by ugrow [rr_radius W x, size_radius x])

lemma near_of_small {G : Type*} [NormedAddCommGroup G] {z y : Hy G} {p : G}
    (hz : Near (𝓝 p) z) (h : ‖y - z‖ ≺ 1) : Near (𝓝 p) y :=
  hz.trans_dist (near_zero_iff.mpr (by simpa only [dist_eq_norm'] using h))

variable {P I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype I]

/-- Inputs for the wave estimates near a node. -/
structure Rig (W : Scale) (C : Context P I) where
  y : Hy (X → P)
  u : Hy (X → I → ℝ)
  d : Hy (Profiles I)
  ok : C.OK
  goodAt : ∀ x : Hy X, Halo x → Profiles.GoodAt W C y u d x

variable {C : Context P I}

namespace Rig

variable (D : Rig W C)

/-! ### Fixing a bound for the slow data

For estimates uniform in the family (without sub-power losses), it is useful
to fix a single small bound `α` for all conormal errors of order `a²`. We do
this on an arbitrary internal subset of the halo. -/

def dy : Hy (X → P) := fun x => D.y (C.χ x) - C.baseY (C.χ x)
def du : Hy (X → I → ℝ) := fun x => D.d.mean (C.χ x) - C.baseU (C.χ x)
def dφ (i : Bool) : Hy (X → ℝ) := fun x => D.d.φ i (C.χ x) - C.ψ i (C.χ x)

structure Firm (α : Hy ℝ) (x : Hy X) : Prop where
  halo : Halo x
  pos : Ev (0 < α)
  size : α ≐[W.sub] W.a ^ 2
  param : Clear W x α D.dy
  mean : Clear W x α D.du
  phase : Profiles.Exterior W x → ∀ i, Clear W x (α * radius x) (D.dφ i)

end Rig

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma Profiles.Conorm.soft {f : Hy (X → E)}
    (h : Profiles.Conorm W C x A f) : Soft W x A (fun y => f (C.χ y)) := by
  have g : Magnify W.sub 1 (W.K⁻¹ + radius x) x A (fun y => f (C.χ y)) := h
  have d := rr_size W x
  exact g.shrink hz_one (by ugrow [d, W.K_pos]) (by ugrow []) (by ugrow [d, W.K_pos])

namespace Rig

private abbrev Seal (k : ℕ) (K : ℝ) (x : X) (f : X → E) (A : ℝ) :=
  jnorm k (fun y => f (zoom 1 (rr K x) x y)) 0 ≤ |K ^ (1/(k+1) : ℝ) * A|

private lemma seals (h : Soft W x A u) (k : ℕ) : Ev (Seal k W.K x u A) := by
  filter_upwards [W.sub_iff.mp (h.jet k).bound (1/(k+1)) (by positivity), W.K_pos] with i e p
  exact (le_abs_self _).trans (by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos p _)]
    exact e)

private lemma clear_of_seal (h : Soft W x A u) {k : Hy ℕ} (hk : Near atTop k)
    (e : Ev (Seal k W.K x u A)) :
    Clear W x (W.K ^ (1/(k+1) : ℝ) * A) u := by
  refine ⟨fun n => ⟨(h.jet n).cd, ?_⟩, fun _ => h.sm⟩
  have g := (e.and (near_atTop.mp hk n)).mono fun p => (jnorm_mono p.2).trans p.1
  have p : Ev (0 ≤ jnorm n (fun y => u (zoom 1 (rr W.K x) x y)) 0) :=
    .of_forall (jnorm_nonneg ..)
  ugrow [p, g]

lemma firm_on (D : Rig W C) (mask : Hy (X → Prop))
    (h : ∀ x : Hy X, Ev (mask x) → Halo x) :
    ∃ α : Hy ℝ, ∀ x : Hy X, Ev (mask x) → D.Firm α x := by
  let pred : Hy (ℕ → Prop) := fun n => ∀ x, mask x →
    Seal n W.K x D.dy (W.a ^ 2) ∧ Seal n W.K x D.du (W.a ^ 2) ∧
      (Real.log W.K < W.K * radius x →
        Seal n W.K x (D.dφ true) (W.a ^ 2 * radius x) ∧
        Seal n W.K x (D.dφ false) (W.a ^ 2 * radius x))
  obtain ⟨k, hk, g⟩ := overspill pred fun n => ev_forall.mpr fun x => ev_imp.mpr fun hx => by
    have y := D.goodAt x (h x hx)
    refine (seals y.param.soft n).and ((seals y.mean.soft n).and (ev_imp.mpr fun e => ?_))
    exact (seals ((y.outer e).phase true).soft n).and (seals ((y.outer e).phase false).soft n)
  have same : W.K ^ (1/(k+1) : ℝ) ≐[W.sub] 1 := by
    constructor
    · apply W.sub_iff.mpr
      intro ε hp
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
      filter_upwards [near_atTop.mp hk n, W.huge.one_lt] with i a b
      have p : 0 < W.K := zero_lt_one.trans b
      rw [abs_of_pos (Real.rpow_pos_of_pos p _), abs_one, mul_one]
      exact Real.rpow_le_rpow_of_exponent_le b.le ((show 1/(k+1:ℝ) ≤ 1/(n+1:ℝ) by
        gcongr).trans hn.le)
    · have a : Ev (1 ≤ W.K ^ (1/(k+1):ℝ)) := by
        filter_upwards [W.huge.one_lt] with i p
        exact Real.one_le_rpow p.le (by positivity)
      ugrow [a]
  refine ⟨W.K ^ (1/(k+1):ℝ) * W.a^2, fun x hx => ?_⟩
  have y := D.goodAt x (h x hx)
  have z := (g.and hx).mono fun p => p.1 x p.2
  refine ⟨h x hx, ?_, by ugrow [same], clear_of_seal y.param.soft hk z.left,
    clear_of_seal y.mean.soft hk z.right.left, fun e i => ?_⟩
  · filter_upwards [W.K_pos, W.a_pos]; intros; positivity
  · simp only [mul_assoc]
    have zi := (z.right.right.and e).mono fun p => p.1 p.2
    apply clear_of_seal ((y.outer e).phase i).soft hk
    cases i
    · exact zi.right
    · exact zi.left

lemma firm (D : Rig W C) (hx : Halo x) : ∃ α : Hy ℝ, D.Firm α x := by
  obtain ⟨α, h⟩ := D.firm_on (fun y => x = y) (fun _ e => Near.congr hx e)
  exact ⟨α, h x (.of_forall rfl)⟩

/-! ### Core splice -/

variable {D : Rig W C} {α : Hy ℝ}

lemma Firm.small (h : D.Firm α x) : α ≺ 1 := by ugrow [W.a_sub, h.size]

end Rig

def pit (W : Scale) : Hy ℝ := 2 * Real.log W.K / W.K

lemma pit_pos (W : Scale) : Ev (0 < pit W) := by
  unfold pit; ugrow [W.log_pos, W.K_pos]

lemma core_of_inner (h : ¬ Profiles.Exterior W x) :
    Ev (radius x < pit W) := by
  filter_upwards [ev_not.mpr h, W.log_pos, W.K_pos] with i e l k
  apply (lt_div_iff₀ k).mpr
  rw [mul_comm]
  exact (not_lt.mp e).trans_lt (by linarith only [l])

lemma pit_mag (W : Scale) (x : Hy X) : Clear W x 1 (shell (pit W)) := by
  apply mag_shell _ (pit_pos W)
  unfold pit
  ugrow [rr_size W x, W.K_pos, W.huge.log.one_lt]

lemma Profiles.Exterior.top (e : Profiles.Exterior W x) :
    Ev (2 * W.K⁻¹ < radius x) := by
  unfold Profiles.Exterior at e
  ugrow [e, W.K_pos, W.log_pos, W.huge.log.one_strict]

lemma Profiles.Exterior.rad_pos (e : Profiles.Exterior W x) :
    Ev (0 < radius x) := by ugrow [e.top, W.K_pos]

lemma Profiles.Exterior.rr_eq (e : Profiles.Exterior W x) :
    Ev (rr W.K x = radius x) :=
  (e.top.and W.K_pos).mono fun p => rr_large p.2 p.1.le

lemma Profiles.Exterior.rr_le (e : Profiles.Exterior W x) (b : Budget) :
    rr W.K x ≲[b] radius x := by ugrow [e.rr_eq]

lemma Exterior.ex (e : Exterior W x) : Profiles.Exterior W x := by
  unfold Profiles.Exterior
  unfold Exterior at e
  ugrow [e, W.log_pos, W.huge.log.one_strict]

namespace Rig
open SmoothBranching.Extensions

def err (D : Rig W C) (i : Bool) : Hy (X → ℝ) :=
  fun x => D.d.φ i (C.χ x) - cone i x

def slide (D : Rig W C) : Hy (X → X) :=
  fun x => shell (pit W) x • tx ((D.err true x + D.err false x)/2)
    (((D.err true x - D.err false x)/2) • dir (sp x))

def front (D : Rig W C) : Hy (X → X) := fun x => x + D.slide x

variable {D : Rig W C} {α : Hy ℝ}

lemma Firm.err (h : D.Firm α x) (e : Profiles.Exterior W x) (i : Bool) :
    Clear W x (rr W.K x * (rr W.K x + α)) (D.err i) := by
  have g : Magnify Budget.base 1 (radius x) x (radius x ^ 2)
      (fun y => C.ψ i (C.χ y) - cone i y) :=
    D.ok.cone x h.halo e.rad_pos i
  have g' := g.shrink hz_one (by ugrow [e.rad_pos]) (show 1 ≲[Budget.base] 1 by ugrow [])
    (e.rr_le _)
  refine Magnify.local_eq (u := fun y => D.dφ i y + (C.ψ i (C.χ y) - cone i y))
    (by fjgrow [g', h.phase e i, h.pos, e.rr_eq, e.rad_pos]) ?_
  exact .of_forall (.of_forall fun y => by simp [dφ, Rig.err])

lemma Firm.slide (h : D.Firm α x) :
    Clear W x (rr W.K x * (rr W.K x + α)) D.slide := by
  by_cases e : Profiles.Exterior W x
  · unfold Rig.slide
    fjgrow [pit_mag W x, h.err e true, h.err e false, mag_dir 1 e.rad_pos (e.rr_le Budget.base)]
  · refine Magnify.local_eq (u := fun _ => 0) JAt.zero ?_
    filter_upwards [core_of_inner e, pit_pos W] with i e p
    filter_upwards [(continuous_radius.tendsto x).eventually (gt_mem_nhds e)] with y q
    rw [Rig.slide, shell_zero p q.le, zero_smul]

lemma Firm.front (h : D.Firm α x) : Clear W x 1 D.front := by
  unfold Rig.front
  fjgrow [Lens.id W h.halo, h.slide, h.halo.rr W, h.small]

lemma Firm.slide_grad (h : D.Firm α x) :
    Clear W x (rr W.K x + α) (grad D.slide) :=
  (h.slide.grad_est h.halo).mono (by ugrow [])

lemma slide_tends (D : Rig W C) : TendsCAt 1 uf (@D.slide) 0 0 := by
  refine .of_near_jet contDiffAt_const fun x hx => ?_
  obtain ⟨α, h⟩ := D.firm hx
  refine ⟨h.slide.smAt.mono (fun d => d.of_le (by decide)), fun k hk => ?_⟩
  simp only [iteratedFDeriv_zero, Pi.zero_apply, near_nhds_iff, dist_zero_right]
  have k1 : k ≤ 1 := by exact_mod_cast hk
  rcases k with _ | (_|_)
  · simp only [norm_iteratedFDeriv_zero]
    ugrow [h.slide.value, h.halo.rr W, h.small]
  · change ‖iteratedFDeriv ℝ 1 D.slide x‖ ≺ 1
    simp only [norm_iteratedFDeriv_one]
    have e : Ev (‖fderiv ℝ D.slide x‖ ≤ 4 * ‖grad D.slide x‖) := by
      apply Ev.of_forall; intro i
      apply (norm_fderiv_le_sum_pd _ _).trans
      simpa using! Finset.sum_le_sum (s := Finset.univ) (fun j _ => norm_le_pi_norm (grad D.slide x) j)
    ugrow [h.slide_grad.value, h.halo.rr W, h.small, e]
  · omega

lemma front_tends (D : Rig W C) : TendsCAt 1 uf (@D.front) id 0 := by
  simpa only [Pi.zero_apply, add_zero] using! contDiffAt_id.tendsCAt.add D.slide_tends

lemma front_halo (D : Rig W C) (hx : Halo x) : Halo (D.front x) :=
  D.front_tends.near hx

lemma inv_exists (D : Rig W C) :
    ∃ g : Hy (X → X), ∀ x : Hy X, Halo x →
      Halo (g x) ∧ Ev (ContDiffAt ℝ 1 g x ∧ g (D.front x) = x ∧ D.front (g x) = x) := by
  obtain ⟨g, g₀, h, left, l, right, -⟩ := D.front_tends.exists_inverse le_rfl (by
    rw [fderiv_id]
    exact ⟨.refl .., rfl⟩)
  let g' : Hy (X → X) := g inferInstance
  refine ⟨g', fun x hx => ⟨?_, (h.ev_contDiffAt hx (by decide)).and ?_⟩⟩
  · have y := h.near hx
    rw [l.self_of_nhds] at y
    exact y
  exact ((eventually_prod_near (fun x => g' (D.front x) = x)).mp left x hx).and
    ((eventually_prod_near (fun x => D.front (g' x) = x)).mp right x hx)

def back (D : Rig W C) : Hy (X → X) := D.inv_exists.choose

lemma back_halo (D : Rig W C) (hx : Halo x) : Halo (D.back x) :=
  (D.inv_exists.choose_spec _ hx).1

lemma inv (D : Rig W C) (hx : Halo x) :
    Ev (ContDiffAt ℝ 1 D.back x ∧ D.back (D.front x) = x ∧ D.front (D.back x) = x) :=
  (D.inv_exists.choose_spec _ hx).2

end Rig

lemma germ_of_near {G : Type*} [PseudoMetricSpace G] {p : G} {P : Hy (G → Prop)}
    (h : ∀ x : Hy G, Near (𝓝 p) x → Ev (P x)) {x : Hy G} (hx : Near (𝓝 p) x) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  obtain ⟨s, hs, g⟩ := exists_set_of_near P h
  filter_upwards [g, hx.ev (eventually_eventually_nhds.mpr hs)] with i g e
  exact e.mono fun y hy => g y hy

namespace Rig

lemma germ_inv (D : Rig W C) (hx : Halo x) :
    Ev (∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 D.back y ∧
      D.back (D.front y) = y ∧ D.front (D.back y) = y) := by
  apply germ_of_near _ hx
  exact fun _ => D.inv

def shift (D : Rig W C) : Hy (X → ℝ) :=
  fun x => shell (pit W) x * ((D.err true x - D.err false x)/2)

variable (D : Rig W C)

lemma polar (hx : Halo x) :
    Ev (radius (D.front x) = radius x + D.shift x ∧
      dir (sp (D.front x)) = dir (sp x) ∧ |D.shift x| ≤ radius x / 2) := by
  by_cases e : Profiles.Exterior W x
  · obtain ⟨α, h⟩ := D.firm hx
    have p : Ev (|D.shift x| ≤ radius x / 2) := by
      unfold shift
      ugrow [(h.err e true).value, (h.err e false).value, h.halo.rr W, h.small,
        (pit_mag W x).value, e.rr_eq, e.rad_pos]
    filter_upwards [p, e.rad_pos] with i p r
    have q : 0 < radius x + D.shift x := by linarith only [r, (abs_le.mp p).1]
    have u : sp (D.front x) = (radius x + D.shift x) • dir (sp x) := by
      rw [add_smul, radius, rad_smul_dir, shift, mul_smul]
      ext
      simp only [front, slide, sp, Pi.add_apply, Pi.smul_apply, tx_succ]
    change rad (sp _) = _ ∧ _
    rw [u, rad_smul, rad_dir (radius_pos.mp r), mul_one, abs_of_pos q, dir_smul q, dir_dir]
    exact ⟨rfl, rfl, p⟩
  filter_upwards [core_of_inner e, pit_pos W] with i e p
  simp [front, slide, shift, shell_zero p e.le]
  exact div_nonneg (radius_nonneg _) (by norm_num)

lemma polar_back (hx : Halo x) :
    Ev (radius x ≤ 2 * radius (D.back x) ∧ radius (D.back x) ≤ 2 * radius x ∧
      radius x = radius (D.back x) + D.shift (D.back x) ∧
      dir (sp x) = dir (sp (D.back x))) := by
  filter_upwards [D.polar (D.back_halo hx), D.inv hx] with i p e
  rw [e.2.2] at p
  exact ⟨by linarith only [p.1, (abs_le.mp p.2.2)],
    by linarith only [p.1, (abs_le.mp p.2.2)], p.1, p.2.1⟩

lemma rr_back (hx : Halo x) : rr W.K (D.back x) ≐ rr W.K x := by
  have p := D.polar_back hx
  ugrow [p.left, p.right.left, rr_size W (D.back x), rr_size W x, W.K_pos]

lemma outer_back (hx : Halo x) (e : Exterior W x) :
    Profiles.Exterior W (D.back x) ∧ Ev (2 * pit W < radius (D.back x)) := by
  unfold Profiles.Exterior pit
  unfold Exterior at e
  constructor <;> ugrow [e, (D.polar_back hx).left, W.log_pos, W.huge.log.one_strict, W.K_pos]

lemma calibrate (hx : Halo x) (e : Exterior W x) :
    Ev (∀ i, D.d.φ i (C.χ (D.back x)) = cone i x) := by
  filter_upwards [D.inv hx, D.polar_back hx, (D.outer_back hx e).2, pit_pos W] with j g p r h
  have t := congrFun g.2.2 0
  have q := p.2.2.1
  simp only [front, slide, shift, Pi.add_apply, shell_one h r.le,
    one_smul, tx_zero, one_mul, err, cone, sign] at t q
  rintro (_|_) <;> simp [cone, sign] at t q ⊢ <;> linarith only [t, q]

end Rig

lemma germ_outer {P : Hy (X → Prop)}
    (h : ∀ x : Hy X, Halo x → Exterior W x → Ev (P x))
    (hx : Halo x) (e : Exterior W x) : Ev (∀ᶠ y in 𝓝 x, P y) := by
  have m := germ_of_near (P := fun y => Real.log W.K ^ 2 < W.K * radius y → P y)
    (fun y hy => ev_imp.mpr (h y hy)) hx
  unfold Exterior at e
  filter_upwards [m, e] with i g p
  filter_upwards [g, ((continuous_const.mul continuous_radius).tendsto x).eventually
    (lt_mem_nhds p)] with y h e
  exact h e

lemma Rig.phase_germ (D : Rig W C) (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Ev ((fun y => D.d.φ i (C.χ (D.back y))) =ᶠ[𝓝 x] cone i) := by
  exact germ_outer (P := fun y => D.d.φ i (C.χ (D.back y)) = cone i y)
    (fun _ hy e => (D.calibrate hy e).mono fun h => h i) hx e

/-! ### Inverting in magnified coordinates -/

section
variable [CompleteSpace E]

lemma regular_inverse {f g : E → E} {z : E} (h : ContDiffAt ℝ ∞ f z)
    (hd : (fderiv ℝ f z).IsInvertible) (hg : ∀ᶠ y in 𝓝 z, g (f y) = y) :
    ContDiffAt ℝ ∞ g (f z) ∧ ∀ᶠ w in 𝓝 (f z), HasFDerivAt g (fderiv ℝ f (g w)).inverse w := by
  have ei := (h.fderiv_right (m := ∞) (by decide)).continuousAt.tendsto.eventually
    (ContinuousLinearEquiv.isOpen.mem_nhds hd)
  obtain ⟨_, eq⟩ := hd
  have hs := h.hasStrictFDerivAt (by decide)
  rw [← eq] at hs
  constructor
  · exact (h.to_localInverse hs.hasFDerivAt (by decide)).congr_of_eventuallyEq
      (hs.localInverse_unique hg)
  rw [← hs.map_nhds_eq_of_equiv, eventually_map]
  filter_upwards [ei, (h.of_le (m := 1) (by decide)).eventually (by decide),
    eventually_eventually_nhds.mpr hg] with y iy hy gy
  obtain ⟨_, e⟩ := iy
  have d := hy.hasStrictFDerivAt (by decide)
  rw [← e] at d
  rw [gy.self_of_nhds, ← e, ContinuousLinearMap.inverse_equiv]
  exact (d.to_local_left_inverse gy).hasFDerivAt

lemma sj_inverse {f g : Hy (E → E)} (h : SmoothJetAt Budget.base 1 f 0)
    (hf : Ev (f 0 = 0)) (hd : Near (𝓝 (ContinuousLinearMap.id ℝ E)) (fderiv ℝ f 0))
    (hg : Ev (∀ᶠ y in 𝓝 0, g (f y) = y)) : SmoothJetAt Budget.base 1 g 0 := by
  have hi := ContinuousLinearEquiv.isOpen.mem_nhds
    (show (ContinuousLinearMap.id ℝ E).IsInvertible from ⟨.refl .., rfl⟩)
  have hv : Ev (g 0 = 0) := by
    filter_upwards [hf, hg] with _ a b
    simpa only [a] using b.self_of_nhds
  have hb : ‖g 0‖ ≲[Budget.base] 1 := by
    have p := hv.mono fun e => (congrArg norm e).trans norm_zero
    ugrow [p]
  have p : Ev (ContDiffAt ℝ ∞ g 0 ∧
      ∀ᶠ w in 𝓝 0, HasFDerivAt g (fderiv ℝ f (g w)).inverse w) := by
    filter_upwards [h.sm, hf, hg, hd.mem hi] with _ a b c d
    simpa only [b] using regular_inverse a d c
  have v := h.fderiv.comp_left (g := ContinuousLinearMap.inverse) (JAt.of_near
    (Filter.mem_of_superset hi (fun _ e => ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n := ∞) e))
    hd)
  refine ⟨fun k => ?_, fun _ => p.left⟩
  induction k with
  | zero => exact .of_order_zero (p.left.mono fun h => h.of_le (by decide)) hb
  | succ k ih =>
    exact .of_hasFDerivAt (ih.comp_left ((v.jet k).congr_point (hv.mono Eq.symm)) (.const _))
      hb p.right

end

lemma sj_small_inverse {e g : Hy (X → X)} (h : SmoothJetAt Budget.base A e 0)
    (he : Ev (e 0 = 0)) (hs : A ≺ 1)
    (hg : Ev (∀ᶠ y in 𝓝 0, g (y + e y) = y)) : SmoothJetAt Budget.base 1 g 0 := by
  refine sj_inverse (f := fun y => y + e y) (by jgrow [sj_id_zero X, h, hs])
    (he.mono fun p => by simp [p]) ?_ hg
  rw [near_nhds_iff]
  have a := h.sm.mono fun s => fderiv_fun_add differentiableAt_fun_id
    (s.differentiableAt (by decide))
  simp only [fderiv_fun_id] at a
  have p := a.mono fun a => (congrArg (fun L => dist L (ContinuousLinearMap.id ℝ X)) a).trans
    (by rw [dist_eq_norm, add_sub_cancel_left])
  ugrow [p, h.fderiv.val, hs]

namespace Rig
variable (D : Rig W C)

/-- Change under magnification, common radius set by the point before pushing. -/
private lemma back_scaled (hx : Halo x) :
    SmoothJetAt Budget.base 1
      (fun v => unzoom 1 (rr W.K (D.back x)) (D.back x)
        (D.back (zoom 1 (rr W.K (D.back x)) x v))) 0 := by
  let z : Hy X := D.back x
  let R : Hy ℝ := rr W.K z
  obtain ⟨α, h⟩ := D.firm (x := z) (D.back_halo hx)
  let e : Hy (X → X) :=
    fun v => unzoom 1 R (D.slide z) (D.slide (zoom 1 R z v))
  change SmoothJetAt Budget.base 1 (fun v => unzoom 1 R z (D.back (zoom 1 R x v))) 0
  have se : SmoothJetAt Budget.base (R + α) e 0 := by
    unfold e unzoom R
    fjgrow [h.slide, h.slide.value, h.halo.rr W]
  refine sj_small_inverse se (.of_forall (by simp [e]))
    (by unfold R; ugrow [h.halo.rr W, h.small]) ?_
  filter_upwards [D.germ_inv h.halo, D.inv hx, rr_ne W z] with i gz gx r
  change R ≠ 0 at r
  have t := (cd_zoom (n := 1) 1 R z).continuous.tendsto 0
  rw [zoom_zero] at t
  have fx : z + D.slide z = x := gx.2.2
  filter_upwards [t.eventually gz] with v hv
  have a : zoom 1 R x (v + e v) = D.front (zoom 1 R z v) := by
    conv_lhs => arg 3; rw [← fx]
    ext j
    rw [zoom_apply, front, Pi.add_apply, Pi.add_apply, Pi.add_apply, zoom_apply]
    unfold e
    rw [mul_add, unzoom_apply, mul_div_cancel₀ _ (factor_ne one_ne_zero r _)]
    abel
  rw [a, hv.2.1, unzoom_zoom one_ne_zero r]

lemma carry (hx : Halo x) (h : Lens W b (D.back x) A u) :
    Lens W b x A (fun y => u (D.back y)) := by
  have g : Magnify b 1 (rr W.K (D.back x)) x A (fun y => u (D.back y)) :=
    h.via_unzoom hz_one (rr_ne W _) (.of_forall (by simp))
      ((D.back_scaled hx).mono_budget (Budget.base_le _))
  exact g.shrink hz_one (rr_ne W _) (by ugrow []) (by ugrow [D.rr_back hx])

lemma clear_back (hx : Halo x) : Clear W x 1 D.back :=
  D.carry hx (Lens.id W (D.back_halo hx))

/-! ### Working points -/

/-- A working radar point. -/
structure Point (α : Hy ℝ) (x : Hy X) : Prop where
  halo : Halo x
  local_data : D.Firm α (D.back x)

lemma point_on (mask : Hy (X → Prop)) (h : ∀ x : Hy X, Ev (mask x) → Halo x) :
    ∃ α : Hy ℝ, ∀ x : Hy X, Ev (mask x) → D.Point α x := by
  obtain ⟨α, g⟩ := D.firm_on (fun z => ∃ x, mask x ∧ D.back x = z) (by
    intro z hz
    obtain ⟨x, e⟩ := ev_exists.mp hz
    exact Near.congr (D.back_halo (h x e.left)) e.right)
  exact ⟨α, fun x hx => ⟨h x hx, g _ (hx.mono fun p => ⟨x, p, rfl⟩)⟩⟩

lemma point (hx : Halo x) : ∃ α : Hy ℝ, D.Point α x := by
  obtain ⟨α, h⟩ := D.firm (D.back_halo hx)
  exact ⟨α, hx, h⟩

end Rig

section

/-- Data that are smooth jet bounded and whose value is near a fixed
point. For working with fixed smooth functions. -/
structure Framed (b : Budget) (c : F) (u : Hy (E → F)) : Prop where
  jet : SmoothJetAt b 1 u 0
  near : Near (𝓝 c) (u 0)

abbrev Frame (W : Scale) (x : Hy X) (c : F) (u : Hy (X → F)) :=
  Framed Budget.base c (fun y => u (zoom 1 (rr W.K x) x y))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {c : F} {f g : Hy (E → F)}

def SmoothNear (c : F) (v : F → G) : Prop :=
  ∀ᶠ y in 𝓝 c, ContDiffAt ℝ ∞ v y

lemma SmoothNear.comp {c : E} {u : E → F} {v : F → G}
    (hv : SmoothNear (u c) v) (hu : SmoothNear c u) :
    SmoothNear c (fun y => v (u y)) := by
  filter_upwards [hu, hu.self_of_nhds.continuousAt.eventually hv] with y h g
  exact g.fun_comp y h

namespace Framed

lemma then_apply {v : F → G} (hf : Framed b c f) (hv : SmoothNear c v) :
    Framed b (v c) (fun y => v (f y)) :=
  ⟨hf.jet.comp_left (.of_near hv hf.near), hf.near.map hv.self_of_nhds.continuousAt⟩

lemma pair {v : Hy (E → G)} {d : G} (hf : Framed b c f) (hv : Framed b d v) :
    Framed b (c, d) (fun y => (f y, v y)) :=
  ⟨hf.jet.prodMk hv.jet, hf.near.prodMk hv.near⟩

lemma small (hA : A ≺[b] 1) (hf : SmoothJetAt b A f 0) :
    Framed b 0 f := by
  refine ⟨hf.mono (by ugrow [hA]), ?_⟩
  simp only [near_nhds_iff, dist_zero_right]
  ugrow [hf.val, hA]

lemma perturb (hg : Framed b c g) (hA : A ≺[b] 1)
    (hfg : SmoothJetAt b A (fun y => f y - g y) 0) : Framed b c f := by
  refine ⟨?_, near_of_small hg.near (by ugrow [hA, hfg.val])⟩
  simpa only [sub_add_cancel] using (small hA hfg).jet.add hg.jet

end Framed

variable {d : G} {g : Hy (E → F × G)}

lemma Framed.left (h : Framed b (c, d) g) :
    Framed b c (fun y => (g y).1) :=
  ⟨h.jet.fst, h.near.map continuous_fst.continuousAt⟩

lemma Framed.right (h : Framed b (c, d) g) :
    Framed b d (fun y => (g y).2) :=
  ⟨h.jet.snd, h.near.map continuous_snd.continuousAt⟩

lemma Frame.clear {u : Hy (X → F)} (h : Frame W x c u) :
    Clear W x 1 u := h.jet

lemma Frame.close {u : Hy (X → F)} (h : Frame W x c u) :
    Near (𝓝 c) (u x) := by simpa only [zoom_zero] using h.near

lemma Frame.mk {u : Hy (X → F)} (h : Clear W x 1 u)
    (g : Near (𝓝 c) (u x)) : Frame W x c u :=
  ⟨h, by simpa only [zoom_zero]⟩

lemma Frame.self (W : Scale) (hx : Halo x) :
    Frame W x 0 (fun y => y) :=
  .mk (Lens.id W hx) hx

lemma Frame.map {u : Hy (X → F)} {v : F → G} (h : Frame W x c u) (hv : SmoothNear c v) :
    Frame W x (v c) (fun y => v (u y)) := h.then_apply hv

end

section
variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
variable {f g : Hy (E → G)} {c : G} {v : G → H}

lemma Framed.change_est (hf : Framed b c f) (hg : Framed b c g) (hv : SmoothNear c v)
    (hfg : SmoothJetAt b A (fun y => f y - g y) 0) :
    SmoothJetAt b A (fun y => v (f y) - v (g y)) 0 :=
  ⟨AllJetAt.comp_sub_of_near hfg.jet hf.jet.jet hg.jet.jet hv.self_of_nhds hf.near hg.near,
    fun _ => ((hf.then_apply hv).jet.sub (hg.then_apply hv).jet).sm⟩

lemma Frame.compare {f g : Hy (X → G)}
    (hf : Frame W x c f) (hg : Frame W x c g) (hv : SmoothNear c v)
    (hfg : Clear W x A (fun y => f y - g y)) :
    Clear W x A (fun y => v (f y) - v (g y)) :=
  hf.change_est hg hv hfg

end

section
variable {v : Hy (X → E)}

lemma cd_two {x : X} {u : X → E} (h : ContDiffAt ℝ ∞ u x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y :=
  (h.of_le (by decide)).eventually (by decide)

lemma j2_sub_germ (hu : Ev (ContDiffAt ℝ ∞ u x)) (hv : Ev (ContDiffAt ℝ ∞ v x)) :
    Ev (∀ᶠ y in 𝓝 x, j2 u y - j2 v y = j2 (fun z => u z - v z) y) := by
  filter_upwards [hu, hv] with i hu hv
  filter_upwards [cd_two hu, cd_two hv] with y h g
  exact (Laser.j2_sub h g).symm

lemma Lens.grad_sub (h : Lens W b x A (fun y => u y - v y)) (hx : Halo x)
    (hu : Ev (ContDiffAt ℝ ∞ u x)) (hv : Ev (ContDiffAt ℝ ∞ v x)) :
    Lens W b x (A / rr W.K x) (fun y => grad u y - grad v y) :=
  (h.grad_est hx).local_eq ((j2_sub_germ hu hv).mono fun e =>
    e.mono fun _ k => congrArg (·.1.2) k)

lemma Lens.hess_sub (h : Lens W b x A (fun y => u y - v y)) (hx : Halo x)
    (hu : Ev (ContDiffAt ℝ ∞ u x)) (hv : Ev (ContDiffAt ℝ ∞ v x)) :
    Lens W b x (A / rr W.K x ^ 2) (fun y => hess u y - hess v y) :=
  (h.hess_est hx).local_eq ((j2_sub_germ hu hv).mono fun e =>
    e.mono fun _ k => congrArg (·.2) k)

end

lemma SmoothNear.j2 {v : X → E} {p : X} (h : SmoothNear p v) :
    SmoothNear p (WJ.j2 v) :=
  h.mono fun _ s => j2_cd s (by decide)

lemma SmoothNear.grad {v : X → E} {p : X} (h : SmoothNear p v) :
    SmoothNear p (grad v) :=
  h.j2.mono fun _ s => s.fst.snd

lemma SmoothNear.hess {v : X → E} {p : X} (h : SmoothNear p v) :
    SmoothNear p (hess v) :=
  h.j2.mono fun _ s => s.snd

/-! ### From radar to Euler -/

lemma Context.OK.local_sm (h : C.OK) : SmoothNear 0 C.χ :=
  h.local_chart.mono fun _ e => e.1

lemma Context.OK.euler_sm (h : C.OK) : SmoothNear C.node C.κ :=
  h.euler_chart.mono fun _ e => e.1

lemma Context.OK.euler_near (h : C.OK) {z : Hy X} (hz : Near (𝓝 C.node) z) :
    Halo (C.κ z) := by
  have e : C.κ C.node = 0 := h.local_chart.self_of_nhds.2
  unfold Halo; rw [← e]
  exact hz.map h.euler_sm.self_of_nhds.continuousAt

namespace Rig
variable (D : Rig W C) {z : Hy X}

def Z : Hy (X → X) := fun x => C.χ (D.back x)

def T : Hy (X → X) := fun z => D.front (C.κ z)

/-- Jet of the Euler-to-radar transformation, evaluated at radar points. -/
def jet : Hy (X → Jet2 X) := fun x => j2 D.T (D.Z x)

lemma back_frame (hx : Halo x) : Frame W x 0 D.back :=
  .mk (D.clear_back hx) (D.back_halo hx)

lemma chart (hx : Halo x) : Frame W x C.node D.Z :=
  (D.back_frame hx).map D.ok.local_sm

lemma chart_near (hx : Halo x) : Near (𝓝 C.node) (D.Z x) :=
  (D.chart hx).close

lemma chart_sm (hx : Halo x) : Ev (ContDiffAt ℝ ∞ D.Z x) :=
  (D.chart hx).clear.smAt

lemma push_halo (hz : Near (𝓝 C.node) z) : Halo (D.T z) :=
  D.front_halo (D.ok.euler_near hz)

lemma push_sm (hz : Near (𝓝 C.node) z) : Ev (ContDiffAt ℝ ∞ D.T z) := by
  obtain ⟨α, h⟩ := D.firm (D.ok.euler_near hz)
  filter_upwards [h.front.smAt, hz.ev D.ok.euler_sm] with i f g
  exact f.fun_comp z g

lemma chart_loc (hx : Halo x) : Ev (C.κ (D.Z x) = D.back x) :=
  ((D.back_halo hx).ev D.ok.local_chart).mono fun h => h.2

lemma TZ (hx : Halo x) : Ev (D.T (D.Z x) = x) := by
  filter_upwards [D.chart_loc hx, D.inv hx] with i e g
  rw [T, e, g.2.2]

lemma ZT (hz : Near (𝓝 C.node) z) : Ev (D.Z (D.T z) = z) := by
  filter_upwards [hz.ev D.ok.euler_chart, D.inv (D.ok.euler_near hz)] with i e g
  rw [Z, T, g.2.1, e.2]

lemma germ_TZ (hx : Halo x) : Ev (∀ᶠ y in 𝓝 x, D.T (D.Z y) = y) :=
  germ_of_near (P := fun y => D.T (D.Z y) = y) (fun _ => D.TZ) hx

lemma germ_ZT (hz : Near (𝓝 C.node) z) :
    Ev (∀ᶠ y in 𝓝 z, D.Z (D.T y) = y) :=
  germ_of_near (fun _ => D.ZT) hz

lemma from_radar (hx : Halo x) {v : Hy (X → E)}
    (hv : Ev (ContDiffAt ℝ ∞ v x))
    (eqn : Ev (∀ᶠ y in 𝓝 x, u (D.Z y) = v y)) :
    Ev (ContDiffAt ℝ ∞ u (D.Z x) ∧ j2 u (D.Z x) = (j2 v x).comp (D.jet x)) := by
  have hz := D.chart_near hx
  filter_upwards [hv, eqn, D.push_sm hz, D.TZ hx, D.germ_ZT hz] with i s e p g k
  rw [← g] at e s
  have l : u =ᶠ[𝓝 (D.Z x)] v ∘ D.T := by
    filter_upwards [p.continuousAt.eventually e, k] with y e k
    rwa [k] at e
  refine ⟨(s.comp _ p).congr_of_eventuallyEq l, ?_⟩
  rw [j2_congr l, j2_comp (s.of_le (by decide)) (p.of_le (by decide)), g, jet]

lemma pulled (hx : Halo x) (hu : Ev (ContDiffAt ℝ ∞ (fun y => u (D.Z y)) x)) :
    Ev (ContDiffAt ℝ ∞ u (D.Z x) ∧
      j2 u (D.Z x) = (j2 (fun y => u (D.Z y)) x).comp (D.jet x)) :=
  D.from_radar hx hu (.of_forall (.of_forall fun _ => rfl))

end Rig

local notation "R" => rr W.K x

lemma Halo.stock (hx : Halo x) (W : Scale) :
    (Focus.rr W.K x ≺ 1) ∧ (W.K⁻¹ ≲ Focus.rr W.K x) ∧ Ev (0 < Focus.rr W.K x ∧ 0 < W.K) :=
  ⟨hx.rr W, rr_inv W x, (rr_size W x).2.left.and W.K_pos⟩

lemma Lens.replace {v : Hy (X → E)} (h : Lens W b x A u)
    (e : Ev (∀ᶠ y in 𝓝 x, v y = u y)) : Lens W b x A v :=
  h.local_eq e

namespace Rig.Point
variable {D : Rig W C} {α : Hy ℝ} (h : D.Point α x)
include h

lemma slim :
    (R ≺ 1) ∧ (α ≺ 1) ∧ Ev (0 < R ∧ 0 < α) :=
  ⟨h.halo.rr W, h.local_data.small, (rr_size W x).2.left.and h.local_data.pos⟩

lemma stock :
    (R ≺ 1) ∧ (W.K⁻¹ ≲ R) ∧ Ev (0 < R ∧ 0 < W.K) ∧
    (W.a ≺[W.sub] 1) ∧ Ev (0 < W.a ∧ W.a ^ 4 = W.K⁻¹ ∧ 0 < α) ∧
    (α ≐[W.sub] W.a ^ 2) := by
  obtain ⟨p, q, t⟩ := h.halo.stock W
  exact ⟨p, q, t, W.a_sub, W.a_pos.and (W.a_pow.and h.local_data.pos), h.local_data.size⟩

lemma displacement : Clear W x (R * (R + α)) (fun y => D.back y - y) := by
  apply Lens.replace (u := fun y => -D.slide (D.back y))
  · jgrow [D.carry h.halo h.local_data.slide, D.rr_back h.halo, h.slim]
  · filter_upwards [D.germ_inv h.halo] with i e
    filter_upwards [e] with y g
    exact (congrArg (D.back y - ·) g.2.2.symm).trans (by rw [front]; abel)

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

lemma back_fixed {f : X → G} (hf : SmoothNear 0 f) :
    Clear W x (R * (R + α)) (fun y => f (D.back y) - f y) :=
  (D.back_frame h.halo).compare (Frame.self W h.halo) hf h.displacement

lemma grad_fixed {f : X → G} (hf : SmoothNear 0 f) :
    Frame W x (grad f 0) (grad (fun y => f (D.back y))) := by
  have s := Frame.self W h.halo
  have d := (h.back_fixed hf).grad_sub h.halo
    ((D.back_frame h.halo).map hf).clear.smAt (s.map hf).clear.smAt
  exact (s.map hf.grad).perturb (by ugrow [h.slim]) d

lemma grad_frame {f : X → G} (hf : SmoothNear C.node f) :
    Frame W x (grad (fun y => f (C.χ y)) 0) (grad (fun y => f (D.Z y))) :=
  h.grad_fixed (hf.comp (c := 0) (u := C.χ) D.ok.local_sm)

end

lemma chart_grad : Frame W x (grad C.χ 0) (grad D.Z) :=
  h.grad_fixed D.ok.local_sm

end Rig.Point
namespace Rig

def plain (D : Rig W C) : Hy (X → Jet2 X) :=
  fun y => j2 C.κ (D.Z y)

lemma plain_frame (D : Rig W C) (hx : Halo x) :
    Frame W x (j2 C.κ C.node) D.plain :=
  (D.chart hx).map D.ok.euler_sm.j2

private lemma jet_diff (D : Rig W C) (hx : Halo x) :
    Ev (D.jet x - D.plain x = (j2 D.slide (D.back x)).comp (D.plain x)) := by
  obtain ⟨α, h⟩ := D.point hx
  have hz := D.chart_near hx
  filter_upwards [h.local_data.slide.smAt, D.chart_loc hx, hz.ev D.ok.euler_sm,
    D.push_sm hz] with i s e k p
  unfold jet plain
  rw [← e] at s ⊢
  rw [← j2_comp (s.of_le (by decide)) (k.of_le (by decide)),
    ← Laser.j2_sub (p.of_le (by decide)) (k.of_le (by decide))]
  exact j2_congr (.of_forall fun y => by simp [T, front])

lemma germ_jet (D : Rig W C) (hx : Halo x) :
    Ev (∀ᶠ y in 𝓝 x,
      D.jet y - D.plain y = (j2 D.slide (D.back y)).comp (D.plain y)) := by
  apply germ_of_near _ hx
  exact fun _ => D.jet_diff

namespace Point
variable {D : Rig W C} {α : Hy ℝ} (h : D.Point α x)
include h

lemma jet_first_sub : Clear W x (R + α) (fun y => (D.jet y).1 - (D.plain y).1) := by
  apply Lens.replace (u := fun y => ((j2 D.slide (D.back y)).comp (D.plain y)).1)
  · simp only [Jet2.comp, Jet1.comp, j2, j1]
    apply JAt.prodMk
    · jgrow [D.carry h.halo h.local_data.slide, D.rr_back h.halo, h.slim]
    · refine .pi fun i => .sum fun k _ => ?_
      jgrow [D.carry h.halo h.local_data.slide_grad, (D.plain_frame h.halo).clear,
        D.rr_back h.halo, h.slim]
  · exact (D.germ_jet h.halo).mono fun e => e.mono fun _ k => congrArg Prod.fst k

lemma first_frame : Frame W x (j1 C.κ C.node) (fun y => (D.jet y).1) :=
  (D.plain_frame h.halo).left.perturb (by ugrow [h.slim]) h.jet_first_sub

lemma hess_est : Clear W x (1 + α/R) (fun y => (D.jet y).2) := by
  apply Lens.replace (u := fun y =>
    ((j2 D.slide (D.back y)).comp (D.plain y)).2 + (D.plain y).2)
  · simp only [Jet2.comp, j2, j1]
    have h₂ := h.local_data.slide.hess_est h.local_data.halo
    apply JAt.add
    · refine .pi fun i => .pi fun j => .add (.sum fun k _ => .sum fun l _ => ?_)
        (.sum fun k _ => ?_)
      · jgrow [D.carry h.halo h₂, (D.plain_frame h.halo).clear, D.rr_back h.halo, h.slim]
      · jgrow [D.carry h.halo h.local_data.slide_grad, (D.plain_frame h.halo).clear,
          D.rr_back h.halo, h.slim]
    · jgrow [(D.plain_frame h.halo).clear, h.slim]
  · filter_upwards [D.germ_jet h.halo] with i e
    exact e.mono fun _ k => congrArg Prod.snd (sub_eq_iff_eq_add.mp k)

end Point
end Rig

/-! ### Rounded radius and cone estimates -/

lemma Lens.inverse {f : Hy (X → ℝ)} (h : Lens W b x A f)
    (hle : A ≲[b] f x) (hne : Ev (f x ≠ 0)) :
    Lens W b x A⁻¹ (fun y => (f y)⁻¹) := by
  apply h.inv <;> simp only [zoom_zero] <;> ugrow [hle, hne]

lemma Lens.rr_est (W : Scale) (x : Hy X) :
    Clear W x (rr W.K x) (rr W.K) :=
  mag_rr W x 1

lemma Lens.rr_inv_est (W : Scale) (x : Hy X) :
    Clear W x (rr W.K x)⁻¹ (fun y => (rr W.K y)⁻¹) :=
  (Lens.rr_est W x).inverse (by ugrow []) (rr_ne W x)

local notation "pay" => (W.K * R)⁻¹

lemma small_core (h : ¬ Exterior W x) :
    pay ≐[W.sub] 1 := by
  ugrow [ev_not.mpr h, W.K_pos, W.huge.log_subpow, rr_size W x]

lemma Rig.ratios_same (D : Rig W C) (hx : Halo x) :
    ratios W.K (D.back x) ≐ pay := by
  unfold ratios
  ugrow [rr_size W (D.back x), D.rr_back hx, W.K_pos]

lemma Lens.at_cost {B : Hy ℝ} (h : Lens W b x A u) (le : A ≲[b] B) :
    Lens W b x B u := h.mono le

namespace Exterior
variable (e : Exterior W x)
include e

lemma rad_pos : Ev (0 < radius x) := e.ex.rad_pos

lemma rad_eq : Ev (radius x = R) := e.ex.rr_eq.mono Eq.symm

lemma rad_est : Clear W x R radius :=
  (mag_radius 1 e.rad_pos (e.ex.rr_le _)).mono (by ugrow [e.rad_eq])

lemma rad_inv : Clear W x R⁻¹ (fun y => (radius y)⁻¹) :=
  e.rad_est.inverse (by ugrow [e.rad_eq]) (by ugrow [e.rad_pos])

lemma sm (i : Bool) : Ev (ContDiffAt ℝ ∞ (cone i) x) :=
  e.rad_pos.mono fun p => cd_cone p i

lemma cone_sub (i : Bool) : Clear W x R (fun y => cone i y - y 0) := by
  simp only [cone, add_sub_cancel_left]
  jgrow [e.rad_est]

lemma cone_grad (i : Bool) : Clear W x 1 (grad (cone i)) :=
  mag_grad_cone 1 e.rad_pos (e.ex.rr_le _) _

end Exterior

lemma Lens.hess_via_grad {f : Hy (X → E)} (h : Lens W b x A (grad f)) (hx : Halo x)
    (hf : Ev (ContDiffAt ℝ ∞ f x)) :
    Lens W b x (A / R) (hess f) :=
  (h.grad_est hx).replace (hf.mono fun s => (cd_two s).mono fun _ => hess_grad)

/-! ### Exterior wave geometry -/

namespace Rig
variable (D : Rig W C)

lemma good (hx : Halo x) : Profiles.GoodAt W C D.y D.u D.d (D.back x) :=
  D.goodAt _ (D.back_halo hx)

lemma outer (hx : Halo x) (e : Exterior W x) :
    Profiles.Outer W C D.y D.d (D.back x) :=
  (D.good hx).outer (D.outer_back hx e).1

lemma radius_back (hx : Halo x) (e : Exterior W x) :
    radius (D.back x) ≐ R := by
  ugrow [D.rr_back hx, (D.outer_back hx e).1.rr_eq]

/-- Base phase in radar coordinates. -/
def pole (i : Bool) : Hy (X → ℝ) := fun y => C.ψ i (D.Z y)

lemma pull_cone (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Ev (jCov (D.d.φ i) (D.Z x) = (jCov (cone i) x).pull (D.jet x)) := by
  have h := D.from_radar hx (u := D.d.φ i) (e.sm i) (D.phase_germ hx e i)
  exact h.mono fun p => congrArg Jet2.cov p.2

lemma cone_diff (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x (W.a ^ 2 * R) (fun y => cone i y - D.pole i y) := by
  have g := D.carry hx ((D.outer hx e).phase i).soft
  refine (g.replace ?_).at_cost (by ugrow [D.radius_back hx e])
  filter_upwards [D.phase_germ hx e i] with j h
  exact h.mono fun _ p => congrArg (· - _) p.symm

lemma pole_sm (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Ev (ContDiffAt ℝ ∞ (D.pole i) x) := by
  filter_upwards [e.sm i, (D.cone_diff hx e i).smAt] with j s t
  simpa only [sub_sub_cancel] using s.sub t

lemma pull_pole (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Ev (jCov (C.ψ i) (D.Z x) = (jCov (D.pole i) x).pull (D.jet x)) :=
  (D.pulled hx (u := C.ψ i) (D.pole_sm hx e i)).mono fun p => congrArg Jet2.cov p.2

lemma cone_grad_diff (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x (W.a ^ 2) (fun y => grad (cone i) y - grad (D.pole i) y) :=
  ((D.cone_diff hx e i).grad_sub hx (e.sm i) (D.pole_sm hx e i)).at_cost (by ugrow [])

lemma cone_hess_diff (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x (W.a ^ 2 / R) (fun y => hess (cone i) y - hess (D.pole i) y) :=
  ((D.cone_diff hx e i).hess_sub hx (e.sm i) (D.pole_sm hx e i)).at_cost (by ugrow [])

lemma pole_grad (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x 1 (grad (D.pole i)) := by
  have s : Soft W x 1 (fun y => grad (cone i) y - (grad (cone i) y - grad (D.pole i) y)) := by
    jgrow [e.cone_grad i, D.cone_grad_diff hx e i, W.a_sub]
  simpa only [sub_sub_cancel] using s

local notation "U" => (I → ℝ)

/-- Transfer the amplitude to radar, including change of the radius. -/
def amp (i : Bool) : Hy (X → U × U) :=
  fun y => (radius y / radius (D.back y)) • D.d.A i (D.Z y)

def coneAmp (i : Bool) : Hy (ℝ → X → U) :=
  fun θ y => (radius y)⁻¹ • wavelet (D.amp i y) θ

lemma amps (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Soft W x 1 (D.amp i) := by
  have o := (D.outer_back hx e).1
  have a : Soft W x 1 (fun y => D.d.A i (D.Z y)) :=
    D.carry hx ((D.outer hx e).amplitude i).soft
  have r : Clear W x R⁻¹ (fun y => (radius (D.back y))⁻¹) := by
    have s := D.carry hx (mag_radius 1 o.rad_pos (o.rr_le Budget.base))
    exact (s.inverse (by ugrow []) (by ugrow [o.rad_pos])).mono (by ugrow [D.radius_back hx e])
  unfold amp
  simp only [div_eq_mul_inv]
  jgrow [a, r, e.rad_est]

lemma cone_amps (hx : Halo x) (e : Exterior W x) (i : Bool) (θ : Hy ℝ) :
    Soft W x R⁻¹ (D.coneAmp i θ) := by
  have s : Soft W x 1 (fun y => wavelet (D.amp i y) θ) := by
    apply sj_wavelet (D.amps hx e i)
    simp only [sub_self]
    exact JAt.zero
  unfold coneAmp
  jgrow [e.rad_inv, s]

lemma cone_amp_eq (hx : Halo x) (e : Exterior W x) :
    Ev (∀ i θ, C.coneWave (D.d.A i) θ (D.Z x) = D.coneAmp i θ x) := by
  filter_upwards [D.chart_loc hx, e.rad_pos] with j g p
  intro i θ
  rw [Context.coneWave, Context.radE, g, coneAmp, amp, wavelet_smul,
    div_eq_mul_inv, mul_smul, inv_smul_smul₀ p.ne']

lemma germ_cone_amp (hx : Halo x) (e : Exterior W x) :
    Ev (∀ᶠ y in 𝓝 x, ∀ i θ, C.coneWave (D.d.A i) θ (D.Z y) = D.coneAmp i θ y) := by
  apply germ_outer _ hx e
  exact fun _ => D.cone_amp_eq

lemma pull_cone_amp (hx : Halo x) (e : Exterior W x) (i : Bool) (θ : Hy ℝ) :
    Ev (j1 (C.coneWave (D.d.A i) θ) (D.Z x) = (j1 (D.coneAmp i θ) x).comp (D.jet x).1) := by
  have h := D.from_radar (u := C.coneWave (D.d.A i) θ) hx (D.cone_amps hx e i θ).smAt
    ((D.germ_cone_amp hx e).mono fun g => g.mono fun _ h => h _ _)
  exact h.mono fun p => congrArg Prod.fst p.2

lemma amp_collinear (hx : Halo x) (e : Exterior W x) (i : Bool) :
    Ev (C.Collinear (D.Z x) ((D.jet x).1.jacᵀ *ᵥ grad (D.pole i) x) (D.amp i x)) := by
  filter_upwards [D.pull_pole hx e i, (D.outer hx e).collinear] with j p c
  have pe : grad (C.ψ i) (D.Z x) = (D.jet x).1.jacᵀ *ᵥ grad (D.pole i) x :=
    congrArg Prod.fst p
  rw [← pe, amp, Z]
  exact (c i).smul _

end Rig

lemma Halo.time (hx : Halo x) : Near (𝓝 (0 : ℝ)) (x 0) :=
  hx.map ((continuous_apply 0).tendsto _)

lemma time_halo {t : Hy ℝ} (ht : Near (𝓝 (0 : ℝ)) t) : Halo (tx t 0) := by
  change Near _ ((txCLE 3) (t, 0))
  simpa only [Prod.mk_zero_zero, map_zero] using
    (ht.prodMk (show Near (𝓝 (0 : V 3)) 0 from tendsto_const_nhds)).map ((txCLE 3).continuous.tendsto _)

lemma radius_sub (x y : Hy X) :
    radius x - radius y ≲ ‖x - y‖ := by
  have h : Ev (|radius x - radius y| ≤ radius (x - y)) := .of_forall (abs_rad_sub_rad_le ..)
  ugrow [h, radius_le (x-y)]

lemma variation {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {f : Hy (G → H)} {t s : Hy G}
    (h : ∀ z : Hy G, Ev (z ∈ segment ℝ t s) → AllJetAt b A f z) :
    ‖f t - f s‖ ≲[b] A * ‖t - s‖ := by
  have hz (x : Hy G) : AllJetAt b 1 (fun _ : ℝ => x - x) 0 := by
    simp only [sub_self]; exact .zero
  exact (AllJetAt.comp_sub_centered (f := fun _ => t) (g := fun _ => s) (.const (by ugrow []))
    (hz t) (hz s) h).val

lemma Lens.size (h : Lens W b x A u) : ‖u x‖ ≲[b] A := h.value

namespace Rig

variable (D : Rig W C)

lemma trace_var (i : Bool) {t s : Hy ℝ} {n : Hy (V 3)}
    (ht : Near (𝓝 (0 : ℝ)) t) (hs : Near (𝓝 (0 : ℝ)) s) (hn : Ev (rad n = 1)) :
    ‖D.d.trace i (t, n) - D.d.trace i (s, n)‖ ≲[W.sub] t - s := by
  have g : ∀ z : Hy ℝ, Ev (z ∈ segment ℝ t s) →
      AllJetAt W.sub 1 (fun y => D.d.trace i (y, n)) z := by
    intro z hz
    have v := (D.goodAt _ (time_halo (ht.of_segment hs hz))).trace i n hn
    simp only [tx_zero] at v
    apply v.jet.comp_centered (f := fun y => (y, n))
    simp only [Prod.mk_sub_mk, sub_self]
    apply AllJetAt.prodMk _ .zero
    have p := ht.of_segment hs hz
    simp only [near_nhds_iff, dist_zero_right] at p
    jgrow [p]
  ugrow [variation g]

lemma axis (hx : Halo x) (e : Exterior W x) (i : Bool) :
    ‖D.amp i x - D.d.trace i (cone i x, dir (sp x))‖ ≲[W.sub] R + W.a^2 := by
  obtain ⟨α, h⟩ := D.point hx
  let z : Hy X := D.back x
  let n : Hy (V 3) := dir (sp z)
  let c : Hy ((I → ℝ) × (I → ℝ)) := D.d.A i (D.Z x)
  have o := D.outer hx e
  have b : ‖c‖ ≲[W.sub] 1 := by have w := (o.amplitude i).soft.size; exact w
  have g : ‖c - D.d.trace i (z 0, n)‖ ≲[W.sub] radius z := o.axis i
  have r : radius z ≐ R := D.radius_back hx e
  have p : Ev (0 < radius z) := (D.outer_back hx e).1.rad_pos
  have d : ‖z - x‖ ≲ R * (R + α) := by ugrow [h.displacement.size]
  have k : z 0 - cone i x ≲ R := by
    have a : Ev (z 0 - cone i x = (z - x) 0 - sign i * radius x) :=
      .of_forall (sub_add_eq_sub_sub ..)
    vgrow [a, d, h.slim, e.rad_eq]
  have hz : Near (𝓝 (0:ℝ)) (z 0) := (D.back_halo hx).time
  have t : Near (𝓝 (0:ℝ)) (cone i x) := by
    have u := hx.time
    simp only [near_nhds_iff, dist_zero_right] at u ⊢
    unfold cone; ugrow [u, h.slim, e.rad_eq]
  have v := D.trace_var i hz t (n := n) (p.mono fun g => rad_dir (radius_pos.mp g))
  have eqn : Ev (D.amp i x - D.d.trace i (cone i x, dir (sp x)) =
      (c - D.d.trace i (z 0, n)) + (D.d.trace i (z 0, n) - D.d.trace i (cone i x, n)) -
        ((radius z - radius x) / radius z) • c) := by
    filter_upwards [p, D.polar_back hx] with j hz e
    have m : dir (sp x) = n := e.2.2.2
    change (radius x / radius z) • c - _ = _
    rw [m, sub_div, div_self hz.ne', sub_smul, one_smul]
    abel
  vgrow [eqn, r, d, k, h.stock, radius_sub z x, b, g, v]

/-! ### Change of variables, unscaled estimates on the halo -/

variable {z : Hy X}

lemma unit_of_poly {x : Hy X} (hx : Halo x) (W : Scale) :
    rr W.K x ≐[W.poly] 1 := by
  ugrow [W.K_poly, hx.stock W]

lemma clear_sj (h : Clear W x A u) (hr : 1 ≲[b] R) :
    SmoothJetAt b A u x := by
  have g : Lens W b x A u := h.mono_budget (Budget.base_le _)
  exact g.sj (by ugrow []) hr

lemma loc_rad (hz : Near (𝓝 C.node) z) :
    rr W.K (C.κ z) ≐ rr W.K (D.T z) := by
  have hx := D.push_halo hz
  have g := D.rr_back hx
  have e : Ev (rr W.K (C.κ z) = rr W.K (D.back (D.T z))) := by
    filter_upwards [D.ZT hz, D.chart_loc hx] with i p q
    rw [p] at q; rw [q]
  ugrow [g, e]

lemma push_sj (hz : Near (𝓝 C.node) z) (hr : 1 ≲[b] rr W.K (D.T z)) :
    SmoothJetAt b 1 D.T z := by
  obtain ⟨α, h⟩ := D.firm (D.ok.euler_near hz)
  exact JAt.comp_left (f := C.κ) (g := D.front) (.of_near D.ok.euler_sm hz)
    (clear_sj h.front (by ugrow [hr, D.loc_rad hz]))

lemma push_poly (hz : Near (𝓝 C.node) z) :
    SmoothJetAt W.poly 1 D.T z :=
  D.push_sj hz (by ugrow [unit_of_poly (D.push_halo hz) W])

lemma push_grad (hz : Near (𝓝 C.node) z) :
    Near (𝓝 (grad C.κ C.node)) (grad D.T z) := by
  obtain ⟨α, h⟩ := D.point (D.push_halo hz)
  have g : Frame W (D.T z) (grad C.κ C.node) (fun y => grad D.T (D.Z y)) :=
    h.first_frame.right
  exact g.close.congr ((D.ZT hz).mono fun p => congrArg _ p)

lemma chart_grad (hx : Halo x) :
    Near (𝓝 (grad C.χ 0)) (grad D.Z x) := by
  obtain ⟨α, h⟩ := D.point hx
  exact h.chart_grad.close

end Rig

def pullL (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    (Fin 4 → X) →L[ℝ] (Fin 4 → E) →L[ℝ] (Fin 4 → E) :=
  bundle₂ (fun a d i => ∑ j, a i j • d j)
    (by intros; ext; simp [add_smul, Finset.sum_add_distrib])
    (by intros; ext; simp [mul_smul, Finset.smul_sum])
    (by intros; ext; simp [smul_add, Finset.sum_add_distrib])
    (by intros; ext; simp [Finset.smul_sum, smul_smul, mul_comm])

lemma grad_pull [FiniteDimensional ℝ E] {u : X → E} {v : X → X} {x : X}
    (hu : DifferentiableAt ℝ u (v x)) (hv : DifferentiableAt ℝ v x) :
    grad (u ∘ v) x = pullL E (grad v x) (grad u (v x)) :=
  congrArg Prod.snd (j1_comp hu hv)

lemma norm_near {G : Type*} [NormedAddCommGroup G] {c : G} {v : Hy G}
    (h : Near (𝓝 c) v) : ‖v‖ ≲ 1 := by
  ugrow [h.norm.ev (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 from lt_add_one _))]

structure Faint (W : Scale) (x : Hy X) (u : Hy (X → E)) : Prop where
  poly : SmoothJetAt W.poly 1 u x
  val : ‖u x‖ ≲[W.sub] W.a
  deriv : rr W.K x * ‖grad u x‖ ≲[W.sub] W.a

namespace Rig

variable (D : Rig W C) {z : Hy X}
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma close (hz : Near (𝓝 C.node) z) {g : Hy (X → G)} {v : X → G} {w : Hy (X → G)}
    (hv : SmoothNear C.node v) (hw : Faint W (D.T z) w)
    (e : Ev (∀ᶠ y in 𝓝 (D.T z), g (D.Z y) = w y + v (D.Z y))) :
    Close W g v (C.radE z) z := by
  have ev : Ev (g =ᶠ[𝓝 z] (fun y => w (D.T y) + v y)) := by
    filter_upwards [D.germ_ZT hz, D.push_sm hz, e] with i h p q
    filter_upwards [h, p.continuousAt.eventually q] with y h q
    rwa [h] at q
  constructor
  · exact (((D.push_poly hz).comp_left hw.poly).add (.of_near hv hz)).congr ev
  · vgrow [hw.val, ev.mono (fun h => sub_eq_iff_eq_add.mpr h.self_of_nhds)]
  · have k : Ev (grad g z - grad v z = pullL G (grad D.T z) (grad w (D.T z))) := by
      filter_upwards [ev, D.push_sm hz, hw.poly.sm, hz.ev hv] with i k p s t
      have u := s.differentiableAt (by decide)
      have d := p.differentiableAt (by decide)
      rw [grad_congr k, grad_add ((s.fun_comp z p).differentiableAt (by decide)) (t.differentiableAt (by decide)),
        add_sub_cancel_right]
      exact grad_pull u d
    unfold Context.radE
    vgrow [k, norm_near (D.push_grad hz), hw.deriv, D.loc_rad hz, rr_size W (C.κ z), W.K_pos]

end Rig

lemma Faint.soft (hx : Halo x) (h : Soft W x W.a u) : Faint W x u := by
  have g : Lens W W.poly x 1 u :=
    (h.mono_budget W.sub_le).mono (by ugrow [W.a_poly])
  exact ⟨g.sj (by ugrow []) (by ugrow [Rig.unit_of_poly hx W]),
    h.size, by ugrow [(h.grad_est hx).size]⟩

lemma Faint.add {v : Hy (X → E)} (hu : Faint W x u) (hv : Faint W x v) :
    Faint W x (fun y => u y + v y) := by
  have e := (hu.poly.sm.and hv.poly.sm).mono fun p => grad_add (p.1.differentiableAt (by decide))
    (p.2.differentiableAt (by decide))
  exact ⟨hu.poly.add hv.poly, by vgrow [hu.val, hv.val], by vgrow [hu.deriv, hv.deriv, e]⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Focus
