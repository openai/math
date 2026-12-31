module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic.Annulus

/-!
# The sign-diagonal observable

For ADS, we pass from a real transported symbol to
a sign-diagonal matrix symbol satisfying a spatial Poisson equation.
We also complete the reduction of our annular estimates to estimates
on the real symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Tropic

open Set Filter Ultra Years WGeo
open Micro RM Lamp Cups
open scoped Topology ContDiff FastInstances
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

abbrev Channels := Sense → ℝ

def screen : Channels →L[ℝ] Panel :=
  LinearMap.toContinuousLinearMap {
    toFun f := Matrix.diagonal fun i => f i.1
    map_add' := by simp [Matrix.diagonal_add]
    map_smul' := by intro m x; simp; rw [← Matrix.diagonal_smul]; rfl
  }

lemma screen_eq (f) : screen f = Matrix.diagonal fun i : WaveIx => Complex.ofReal (f i.1) := rfl

lemma screen_mul (r : ℝ) (f g) :
    (r • screen) f * screen g = (r • screen) (f*g) := by
  simp [screen_eq, Matrix.diagonal_mul_diagonal]

lemma screen_norm : ‖screen‖ ≤ 1 := by
  refine screen.opNorm_le_bound zero_le_one fun f => ?_
  rw [screen_eq, one_mul, Matrix.norm_diagonal]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.norm_real _).le.trans (norm_le_pi_norm f i.1)

section
open scoped RealArith
open WGeo.Ray

/-- The restriction of two extended symbols, combined and put on screen. -/
def showOn (L : Channels →L[ℝ] Panel) (a : Sense → Space → ℝ)
    (x : S3) (ξ : V 3) : Panel :=
  L (fun s => a s (x.1, ξ))

variable {x : S3} {ξ : V 3} {a b : Sense → Space → ℝ}

lemma pd_show (ha : ∀ s, DifferentiableAt ℝ (a s) (x.1, ξ)) (L : Channels →L[ℝ] Panel)
    (i : Fin 3) : pd i (showOn L a x) ξ = L (fun s => gradP (a s) (x.1, ξ) i) :=
  ((HasTan.pi fun s => ((HasTan.const _ _ x.1).prod
    (HasTan.id ξ (Pi.single i 1))).comp (.of_diff (ha s))).clm L).eq

lemma Q_show (ha : ∀ s, DifferentiableAt ℝ (a s) (x.1, ξ)) (L : Channels →L[ℝ] Panel)
    (i : Fin 3) :
    Qderiv i (fun y => showOn L a y ξ) x = L (fun s => gradQ (a s) (x.1, ξ) i) := by
  have h := (HasTan.pi fun s => ((HasTan.id x.1 (S3.basisAt x (Pi.single i 1))).prod
    (HasTan.const _ _ ξ)).comp (.of_diff (ha s))).clm L
  refine (mderiv_postcomp (x := x) sph.cm_incl.cmAt h.diff _).trans ?_
  rw [sph.mderiv_incl, S3.sph_frame_col]
  exact h.eq

private lemma tri (ξ u v : V 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, (-2 * (ξ ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))) *
      (u i * v j)) = 2 * (v ⬝ᵥ cross3 u ξ) := by
  rw [dotProduct_comm v, cross3_dot]
  change _ = 2 * ∑ i, u i * cross3 ξ v i
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : V 3 := Pi.single i (1 : ℝ)
  have h : cross3 ξ v i = cross3 e ξ ⬝ᵥ v := by
    rw [cross3_dot]
    simp [e]
  rw [h]
  change _ = 2 * (u i * ∑ j, cross3 e ξ j * v j)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← cross3_dot, dotProduct_single, mul_one, cross3_swap ξ, Pi.neg_apply]
  change -2 * (-cross3 e ξ j) * _ = _
  rarith

private lemma field_eval (f g : Space → ℝ) (z : Space) :
    fderiv ℝ g z (vector f z) =
      (gradP f z ⬝ᵥ gradQ g z - gradQ f z ⬝ᵥ gradP g z) +
        2 * (gradP g z ⬝ᵥ cross3 (gradP f z) z.2) := by
  let v := (2:ℝ) • cross3 (gradP f z) z.2 - gradQ f z
  have e : vector f z = (frame z.1 (gradP f z), 0) + (0, v) :=
    (Prod.ext (add_zero _) (zero_add _)).symm
  rw [e, map_add, ← dot_gradQ, ← dot_gradP]
  rw [dotProduct_comm (gradP f z), dotProduct_comm (gradQ f z)]
  unfold v
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  abel

lemma show_poisson (ha : ∀ s, DifferentiableAt ℝ (a s) (x.1, ξ))
    (hb : ∀ s, DifferentiableAt ℝ (b s) (x.1, ξ)) (r : ℝ) :
    spatialPoisson (showOn (r • screen) a) (showOn screen b) x ξ =
      (r • screen) (fun s => fderiv ℝ (b s) (x.1, ξ) (vector (a s) (x.1, ξ))) := by
  rw [spatialPoisson]
  simp only [pd_show ha, pd_show hb, Q_show ha, Q_show hb, screen_mul,
    ← map_sub, ← map_smul, ← map_sum, ← map_add]
  refine congrArg _ (funext fun s => ?_)
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_sub_distrib, tri, field_eval]
  rfl

end

open WGeo.Ray
open WGeo.Yard (time dome)

/-! ## Scalar symbol criterion -/

abbrev Ink := ℝ → Cups.Mark

/-- Ambient extension of a scalar symbol. -/
def extend (a : Ink) (z : Desk) := a z.1.1 (Ray.unit z.1.2) z.2

/-- Same, at scale p. -/
def printAt (a : Ink) (p : ℝ) (z : Desk) := extend a (z.1, p • z.2)

def side (q : V 4) : Set Desk := {z | reQ q = 0 → 0 ≤ reQ z.1.2}

def dt (a : Ink) (t : ℝ) (x : S3) (ξ) :=
  fderiv ℝ (extend a) ((t, x.1), ξ) ((1, 0), 0)

lemma extend_val (a : Ink) (t : ℝ) (x : S3) (ξ) :
    extend a ((t, x.1), ξ) = a t x ξ := by simp [extend, unit_of_sphere]

lemma print_val (a : Ink) (p t : ℝ) (x : S3) (ξ) :
    printAt a p ((t, x.1), ξ) = a t x (p • ξ) := extend_val ..

variable [Request] [Design]

/-- Annulus for the variable ξ. -/
def Belt [Moment] (ξ : V 3) := rad ξ ∈ Icc height⁻¹ height

variable [Scene] [Pace] [Yard]

section

variable [UIdx]

structure Fluid (hot thick : Bool) (r : ℝ) (a : Ink) : Prop where
  transport (t u : ℝ) (x : S3) (ξ) (hξ : ξ ≠ 0) :
    a u (trip t u (x, ξ)).1 (trip t u (x, ξ)).2 = a t x ξ
  support (t : ℝ) (ht : Lit t) (x : S3) (ξ) (ha : a t x ξ ≠ 0) :
    rad ξ ∈ track hot 1000 t
  regular (p : ℝ) (hp : 0 < p) (z : Desk) (ht : Lit z.1.1)
      (hq : rad z.1.2 ∈ Icc (1/2) 2) (hξ : Belt z.2) :
    PW 2 K (side z.1.2) (printAt a p) z (cost thick r p / bill 4)
  gain (h : thick = true) (p : ℝ) (hp : 0 < p)
      (j : ℤ) (hj : EarlyMark j) (ht : Lit (time j)) (b : Bool) (ξ) (hξ : Belt ξ) :
    Stamp K (fun v => a (time j) (pole b) (p • v)) ξ (cost thick r p / bill 4 * A)

namespace Fluid

variable [Bright] {hot thick : Bool} {r p t : ℝ} {a : Ink}
  (h : Fluid hot thick r a) {x : S3} {ξ : V 3}
include h

lemma extinct (ht : t ∈ hours) (x : S3) (hξ : rad ξ ∉ track hot 1000 t) :
    extend a =ᶠ[𝓝 ((t, x.1), ξ)] 0 := by
  have hc : IsClosed {z : Desk | rad z.2 ∈ track hot 1000 z.1.1} :=
    (isClosed_le continuous_const (continuous_rad.comp continuous_snd)).inter
      (isClosed_le (continuous_rad.comp continuous_snd)
        (continuous_const.mul (continuous_const.mul continuous_fst.fst).rexp))
  filter_upwards [hc.isOpen_compl.mem_nhds hξ,
    continuous_fst.fst.continuousAt.eventually (Metric.closedBall_mem_nhds t
      (by norm_num : (0:ℝ) < 1/4))] with z hz hn
  exact not_ne_iff.mp fun ha => hz (h.support _ ((hours_day ht).light_near hn) _ _ ha)

lemma cd (ht : t ∈ hours) (x : S3) (ξ) : ContDiffAt ℝ 2 (extend a) ((t, x.1), ξ) := by
  by_cases hv : ξ = 0
  · refine contDiffAt_const.congr_of_eventuallyEq (h.extinct ht x ?_)
    rw [hv, rad_zero]
    intro hg
    exact (show 0 < weLow hot * rho / 1000 by toll [weLow_pos hot]).not_ge hg.1
  let p := rad ξ
  have hp : 0 < p := rad_pos_iff.mpr hv
  let f (z : Desk) := (z.1, p⁻¹ • z.2)
  have e : extend a = printAt a p ∘ f := by
    funext z
    simp only [printAt, f, Function.comp_apply, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  have hb : Belt (p⁻¹ • ξ) := by
    unfold Belt
    rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    constructor <;> toll []
  rw [e]
  exact (h.regular p hp _ (hours_day ht).light (by norm_num [f, sph]) hb).cd.comp _
    (contDiffAt_fst.prodMk (contDiffAt_const.fun_smul contDiffAt_snd))

variable [Sunny] [FlowTheory]

omit [Bright] in
lemma transport_scaled (hp : 0 < p) (s : Sense) (t u : ℝ) (x : S3) (hne : ξ ≠ 0) :
    let z := flow dome s t u (x, ξ)
    a u z.1 (p • s.val • z.2) = a t x (p • s.val • ξ) := by
  dsimp only
  have hn : s.val ≠ 0 := abs_pos.mp (by rw [Sense.abs_val]; exact zero_lt_one)
  have e : trip t u (x, s.val • ξ) =
      ((flow dome s t u (x, ξ)).1, s.val • (flow dome s t u (x, ξ)).2) := by
    cases s
    · simp [Sense.val, trip]
    · simpa [Sense.val] using! Sunny.good.flow_neg .neg t u (p := (x, ξ)) hne
  have g := h.transport t u x _ (smul_ne_zero hp.ne' (smul_ne_zero hn hne))
  rwa [trip_smul _ _ _ (smul_ne_zero hn hne) hp, e] at g

private def cut (a : Ink) (p t : ℝ) (s : Sense) (z : Space) :=
  extend a ((t, z.1), p • s.val • z.2)

omit [Sunny] [FlowTheory] in
private lemma cut_tan (ht : t ∈ hours) (p : ℝ) (x : S3) (ξ) (s : Sense) (v : Space) :
    HasTan (x.1, ξ) v (cut a p t s)
      (fderiv ℝ (extend a) ((t, x.1), p • s.val • ξ) ((0, v.1), p • s.val • v.2)) :=
  (((HasTan.const _ v t).prod (HasTan.id _ v).fst).prod
    (((HasTan.id _ v).snd.clm (s.val • ContinuousLinearMap.id ℝ _)).clm
      (p • ContinuousLinearMap.id ℝ _))).comp
      (.of_diff ((h.cd ht x _).differentiableAt (by simp)))

private lemma cut_pde (ht : t ∈ hours) (hp : 0 < p) (x : S3) (hne : ξ ≠ 0) (s : Sense) :
    fderiv ℝ (cut a p t s) (x.1, ξ) (field dome s t (x.1, ξ)) =
      -dt a t x (p • s.val • ξ) := by
  let v := field dome s t (x.1, ξ)
  let z u := flow dome s t u (x, ξ)
  let path (u : ℝ) : Desk := ((u, (z u).1.1), p • s.val • (z u).2)
  have e0 := Sunny.good.flow_self s t (p := (x, ξ)) hne
  have e : path t = ((t, x.1), p • s.val • ξ) := by simp [path, z, e0]
  have ht1 : HasDerivAt path (((1, 0), 0) + ((0, v.1), p • s.val • v.2)) t := by
    have hx := Sunny.good.flow_fst_deriv s t t (p := (x, ξ)) hne
    have hy := Sunny.good.flow_snd_deriv s t t (p := (x, ξ)) hne
    rw [e0] at hx hy
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    exact ((hasDerivAt_id' t).prodMk hx).prodMk ((hy.const_smul s.val).const_smul p)
  have he : extend a ∘ path = fun _ => a t x (p • s.val • ξ) :=
    funext fun u => (extend_val ..).trans (h.transport_scaled hp s t u x hne)
  have hd : ContDiffAt ℝ 2 (extend a) (path t) := e.symm ▸ h.cd ht x _
  have hh := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ ht1
  rw [he, e, map_add] at hh
  rw [(h.cut_tan ht p x ξ s v).eq]
  exact eq_neg_of_add_eq_zero_right (hh.unique (hasDerivAt_const ..))

omit h [Bright] [Pace] [Sunny] [FlowTheory] in
lemma flowHam_eq (t : ℝ) (hp : 0 ≤ p) :
    flowHam t p = showOn (p • screen) (fun s => symbol dome s t) := by
  funext x ξ
  have e : (fun s => Ham dome s t (x, p • ξ)) =
      p • (fun s => symbol dome s t (x.1, ξ)) := by
    funext s
    refine Eq.trans ?_ (symbol_smul s t (x.1, ξ) hp)
    simp [symbol, unpack, unit_of_sphere]
  exact (congrArg screen e).trans (map_smul ..)

theorem law : RayLaw hot a (dt a) where
  support t ht x ξ ha := by
    rcases ha with ha | ha
    · exact h.support t (hours_day ht).light x ξ ha
    by_contra hn
    exact ha (by rw [dt, (h.extinct ht x hn).fderiv_eq]; simp)
  cont t ht := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x, ξ⟩
    rw [show Function.uncurry (a t) = extend a ∘ (fun z => ((t, z.1.1), z.2))
      from funext fun z => (extend_val ..).symm]
    exact (h.cd ht x ξ).continuousAt.comp (f := fun z : S3 × V 3 => ((t, z.1.1), z.2))
      (by fun_prop)
  cont' t ht := by
    apply continuous_iff_continuousAt.mpr
    rintro ⟨x, ξ⟩
    exact (((h.cd ht x ξ).continuousAt_fderiv (by norm_num)).comp
      (f := fun z : S3 × V 3 => ((t, z.1.1), z.2)) (by fun_prop)).clm_apply
        continuousAt_const
  transport t ht x ξ hne p hp := by
    have hp' := zero_lt_one.trans_le hp
    have e : zoom (a t) p = showOn screen (cut a p t) := by
      funext y v
      simp only [showOn, cut, extend_val]
      rfl
    rw [e, flowHam_eq t hp'.le,
      show_poisson (fun s => Sunny.good.diff_symbol s t (p := (x.1, ξ)) ⟨sph_ne _, hne⟩)
        (fun s => (h.cut_tan ht p x ξ s 0).diff)]
    simp only [← field_eq, h.cut_pde ht hp' x hne]
    change p • screen (-fun s => dt a t x (p • s.val • ξ)) = _
    rw [map_neg, smul_neg, neg_smul]
    rfl

end Fluid

end

/-! ## Shining -/

section

omit [Request] [Design] [Scene] [Pace] [Yard]

lemma side_unique (q : V 4) : UniqueDiffOn ℝ (side q) := by
  by_cases h : reQ q = 0
  · simp only [side, h, true_implies]
    refine uniqueDiffOn_convex (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _)
      ⟨((0, fun _ => 1), 0), mem_interior_iff_mem_nhds.mpr ?_⟩
    have hc : Continuous (fun z : Desk => reQ z.1.2) :=
      (continuous_apply 3).comp continuous_fst.snd
    exact (hc.continuousAt.eventually (lt_mem_nhds zero_lt_one)).mono fun _ he => he.le
  · simp [side, h, uniqueDiffOn_univ]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Sense → E → ℝ}
  {k n : ℕ} {x : E} {B : ℝ} {t : Set E}

private lemma channels_stamp (h : ∀ s, Stamp k (f s) x B) :
    Stamp k (fun y => screen (fun s => f s y)) x B := by
  have h₀ := (h .pos).nonneg
  have hg : Stamp k (fun y s => f s y) x B :=
    ⟨contDiffAt_pi.mpr fun s => (h s).cd,
      (jnorm_pi_le_iff (contDiffAt_pi.mpr fun s => (h s).finite) h₀).mpr fun s => (h s).bound⟩
  exact (hg.post screen).mono (by tropic [screen_norm, h₀])

private lemma channels_pw (h : ∀ s, PW n k t (f s) x B) :
    PW n k t (fun y => screen (fun s => f s y)) x B := by
  choose g hd he he' using fun s => (h s).fill
  exact ⟨screen.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun s => (h s).cd),
    _, channels_stamp hd, congrArg _ (funext he),
    (eventually_all.mpr he').mono fun _ h => congrArg _ (funext h)⟩

private def sign (s : Sense) := s.val • ContinuousLinearMap.id ℝ (V 3)

private lemma sign_norm (s : Sense) (ξ) : ‖sign s ξ‖ = ‖ξ‖ := by
  rw [show sign s ξ = s.val • ξ from rfl, norm_smul, Real.norm_eq_abs, Sense.abs_val, one_mul]

end

section

omit [Pace] [Yard]

/-- The (standard) annular filter. -/
structure Halo [UIdx] (χ : ℝ → ℝ) : Prop where
  support (ξ : V 3) (h : χ (rad ξ) ≠ 0) : Belt ξ
  stamp (ξ : V 3) : Stamp K (fun p => χ (rad p)) ξ height

lemma ev_halo [Sparse] {χ : ℝ → ℝ} (hd : ContDiff ℝ ∞ χ)
    (hs : ∃ C : ℝ, 0 < C ∧ Function.support χ ⊆ Icc (1/C) C) : Ev (Halo χ) := by
  obtain ⟨C, hc, hs⟩ := hs
  let S := {ξ : V 3 | rad ξ ∈ Icc (1/C) C}
  have hS : IsClosed S := isClosed_Icc.preimage continuous_rad
  have hk : IsCompact S :=
    (isCompact_rad_le C).of_isClosed_subset hS fun _ hx => hx.2
  have hg ξ (hx : ξ ∈ S) : ContDiffAt ℝ ∞ (fun p => χ (rad p)) ξ :=
    hd.contDiffAt.comp _ (contDiffAt_rad (rad_pos_iff.mp
      (lt_of_lt_of_le (by positivity) hx.1)))
  filter_upwards [compact_stamp hk hg, height_huge C] with _ hj hm
  refine ⟨fun ξ h => ?_, fun ξ => ?_⟩
  · obtain ⟨hl, hu⟩ := hs h
    exact ⟨by tropic [hl, hm, hc], hu.trans hm⟩
  · by_cases hx : ξ ∈ S
    · exact hj _ hx
    · exact ((Stamp.const 0).mono (by simpa using hc.le.trans hm)).congr
        (eventually_of_mem (hS.isOpen_compl.mem_nhds hx)
          (fun _ hx => not_ne_iff.mp fun h => hx (hs h)))

variable [UIdx] {χ : ℝ → ℝ}

lemma Halo.zero (hc : Halo χ) (ξ : V 3) (he : height < ‖ξ‖) : χ (rad ξ) = 0 :=
  not_ne_iff.mp fun h => he.not_ge ((norm_le_rad ξ).trans (hc.support _ h).2)

lemma Halo.extinct (hc : Halo χ) {ξ : V 3} (hb : ¬ Belt ξ) :
    ∀ᶠ p in 𝓝 ξ, χ (rad p) = 0 := by
  have hs : IsClosed {p | Belt p} := isClosed_Icc.preimage continuous_rad
  exact eventually_of_mem (hs.isOpen_compl.mem_nhds hb)
    (fun _ h => not_ne_iff.mp fun he => h (hc.support _ he))

lemma Belt.sign_mem {ξ : V 3} (hb : Belt ξ) (s : Sense) : Belt (s.val • ξ) := by
  rwa [Belt, rad_smul, Sense.abs_val, one_mul]

lemma cost_pos (thick : Bool) (r : ℝ) {p : ℝ} (hp : 0 < p) : 0 < cost thick r p :=
  mul_pos (Real.rpow_pos_of_pos N_pos _) (by split <;> positivity)

end

private def brightMap (χ : ℝ → ℝ) (a : Ink) (p : ℝ) (z : Desk) : Panel :=
  χ (rad z.2) • screen (fun s => printAt a p (z.1, s.val • z.2))

omit [Request] [Design] [Scene] [Pace] [Yard] in
private lemma bright_eq (χ : ℝ → ℝ) (a : Ink) (p t : ℝ) (x : S3) (ξ) :
    focus χ (a t) p x ξ = brightMap χ a p ((t, x.1), ξ) := by
  simp only [brightMap, print_val]
  rfl

namespace Fluid

variable [UIdx] [Bright] {hot thick : Bool} {r p : ℝ} {a : Ink}
  (h : Fluid hot thick r a) {χ : ℝ → ℝ} (hc : Halo χ) (hp : 0 < p)

include h hc hp

private lemma wing (z : Room) (ht : Lit z.1) (hq : rad z.2 ∈ Icc (1/2) 2) :
    Wing 2 K (brightMap χ a p) z (cost thick r p / bill 2) := by
  intro ξ
  have hC := cost_pos thick r hp
  refine ⟨_, side_unique z.2, fun _ he => he.ge, ?_⟩
  by_cases hb : Belt ξ
  · have hs := Stamp.pre_small (y := (z, ξ)) (ContinuousLinearMap.snd ℝ Room (V 3))
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y =>
        (one_mul ‖y‖).symm ▸ norm_snd_le y) (hc.stamp ξ)
    unfold brightMap
    have hr (s : Sense) :
        PW 2 K (side z.2) (fun y => printAt a p (y.1, s.val • y.2)) (z, ξ)
          (cost thick r p / bill 4) := by
      let L := (ContinuousLinearMap.id ℝ Room).prodMap (sign s)
      have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
        change ‖(y.1, sign s y.2)‖ ≤ _
        rw [one_mul, Prod.norm_mk, sign_norm]
        exact le_rfl
      exact PW.pre L hL (fun _ hv => hv) (h.regular _ hp _ ht hq (hb.sign_mem s))
    exact (hs.pw.smul (channels_pw hr)).mono (by toll [hC])
  · refine ((Stamp.const 0).mono (by rw [norm_zero]; toll [hC])).pw.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hc.extinct hb)] with y hy
    rw [brightMap, hy, zero_smul]

private lemma shine :
    Shining (fun t => focus χ (a t) p) (fun t => focus χ (dt a t) p)
      (brightMap χ a p) thick (cost thick r p) where
  nonneg := (cost_pos thick r hp).le
  eq := bright_eq χ a p
  deq t ht x ξ := by
    have g (v : V 3) := ((HasTan.id t 1).prod (HasTan.const _ _ x.1)).prod
      (HasTan.const _ _ v)
    have d (v : V 3) := (g v).comp (.of_diff ((h.cd ht x _).differentiableAt (by simp)))
    have d₁ := (HasTan.pi fun s : Sense => d (p • s.val • ξ)).clm (χ (rad ξ) • screen)
    have d₂ := (g ξ).comp (.of_diff ((h.wing hc hp (t, x.1) (hours_day ht).light
      (by norm_num [sph])).diff ξ))
    exact d₁.eq.symm.trans d₂.eq
  regular := h.wing hc hp
  gain hth j hj ht b ξ := by
    have hC := cost_pos thick r hp
    by_cases hb : Belt ξ
    · have hg (s : Sense) :
          Stamp K (fun v => a (time j) (pole b) (p • s.val • v)) ξ
            (cost thick r p / bill 4 * A) :=
        Stamp.pre_small (sign s)
          ((sign s).opNorm_le_bound zero_le_one fun y => by rw [sign_norm, one_mul])
          (h.gain hth _ hp j hj ht b _ (hb.sign_mem s))
      exact ((hc.stamp ξ).smul (channels_stamp hg)).mono (by toll [hC])
    · refine ((Stamp.const 0).mono (by rw [norm_zero]; toll [hC])).congr ?_
      exact (hc.extinct hb).mono fun p he => by rw [focus, he, zero_smul]

end Fluid

theorem lens [Sparse] [FlowTheory] {hot thick : Bool} {r : ℝ} {a : Hy Ink}
    (h : Ev (Bright ∧ Sunny ∧ Fluid hot thick r a)) : Lens hot thick r a := by
  refine ⟨dt a, ?_, ?_⟩
  · filter_upwards [h] with _ ⟨_, _, hf⟩
    exact hf.law
  · intro p hp χ hd hs
    have hc := ev_halo hd hs
    refine focused (hc.mono fun hh => hh.zero) ?_
    filter_upwards [h, hp, hc] with _ ⟨hb, _, hf⟩ hh hc
    exact ⟨hb, _, hf.shine hc (zero_lt_one.trans_le hh)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Optic
