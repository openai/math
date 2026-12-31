module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner.Start
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs

/-!
# Dilation to a unit spacetime torus

All fields and coefficients will be masked in physical coordinates.
After an ample dilation they fit inside a unit torus, with all jet
bounds respected in the subpower budget (in particular Sobolev bounds).

This file sets up the periodic data, and reduces suppression to
estimates on that torus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped FastInstances.Normed

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll RealArith Ultra.Grow

open Ultra

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "Mat4" => Mat 4 4
open scoped Topology
open Micro (Λ grid TPer tvol)

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Some basic facts on dilation -/

lemma natInf (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

section

variable (r : ℝ) (a x : X)

def dil (r : ℝ) (a x : X) : X := a + r • x

lemma smooth_dil : ContDiff ℝ ∞ (dil r a) :=
  by unfold dil; fun_prop

lemma deriv_dil : HasFDerivAt (dil r a) (r • ContinuousLinearMap.id ℝ X) x :=
  ((hasFDerivAt_id x).fun_const_smul r).const_add a

variable {f : X → F}

lemma pd_dil (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    pd j (f ∘ dil r a) = r • (pd j f ∘ dil r a) := by
  funext y
  unfold pd
  rw [(((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
    (deriv_dil r a y)).fderiv, ContinuousLinearMap.comp_apply, smul_apply, map_smul]
  rfl

lemma grad_dil (hf : ContDiff ℝ ∞ f) :
    grad (f ∘ dil r a) x = r • grad f (dil r a x) :=
  funext fun j => congrFun (pd_dil r a hf j) x

lemma wave_dil (hf : ContDiff ℝ ∞ f) (b : Mat4) :
    wavePrincipal b (f ∘ dil r a) x = r^2 • wavePrincipal b f (dil r a x) := by
  simp only [wavePrincipal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm (r^2), sq, mul_smul, pd_dil _ _ hf, pd_const_smul]
  rw [pd_dil _ _ (hf.pd _ (by simp))]
  rfl

lemma jet_dil (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    jnorm k (f ∘ dil r a) x ≤ max 1 |r| ^ k * jnorm k f (dil r a x) := by
  let L := r • ContinuousLinearMap.id ℝ X
  have hn : ‖L‖ ≤ |r| := by
    unfold L
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h : ContDiff ℝ k (fun y => f (a+y)) :=
    (hf.of_le (natInf k)).comp (contDiff_const.add contDiff_id)
  refine (jnorm_comp_clm (y:=x) L h.contDiffAt).trans ?_
  rw [jnorm_comp_add_left]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hn) k)
    (jnorm_nonneg ..)

lemma map_dil (hr : r ≠ 0) :
    volume.map (dil r a) =
      ENNReal.ofReal |(r^Module.finrank ℝ X)⁻¹| • volume := by
  change volume.map ((fun y => a + y) ∘ fun x => r • x) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ hr,
    Measure.map_smul _ (by fun_prop), map_add_left_eq_self]

end

section

variable [Lab] [Scene] {r : Hy ℝ}

lemma jet_dil_bound (hr : r ≲[b] 1) {f : Hy (X → F)}
    (hf : Ev (ContDiff ℝ ∞ f)) (k : ℕ) (a x : Hy X) :
    jnorm k (f ∘ dil r a) x ≲[b] jnorm k f (dil r a x) := by
  have he := hf.mono fun hi => jet_dil r a x hi k
  have hr' : max 1 |r| ^ k ≲[b] 1 := by
    simpa only [one_pow] using (show max 1 |r| ≲[b] 1 from .max (.refl _) hr.abs).pow k
  have hn : Ev (0 ≤ jnorm k (f ∘ dil r a) x) := .of_forall (jnorm_nonneg ..)
  ugrow [he, hn, hr']

lemma l2_dil (hr : 1 ≲[b] r) {f : Hy (X → ℝ)} {t : Hy ℝ}
    (hf : f ≲g[b, Gauge.L2 volume] t) (a : Hy X) :
    f ∘ dil r a ≲g[b, Gauge.L2 volume] t := by
  have hn : Ev (r ≠ 0) := by ugrow [hr]
  refine (hf.lmap_scale (t:=dil r a) (.of_forall (abs_nonneg _))
    (.of_forall (smooth_dil _ _).continuous.aemeasurable)
    (hn.mono fun hi => (map_dil r a hi).le)).trans ?_
  change Real.sqrt _ * t ≲[b] t
  have hr' := hr.pow (Module.finrank ℝ X)
  simp only [one_pow] at hr'
  ugrow [hr']

end

/-! ## Covering coordinates and periodic chart -/

lemma compact_cyl (r a b : ℝ) : IsCompact (cyl r a b) := by
  have h : cyl r a b = (fun z : ℝ × Y => tx z.1 z.2) ''
      (Icc a b ×ˢ {y | rad y ≤ r}) := by
    ext x
    refine ⟨fun hx => ⟨(_, _), ⟨hx.2, hx.1⟩, tx_sp _⟩, ?_⟩
    rintro ⟨⟨t,y⟩, ⟨ht,hy⟩, rfl⟩
    exact ⟨by rw [sp_tx]; exact hy, ht⟩
  rw [h]
  exact (isCompact_Icc.prod (isCompact_rad_le _)).image
    (continuous_fst.tx continuous_snd)

def botTile (x : X) : Λ 4 := fun i => ⌊x i⌋

def tile (x : X) : X := x - grid (botTile x)

lemma tile_cube (x : X) : tile x ∈ Icc (0:X) 1 :=
  ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩

lemma tile_per : TPer tile :=
  fun x k => funext fun i => Int.fract_add_intCast (x i) (k i)

def InnerCube (x : X) : Prop :=
  ∀ i, x i ∈ Icc (1/4:ℝ) (3/4)

lemma InnerCube.cube {x : X} (hx : InnerCube x) : x ∈ Icc (0:X) 1 :=
  ⟨fun i => le_trans (show (0:ℝ) ≤ _ by norm_num) (hx i).1,
   fun i => (hx i).2.trans (show _ ≤ (1:ℝ) by norm_num)⟩

lemma tile_over {x : X} (hx : x ∈ Icc (0:X) 1) :
    ∀ᶠ y in 𝓝 x, InnerCube (tile y) ∨ InnerCube y → tile y = y := by
  filter_upwards [Metric.ball_mem_nhds x (show (0:ℝ) < 1/8 by norm_num)] with y hy ht
  have hf (i) : botTile y i = 0 := by
    have hm : |y i - x i| < 1/8 :=
      lt_of_le_of_lt (norm_le_pi_norm (y-x) i)
        (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy)
    have he : tile y i = y i - botTile y i := rfl
    have he' : (botTile y i : ℝ) ∈ Ioo (-1:ℝ) 1 := by
      rcases ht with ht|ht
      · have hx0 : 0 ≤ x i := hx.1 i
        have hx1 : x i ≤ 1 := hx.2 i
        obtain ⟨hm₁,hm₂⟩ := abs_lt.mp hm
        constructor
        · rarith [he, hx0, (ht i).2, hm₁]
        · rarith [he, hx1, (ht i).1, hm₂]
      · have hz0 : 0 ≤ tile y i := (tile_cube y).1 i
        have hz1 : tile y i ≤ 1 := (tile_cube y).2 i
        constructor
        · rarith [he, hz1, (ht i).1]
        · rarith [he, hz0, (ht i).2]
    have lo : -1 < botTile y i := by exact_mod_cast he'.1
    have hi : botTile y i < 1 := by exact_mod_cast he'.2
    omega
  have he : grid (botTile y) = 0 :=
    funext fun i => by change (botTile y i : ℝ) = 0; rw [hf, Int.cast_zero]
  rw [tile, he, sub_zero]

section
variable [Lab] [Scene]

def R : Hy ℝ := L^2

lemma Rpos : Ev (0 < R) := Lp.mono fun hi => pow_pos hi 2
lemma Rsub : R ≲[b] 1 := by unfold R; ugrow [Lsub]
lemma Rbig : 1 ≲[b] R := by unfold R; ugrow [Lbig]
lemma Rinv : R⁻¹ ≲[b] 1 := by ugrow [Rbig]
lemma Rinv_big : 1 ≲[b] R⁻¹ := by ugrow [Rsub, Rbig]

section
variable [UIdx]

def org : X :=
  tx w.s 0 - fun _ => R/2

def forward : X → X := dil R org

def back : X → X := dil R⁻¹ (-(R⁻¹ • org))

def loc (x : X) : X := forward (tile x)

def offset (x : X) : X := org - R • grid (botTile x)

/-- The chart at any covering point. -/
def chart (x : X) : X → X := dil R (offset x)

lemma chart_eq (x y : X) :
    chart x y = forward (y - grid (botTile x)) := by
  unfold chart forward dil offset
  rw [smul_sub, ← add_sub_assoc, sub_add_eq_add_sub]

lemma chart_self (x : X) : chart x x = loc x :=
  chart_eq _ _

lemma loc_per : TPer loc :=
  fun _ _ => congrArg forward (tile_per ..)

lemma tendsto_chart (x : X) : Tendsto (chart x) (𝓝 x) (𝓝 (loc x)) := by
  rw [← chart_self]
  exact (smooth_dil _ _).continuous.continuousAt

lemma back_sub (x : X) : back x = R⁻¹ • (x-org) := by
  unfold back dil; rw [smul_sub, neg_add_eq_sub]

structure Ample : Prop where
  pos : 0 < R
  room : ∀ x ∈ w.full q, InnerCube (back x)

end

lemma ample : Ev Ample := by
  have he : Ev (2*q.D*L ≤ R/4) := by unfold R; ugrow [Lbig]
  have he' : Ev (q.R ≤ R/4) := by unfold R; ugrow [Lbig]
  filter_upwards [Rpos, hw, he, he'] with i hpos hw' hl' hr'
  refine ⟨hpos, fun x hx j => ?_⟩
  have hd : ‖x - tx w.s (0:Y)‖ ≤ R/4 := by
    conv_lhs => arg 1; lhs; rw [← tx_sp x]
    rw [← tx_sub, norm_tx, sub_zero]
    refine max_le ?_ (((norm_le_rad _).trans hx.1).trans hr')
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2.1)]
    exact ((sub_le_sub_right hx.2.2 _).trans hw'.length.2).trans hl'
  have hn : |x j - tx w.s (0:Y) j| ≤ R/4 := (norm_le_pi_norm _ j).trans hd
  obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn
  rw [back_sub]
  change R⁻¹ * (x j - (tx w.s (0:Y) j - R/2)) ∈ _
  constructor
  · exact (le_inv_mul_iff₀ hpos).mpr (by rarith [hn₁])
  · exact (inv_mul_le_iff₀ hpos).mpr (by rarith [hn₂])

variable [UIdx]

namespace Ample

variable (ha : Ample)
include ha

lemma forward_back (x : X) : forward (back x) = x := by
  unfold forward dil
  rw [back_sub, smul_inv_smul₀ ha.pos.ne', add_sub_cancel]

lemma back_forward (x : X) : back (forward x) = x := by
  unfold forward dil
  rw [back_sub, add_sub_cancel_left, inv_smul_smul₀ ha.pos.ne']

lemma around_cube {x : X} (hx : x ∈ Icc (0:X) 1) :
    ∀ᶠ y in 𝓝 x, loc y = forward y ∨ loc y ∉ w.full q ∧ forward y ∉ w.full q := by
  have h {z} (hz : forward z ∈ w.full q) : InnerCube z :=
    ha.back_forward z ▸ ha.room _ hz
  filter_upwards [tile_over hx] with y hy
  by_cases he : tile y = y
  · exact .inl (congrArg _ he)
  exact .inr ⟨fun hm => he (hy (.inl (h hm))), fun hm => he (hy (.inr (h hm)))⟩

lemma around (x : X) :
    ∀ᶠ y in 𝓝 x, loc y = chart x y ∨ loc y ∉ w.full q ∧ chart x y ∉ w.full q := by
  have ht : Tendsto (fun y => y-grid (botTile x)) (𝓝 x) (𝓝 (tile x)) :=
    (continuous_id.sub continuous_const).continuousAt
  filter_upwards [ht.eventually (ha.around_cube (tile_cube x))] with y hy
  have he := loc_per (y-grid (botTile x)) (botTile x)
  rw [sub_add_cancel] at he
  rw [chart_eq, he]
  exact hy

end Ample

def pull (f : X → F) : X → F := f ∘ loc

structure Housed (f : X → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero : ∀ x, x ∉ w.full q → f x = 0

namespace Housed
variable {f : X → F} (hf : Housed f) (ha : Ample)
include hf ha

lemma cube {x : X} (hx : x ∈ Icc (0:X) 1) :
    pull f =ᶠ[𝓝 x] f ∘ forward := by
  filter_upwards [ha.around_cube hx] with y hy
  exact hy.elim (congrArg f) fun ⟨h,h'⟩ =>
    (hf.zero _ h).trans (hf.zero _ h').symm

lemma near (x : X) : pull f =ᶠ[𝓝 x] f ∘ chart x := by
  filter_upwards [ha.around x] with y hy
  exact hy.elim (congrArg f) fun ⟨h,h'⟩ =>
    (hf.zero _ h).trans (hf.zero _ h').symm

lemma back_near {x : X} (hx : x ∈ w.full q) :
    pull f ∘ back =ᶠ[𝓝 x] f := by
  have ht : Tendsto back (𝓝 x) (𝓝 (back x)) := (smooth_dil _ _).continuous.continuousAt
  filter_upwards [ht.eventually (hf.cube ha (ha.room _ hx).cube)] with y hy
  exact hy.trans (congrArg f (ha.forward_back y))

lemma pull_smooth : ContDiff ℝ ∞ (pull f) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (hf.smooth.comp (smooth_dil ..)).contDiffAt.congr_of_eventuallyEq (hf.near ha x)

lemma pull_grad (x : X) : grad (pull f) x = R • grad f (loc x) := by
  rw [grad_congr (hf.near ha x), ← chart_self]
  exact grad_dil _ _ _ hf.smooth

lemma pull_wave (x : X) (a : Mat4) :
    wavePrincipal a (pull f) x = R^2 • wavePrincipal a f (loc x) := by
  rw [wavePrincipal_congr _ (hf.near ha x), ← chart_self]
  exact wave_dil _ _ _ hf.smooth _

end Housed

end

/-! ## Periodic data -/

lemma sob_nonneg (J : Set X) (k : ℕ) (f : X → F) :
    0 ≤ sob J k f :=
  Gauge.L_valid.norm_nonneg _

lemma nice_mem {J : Set X} (hJ : IsCompact J)
    {f : X → F} (hf : Nice J f) (k : ℕ) :
    (Gauge.L2 (volume.restrict J)).mem (jnorm k f) :=
  ⟨_, Gauge.ball.lof_integrable_sq <|
    ContinuousOn.integrableOn_compact hJ (fun x hx =>
      ((((hf x hx).of_le (natInf k)).continuousAt_jnorm.norm.pow 2).continuousWithinAt))⟩

section
variable [Lab] [Scene] {r s : Hy ℝ} {k : ℕ}
    {f g : Hy (X → F)}

structure Periodic (f : Hy (X → F)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  per : Ev (TPer f)

structure Energy (f : Hy (X → F)) (k : ℕ) (r : Hy ℝ) : Prop extends Periodic f where
  bound : jnorm k f ≲g[b, Gauge.L2 tvol] r

structure Peak (f : Hy (X → F)) (k : ℕ) (r : Hy ℝ) : Prop extends Periodic f where
  bound : ∀ x : Hy X, jnorm k f x ≲[b] r

namespace Periodic
section
omit [Lab] [Scene]

lemma zero : Periodic (F:=F) 0 :=
  ⟨.of_forall contDiff_const, .of_forall (fun _ _ => rfl)⟩

lemma add (hf : Periodic f) (hg : Periodic g) : Periodic (f + g) :=
  ⟨filter_all _i => ¡(hf.smooth) |>.add ¡(hg.smooth),
   filter_all _i => fun x j => congrArg₂ (fun x y : F => x + y) ((¡(hf.per)) x j) ((¡(hg.per)) x j)⟩

lemma sub (hf : Periodic f) (hg : Periodic g) : Periodic (f - g) :=
  ⟨filter_all _i => ¡(hf.smooth) |>.sub ¡(hg.smooth),
   filter_all _i => fun x j => congrArg₂ (fun x y : F => x - y) ((¡(hf.per)) x j) ((¡(hg.per)) x j)⟩

lemma clm (hf : Periodic f) (D : F →L[ℝ] G) : Periodic (D ∘ f) :=
  ⟨hf.smooth.mono fun hi => D.contDiff.comp hi,
   hf.per.mono fun hi x j => congrArg D (hi x j)⟩

lemma reg (hf : Periodic f) (k : ℕ) (x : Hy X) :
    Ev (ContDiffAt ℝ k f x) :=
  hf.smooth.mono fun hi => (hi.of_le (natInf k)).contDiffAt

end

lemma pull (hf : Ev (Housed f)) : Periodic (pull f) :=
  ⟨filter_all _i => (¡hf).pull_smooth ¡ample,
   .of_forall fun x j => congrArg f (loc_per x j)⟩

lemma jet_add (hf : Periodic f) (hg : Periodic g) (k : ℕ) (x : Hy X) :
    jnorm k (f + g) x ≲[b] jnorm k f x + jnorm k g x :=
  .of_le (.of_forall (jnorm_nonneg ..)) <|
    filter_all _i => jnorm_add ¡(hf.reg k x) ¡(hg.reg k x)

lemma jet_clm (hf : Periodic f) (D : F →L[ℝ] G) (k : ℕ) (x : Hy X) :
    jnorm k (D ∘ f) x ≲[b] jnorm k f x := by
  refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..))
    ((hf.reg k x).mono (jnorm_clm_comp D))) ?_
  ugrow []

end Periodic

lemma jet_pull (hf : Ev (Housed f)) (k : ℕ) (x : Hy X) :
    jnorm k (pull f) x ≲[b] jnorm k f (loc x) := by
  have he : Ev (jnorm k (pull f) x = jnorm k (f ∘ chart x) x) :=
    filter_all _i => jnorm_congr ((¡hf).near ¡ample x)
  have hm : jnorm k (f ∘ chart x) x ≲[b] jnorm k f (loc x) := by
    simp only [← chart_self]
    exact jet_dil_bound Rsub (hf.mono Housed.smooth) k (offset x) x
  ugrow [he, hm]

namespace Peak

lemma zero : Peak (F:=F) 0 k r :=
  ⟨.zero, fun _ => by simp only [jnorm_zero_fun]; ugrow []⟩

lemma trans (hf : Peak f k r) (h : r ≲[b] s) : Peak f k s :=
  ⟨hf.toPeriodic, fun x => (hf.bound x).trans h⟩

lemma add (hf : Peak f k r) (hg : Peak g k r) : Peak (f + g) k r :=
  ⟨hf.toPeriodic.add hg.toPeriodic, fun x =>
    (hf.jet_add hg.toPeriodic k x).trans ((hf.bound x).add (hg.bound x))⟩

lemma clm (hf : Peak f k r) (D : F →L[ℝ] G) : Peak (D ∘ f) k r :=
  ⟨hf.toPeriodic.clm D, fun x => (hf.jet_clm D k x).trans (hf.bound x)⟩

lemma pull (hf : Ev (Housed f)) (hp : ∀ y : Hy X, jnorm k f y ≲[b] r) :
    Peak (pull f) k r :=
  ⟨.pull hf, fun x => (jet_pull hf k x).trans (hp _)⟩

end Peak

namespace Energy

lemma zero : Energy (F:=F) 0 k r := by
  refine ⟨.zero, ?_⟩
  have he : Ev (jnorm k (0 : X → F) = 0) :=
    .of_forall (funext fun _ => jnorm_zero_fun)
  exact GBound.lzero.lcongr (he.mono fun e => EventuallyEq.of_eq e.symm)

lemma trans (hf : Energy f k r) (h : r ≲[b] s) : Energy f k s :=
  ⟨hf.toPeriodic, hf.bound.trans h⟩

lemma add (hf : Energy f k r) (hg : Energy g k r) : Energy (f + g) k r := by
  refine ⟨hf.toPeriodic.add hg.toPeriodic, hf.bound.lpair hg.bound fun x => ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)]
  exact hf.jet_add hg.toPeriodic k x

lemma clm (hf : Energy f k r) (D : F →L[ℝ] G) : Energy (D ∘ f) k r :=
  ⟨hf.toPeriodic.clm D, hf.bound.ldom fun x => by ugrow [hf.jet_clm D k x]⟩

lemma back_sob (hf : Energy f k r) {J : Hy (Set X)}
    (hJ : Ev (MeasurableSet J)) (hsub : Ev (J ⊆ w.full q))
    (he : Ev (∀ x ∈ J, g =ᶠ[𝓝 x] f ∘ back)) :
    sob J k g ≲[b] r := by
  change (Gauge.L2 (volume.restrict J)).norm (jnorm k g) ≲[b] r
  apply L_ev.norm
  have hbnd : (fun x => (Icc (0:X) 1).indicator (jnorm k f) (back x))
      ≲g[b, Gauge.L2 volume] r :=
    l2_dil Rinv_big (hf.bound.lindicator (.of_forall measurableSet_Icc)) (-(R⁻¹ • org))
  refine hbnd.lrestrict.ldomOn (fun x => x ∈ J)
    (hJ.mono fun h => ae_restrict_mem h) ?_
  intro x hx
  have hi : Ev ((Icc (0:X) 1).indicator (jnorm k f) (back x) = jnorm k f (back x)) :=
    filter_all _i => indicator_of_mem ((¡ample).room _ ((¡hsub) ¡hx)).cube _
  have hg : Ev (jnorm k g x = jnorm k (f ∘ back) x) :=
    filter_all _i => jnorm_congr ((¡he) x ¡hx)
  have hf' : jnorm k (f ∘ back) x ≲[b] jnorm k f (back x) :=
    jet_dil_bound Rinv hf.smooth k _ _
  ugrow [hi, hg, hf']

lemma pull (hf : Ev (Housed f)) (hb : jnorm k f ≲g[b, Gauge.L2 volume] r) :
    Energy (pull f) k r := by
  have ht : (fun x => jnorm k f (forward x)) ≲g[b, Gauge.L2 tvol] r :=
    (l2_dil Rbig hb org).lrestrict
  refine ⟨.pull hf, ht.ldomOn (fun x => x ∈ Icc (0:X) 1)
    (.of_forall (ae_restrict_mem measurableSet_Icc)) ?_⟩
  intro x hx
  have he : Ev (jnorm k (Inner.pull f) x = jnorm k (f ∘ forward) x) :=
    filter_all _i => jnorm_congr ((¡hf).cube ¡ample ¡hx)
  have hf' : jnorm k (f ∘ forward) x ≲[b] jnorm k f (forward x) :=
    jet_dil_bound Rsub (hf.mono Housed.smooth) k _ _
  ugrow [he, hf']

end Energy

end

/-! ## Masks -/

section
variable [Lab] [Scene]

structure Valid (J : Hy (Set X)) (c : Hy (X → ℝ)) : Prop where
  compact : Ev (IsCompact J)
  sub : Ev (J ⊆ w.full q)
  zero : Ev (∀ x, x ∉ J → c =ᶠ[𝓝 x] 0)
  smooth : Ev (ContDiff ℝ ∞ c)
  bound : ∀ x : Hy X, AllJetAt b 1 c x

variable {J : Hy (Set X)} {c : Hy (X → ℝ)} {f : Hy (X → F)} {k : ℕ} {r : Hy ℝ}

namespace Valid

lemma mul (hc : Valid J c) {J' : Hy (Set X)} {d : Hy (X → ℝ)} (hd : Valid J' d) :
    Valid J (c * d) where
  compact := hc.compact
  sub := hc.sub
  zero := hc.zero.mono fun hi x hx =>
    ((hi x hx).mul (EventuallyEq.refl _ d)).trans (EventuallyEq.of_eq (zero_mul _))
  smooth := filter_all _i => (¡(hc.smooth)).mul ¡(hd.smooth)
  bound x := by simpa only [one_mul] using! (hc.bound x).mul (hd.bound x)

lemma housed (hc : Valid J c) : Ev (Housed c) :=
  filter_all _i => ⟨¡(hc.smooth), fun x hx =>
    ((¡(hc.zero)) x fun he => hx ((¡(hc.sub)) he)).eq_of_nhds⟩

lemma peak (hc : Valid J c) (k : ℕ) : Peak (pull c) k 1 :=
  .pull hc.housed (fun x => (hc.bound x k).bound)

lemma smul_zero (hc : Valid J c) (f : Hy (X → F)) :
    Ev (∀ x, x ∉ J → c • f =ᶠ[𝓝 x] 0) := by
  refine hc.zero.mono fun hi x hx => ?_
  filter_upwards [hi x hx] with y hy
  exact show c y • f y = 0 by rw [show c y = 0 from hy, zero_smul]

lemma smul_housed (hc : Valid J c) (hf : Ev (Nice J f)) : Ev (Housed (c • f)) := by
  filter_upwards [hc.smooth, hf, hc.smul_zero f, hc.sub] with i hci hfi hz hj
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,
    fun x hx => (hz x fun h => hx (hj h)).eq_of_nhds⟩
  by_cases hx : x ∈ J
  · exact hci.contDiffAt.smul (hfi x hx)
  · exact contDiffAt_const.congr_of_eventuallyEq (hz x hx)

lemma torus (hc : Valid J c) (hf : Ev (Nice J f)) : Periodic (pull (c • f)) :=
  .pull (hc.smul_housed hf)

lemma jet_in (hc : Valid J c) (hf : Ev (Nice J f)) {x : Hy X} (hx : Ev (x ∈ J)) (k : ℕ) :
    jnorm k (c • f) x ≲[b] jnorm k f x := by
  refine Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..))
    (filter_all _i => jnorm_smul ((¡(hc.smooth)).of_le (natInf _)).contDiffAt
      (((¡hf) x ¡hx).of_le (natInf _)))) ?_
  ugrow [(hc.bound x k).bound]

lemma jet (hc : Valid J c) (hf : Ev (Nice J f)) (x : Hy X)
    (hx : Ev (x ∈ J) → jnorm k f x ≲[b] r) :
    jnorm k (c • f) x ≲[b] r := by
  by_cases h : Ev (x ∈ J)
  · exact (hc.jet_in hf h k).trans (hx h)
  have he : Ev (jnorm k (c • f) x = 0) :=
    filter_all _i => (jnorm_congr ((¡(hc.smul_zero f)) x ¡(ev_not.mpr h))).trans jnorm_zero_fun
  ugrow [he]

lemma smul_peak (hc : Valid J c) (hf : Ev (Nice J f))
    (hp : ∀ x : Hy X, Ev (x ∈ J) → jnorm k f x ≲[b] r) :
    Peak (pull (c • f)) k r :=
  .pull (hc.smul_housed hf) (fun x => hc.jet hf x (hp x))

lemma smul_energy (hc : Valid J c) (hf : Ev (Nice J f))
    (hb : sob J k f ≲[b] r) : Energy (pull (c • f)) k r := by
  have hb' : jnorm k f ≲g[b, Gauge.L2 (volume.restrict J)] r :=
    L_ev.iff.mpr ⟨filter_all _i => nice_mem ¡(hc.compact) ¡hf k, hb⟩
  refine .pull (hc.smul_housed hf)
    ((hb'.lindicator (hc.compact.mono fun hi => hi.measurableSet)).ldom fun x => ?_)
  simp only [Real.norm_eq_abs, abs_of_nonneg (jnorm_nonneg ..)]
  refine hc.jet hf x fun hx => ?_
  have he := hx.mono fun hi => indicator_of_mem hi (jnorm k f)
  ugrow [he]

lemma smul_energy_le (hc : Valid J c) (hf : Ev (Nice J f))
    (hb : Ev (sob J k f ≤ r)) : Energy (pull (c • f)) k r :=
  hc.smul_energy hf (.of_le (.of_forall (sob_nonneg ..)) hb)

end Valid

def Faint (f : Hy (X → F)) : Prop :=
  ∀ N : ℝ, Energy f (q.m-1) (h^N)

def Typed (f : Hy (X → F)) : Prop :=
  ∃ v : Hy (X → F), (∀ k : ℕ, Peak v k (h ^ (-q.P - k))) ∧ Faint (f-v)

lemma Faint.clm (hf : Faint f) (D : F →L[ℝ] G) : Faint (D ∘ f) :=
  fun N => (hf N).clm D

lemma Faint.typed (hf : Faint f) : Typed f :=
  ⟨0, fun _ => Peak.zero, by simp only [sub_zero]; exact hf⟩

lemma Typed.clm (hf : Typed f) (D : F →L[ℝ] G) : Typed (D ∘ f) := by
  obtain ⟨v,hp,hv⟩ := hf
  refine ⟨D ∘ v, fun k => (hp k).clm D, ?_⟩
  have he [UIdx] : D ∘ f - D ∘ v = D ∘ (f-v) :=
    funext fun _ => (map_sub D _ _).symm
  simp only [he]
  exact hv.clm D

lemma Valid.faint (hc : Valid J c) (hf : Ev (Nice J f))
    (hb : Ev (sob J (q.m-1) f ≤ h ^ UIdx.index)) :
    Faint (pull (c • f)) :=
  fun N => (hc.smul_energy_le hf hb).trans (index_small N)

lemma Valid.typed (hc : Valid J c) (hf : Ev (Nice J f))
    (ht : Ev (TypeOne J (q.m-1) UIdx.index h q.P f)) :
    Typed (pull (c • f)) := by
  obtain ⟨v,hv⟩ := ev_exists.mp ht
  refine ⟨pull (c • v), fun k => hc.smul_peak hv.left ?_, ?_⟩
  · intro x hx
    exact .of_le (.of_forall (jnorm_nonneg ..))
      (filter_all _i => (¡hv).2.1 k ¡(ev_index k) x ¡hx)
  · have he [UIdx] : pull (c • f) - pull (c • v) = pull (c • (f-v)) :=
      funext fun x => (smul_sub (c (loc x)) (f (loc x)) (v (loc x))).symm
    simp only [he]
    exact hc.faint
      (filter_all _i => fun x hx => ((¡hf) x hx).sub ((¡hv).1 x hx))
      hv.right.right

end

/-! ## Periodic setup -/

section
variable [Lab] [Scene]

def apron : Hy (X → ℝ) := mask (core 2)
def patch : Hy (X → ℝ) := mask (core 4)
def hearth : Hy (X → ℝ) := mask (core 6)
def porch : Hy (X → ℝ) := mask early
def centre : Hy (X → ℝ) := mask (halo 1)

lemma core_valid {j : ℝ} (hj : 1 ≤ j) : Valid (w.full q) (mask (core j)) where
  compact := .of_forall fun [UIdx] => compact_cyl ..
  sub := .of_forall id
  zero := .of_forall fun _ hx =>
    mask_core_zero (fun hy => hx (core_sub (j:=0) le_rfl hy)) (by simpa using hj)
  smooth := .of_forall (mask_smooth _)
  bound := mask_sym _

lemma apron_valid : Valid (w.full q) apron := core_valid (by norm_num)
lemma patch_valid : Valid (w.full q) patch := core_valid (by norm_num)
lemma hearth_valid : Valid (w.full q) hearth := core_valid (by norm_num)

lemma porch_valid : Valid (w.initial q) porch where
  compact := .of_forall fun [UIdx] => compact_cyl ..
  sub := long.mono fun hi x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.trans (by rarith [hi, hq.d])⟩
  smooth := .of_forall (mask_smooth _)
  bound := mask_sym _
  zero := by
    refine .of_forall fun x hx => mask_zero fun y hy hd => hx ?_
    have hf := core_sub (j:=0) le_rfl (core_near hy.1 (hd.trans (by rarith [pad_pos])))
    exact ⟨hf.1, hf.2.1,
      by rarith [hy.2, (abs_le.mp (time_lip x y)).2, hd, pad_time, hq.d]⟩

lemma centre_valid : Valid (w.full q) centre where
  compact := .of_forall fun [UIdx] => compact_cyl ..
  sub := .of_forall id
  smooth := .of_forall (mask_smooth _)
  bound := mask_sym _
  zero := halo_core.mono fun hi _ hx =>
    mask_halo_zero (fun hy => hx (core_sub (by norm_num) (hi hy))) (by norm_num)

section

/-! ### The masked data -/

def fieldU : Hy (X → E) := pull (apron • w.u)
def fieldA : Hy (X → Mat4) := pull (patch • w.a)
def fieldB : Hy (X → Lower E) := pull (patch • w.b)
def fieldF : Hy (X → E) := pull (patch • w.f)

def Rough : Prop := Ev (w.RoughCase q UIdx.index)

lemma niceU : Ev (Nice (w.full q) w.u) := hw.mono fun hi => hi.nice_u
lemma niceA : Ev (Nice (w.full q) w.a) := hw.mono fun hi => hi.nice_a
lemma niceB : Ev (Nice (w.full q) w.b) := hw.mono fun hi => hi.nice_b
lemma niceF : Ev (Nice (w.full q) w.f) := hw.mono fun hi => hi.nice_f

lemma periodicU : Periodic fieldU := apron_valid.torus niceU
lemma periodicA : Periodic fieldA := patch_valid.torus niceA
lemma periodicB : Periodic fieldB := patch_valid.torus niceB
lemma periodicF : Periodic fieldF := patch_valid.torus niceF

lemma boundU : Energy fieldU q.m (h ^ (-q.P)) :=
  apron_valid.smul_energy_le niceU (hw.mono fun hi => hi.bound)

lemma lowA : Peak fieldA 20 1 :=
  patch_valid.smul_peak niceA fun _ hx =>
    (Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
      (filter_all _i => (¡hw).low_a _ ¡hx)).trans (.const l.B)

lemma lowB : Peak fieldB 20 1 :=
  patch_valid.smul_peak niceB fun _ hx =>
    (Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
      (filter_all _i => (¡hw).low_b _ ¡hx)).trans (.const l.B)

lemma typedA (hr : ¬Rough) : Typed fieldA :=
  patch_valid.typed niceA ((Scene.data.resolve_right hr).mono fun hi => hi.a)
lemma typedB (hr : ¬Rough) : Typed fieldB :=
  patch_valid.typed niceB ((Scene.data.resolve_right hr).mono fun hi => hi.b)
lemma typedF : Typed fieldF := by
  rcases Scene.data with h|h
  · exact patch_valid.typed niceF (h.mono fun hi => hi.f)
  · exact (patch_valid.faint niceF (h.mono fun hi => hi.f)).typed

lemma Rough.boundA (hr : Rough) : Energy fieldA (q.m-1) (h ^ (-q.P)) :=
  patch_valid.smul_energy_le niceA (hr.mono fun hi => hi.a)
lemma Rough.boundB (hr : Rough) : Energy fieldB (q.m-1) (h ^ (-q.P)) :=
  patch_valid.smul_energy_le niceB (hr.mono fun hi => hi.b)
lemma Rough.faintU (hr : Rough) : Faint fieldU :=
  apron_valid.faint niceU (hr.mono fun hi => hi.u)

lemma maskedU [UIdx] (c : X → ℝ) :
    pull c • fieldU = pull ((c * apron) • w.u) :=
  funext fun x => (mul_smul (c (loc x)) (apron (loc x)) (w.u (loc x))).symm

lemma porch_energy : Energy (pull porch • fieldU) q.m (h ^ (-q.P₀)) := by
  simp only [maskedU]
  refine (porch_valid.mul apron_valid).smul_energy_le ?_ (hw.mono fun hi => hi.init)
  exact filter_all _i => fun x hx => (¡niceU) x ((¡(porch_valid.sub)) hx)

lemma centre_energy : Energy (pull centre • fieldU) q.m (h ^ (-q.P)) := by
  simp only [maskedU]
  exact (centre_valid.mul apron_valid).smul_energy_le niceU (hw.mono fun hi => hi.bound)

lemma Rough.centre_faint (hr : Rough) : Faint (pull centre • fieldU) := by
  simp only [maskedU]
  exact (centre_valid.mul apron_valid).faint niceU (hr.mono fun hi => hi.u)

/-! ### The periodic equation -/

omit [Lab] [Scene] in
lemma wave_smul (r : ℝ) (a : Mat4) (f : X → F) (x : X) :
    wavePrincipal (r • a) f x = r • wavePrincipal a f x := by
  simp only [wavePrincipal, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]

lemma patch_pde : Ev (∀ x, wavePrincipal (patch x • w.a x) (apron • w.u) x =
    (patch x • w.b x) ((apron • w.u) x, grad (apron • w.u) x) + patch x • w.f x) := by
  filter_upwards [hw] with i hi x
  rw [wave_smul, smul_apply, ← smul_add]
  by_cases hx : x ∈ core 2
  · have he : apron • w.u =ᶠ[𝓝 x] w.u := by
      filter_upwards [mask_one hx] with y hy
      change mask (core 2) y • w.u y = _
      rw [hy, one_smul]
    rw [wavePrincipal_congr _ he, he.eq_of_nhds, grad_congr he,
      hi.pde x (core_sub (by norm_num) hx)]
  have he : patch x = 0 :=
    (mask_core_zero (j:=4) hx (by norm_num)).eq_of_nhds
  rw [he, zero_smul, zero_smul]

lemma torus_pde : Ev (∀ x, wavePrincipal (fieldA x) fieldU x =
    R^2 • (fieldB x (fieldU x, R⁻¹ • grad fieldU x) + fieldF x)) := by
  filter_upwards [apron_valid.smul_housed niceU, ample, patch_pde] with i hu ha he x
  unfold fieldU
  rw [hu.pull_wave ha, hu.pull_grad ha, inv_smul_smul₀ ha.pos.ne']
  exact congrArg (R^2 • ·) (he (loc x))

lemma fieldA_sym : Ev (∀ x, (fieldA x).IsSymm) := by
  filter_upwards [hw, patch_valid.zero] with i hi hz x
  change (patch (loc x) • w.a (loc x)).IsSymm
  by_cases hx : loc x ∈ w.full q
  · exact (hi.sym _ hx).smul _
  have he : patch (loc x) = 0 := (hz _ hx).eq_of_nhds
  rw [he, zero_smul]
  exact Matrix.isSymm_zero

/-- Agreement of the data on the good region. -/
lemma on_patch : Ev (∀ x, loc x ∈ core 4 →
    fieldA x = w.a (loc x) ∧ grad fieldA x = R • grad w.a (loc x) ∧
      fieldB x = w.b (loc x)) := by
  filter_upwards [ample, patch_valid.smul_housed niceA] with i ha hi x hx
  have he : patch • w.a =ᶠ[𝓝 (loc x)] w.a := by
    filter_upwards [mask_one hx] with y hy
    change mask _ y • w.a y = _
    rw [hy, one_smul]
  refine ⟨he.eq_of_nhds, ?_, ?_⟩
  · unfold fieldA
    rw [hi.pull_grad ha, grad_congr he]
  · change mask _ (loc x) • w.b (loc x) = _
    rw [(mask_one hx).eq_of_nhds, one_smul]

end

/-! ### Mask support properties -/

lemma pull_constant [UIdx] {f : X → ℝ} (hf : Housed f) (ha : Ample)
    {x : X} {c : ℝ} (he : f =ᶠ[𝓝 (loc x)] (fun _ => c)) :
    pull f =ᶠ[𝓝 x] fun _ => c :=
  (hf.near ha x).trans (he.comp_tendsto (tendsto_chart x))

lemma centre_zero : Ev (∀ x, loc x ∉ halo 2 → pull centre =ᶠ[𝓝 x] 0) :=
  filter_all _i => fun _ hx => pull_constant ¡(centre_valid.housed) ¡ample
    (mask_halo_zero hx (by norm_num))

lemma hearth_zero [UIdx] {x : X} (hx : loc x ∉ core 4) : pull hearth x = 0 :=
  (mask_core_zero (j:=6) hx (by norm_num)).eq_of_nhds

lemma hearth_le [UIdx] (x : X) : pull hearth x ≤ 1 :=
  (mask_range _ _).2

lemma hearth_one : Ev (∀ x, loc x ∈ core 6 → pull hearth =ᶠ[𝓝 x] 1) :=
  filter_all _i => fun _ hx => pull_constant ¡(hearth_valid.housed) ¡ample (mask_one hx)

lemma porch_one : Ev (∀ x, loc x ∈ early → pull porch =ᶠ[𝓝 x] 1) :=
  filter_all _i => fun _ hx => pull_constant ¡(porch_valid.housed) ¡ample (mask_one hx)

/-! ## Sufficient estimate for the periodic fields -/

def Tuned (f : Hy (X → F)) : Prop :=
  ∃ v : Hy (X → F),
    (∀ k : ℕ, Peak v k (h ^ (-q.P - 9 - (1+q.ε)*k))) ∧
    Energy (f - v) q.m (h ^ (q.A+1)) ∧
    (Rough → Ev (v = 0))

namespace Tuned
variable {f g : Hy (X → F)}

lemma of_energy (hf : Energy f q.m (h ^ (q.A+1))) : Tuned f :=
  ⟨0, fun _ => Peak.zero, by simp only [sub_zero]; exact hf, fun _ => .of_forall rfl⟩

lemma add (hf : Tuned f) (hg : Tuned g) : Tuned (f + g) := by
  obtain ⟨v,hp,he,hz⟩ := hf
  obtain ⟨v',hp',he',hz'⟩ := hg
  refine ⟨v+v', fun k => (hp k).add (hp' k), ?_, fun hr => ?_⟩
  · simp only [add_sub_add_comm]
    exact he.add he'
  · filter_upwards [hz hr, hz' hr] with i hi hi'
    rw [hi, hi', zero_add]

lemma clm (hf : Tuned f) (D : F →L[ℝ] G) : Tuned (D ∘ f) := by
  obtain ⟨v,hp,he,hz⟩ := hf
  refine ⟨D ∘ v, fun k => (hp k).clm D, ?_, fun hr => ?_⟩
  · have heq [UIdx] : D ∘ f - D ∘ v = D ∘ (f-v) :=
      funext fun _ => (map_sub D _ _).symm
    simp only [heq]
    exact he.clm D
  · filter_upwards [hz hr] with i hi
    rw [hi]; exact funext fun _ => map_zero D

lemma sum {ι : Type*} (t : Finset ι) {f : Hy (ι → X → F)}
    (hf : ∀ i ∈ t, Tuned (f i)) : Tuned (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact of_energy Energy.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self ..)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Tuned

lemma target_sub : Ev (w.target q ⊆ w.full q) := by
  refine halo_core.mono fun hi x hx => core_sub (by norm_num)
    (hi (halo_mono (i:=0) (by norm_num) ?_))
  rwa [halo_zero]

lemma centre_back : Ev (∀ x ∈ w.target q,
    (pull centre • fieldU) ∘ back =ᶠ[𝓝 x] w.u) := by
  filter_upwards [target_sub, ample, halo_core,
    (centre_valid.mul apron_valid).smul_housed niceU] with i hs ha hc hf x hx
  have hx' : x ∈ halo 0 := by rwa [halo_zero]
  have hp : apron =ᶠ[𝓝 x] (fun _ => 1) :=
    mask_one (core_mono (by norm_num) (hc (halo_mono (by norm_num) hx')))
  have hp' : centre =ᶠ[𝓝 x] (fun _ => 1) :=
    mask_one (halo_mono (by norm_num) hx')
  rw [maskedU]
  refine (hf.back_near ha (hs hx)).trans ?_
  filter_upwards [hp,hp'] with y hy hy'
  change (centre y * apron y) • w.u y = _
  rw [hy, hy', one_mul, one_smul]

theorem goal_of_tuned (ht : Tuned (pull centre • fieldU)) : Goal := by
  obtain ⟨v,hp,he,hz⟩ := ht
  have herror : Ev (sob (w.target q) q.m (w.u - v ∘ back) ≤ w.h ^ q.A) := by
    have herror' : sob (w.target q) q.m (w.u - v ∘ back) ≲[b] h ^ (q.A+1) :=
      he.back_sob (.of_forall (compact_cyl ..).measurableSet) target_sub
        (centre_back.mono fun hi x hx => (hi x hx).symm.sub (EventuallyEq.refl _ (v ∘ back)))
    change Ev (_ ≤ h ^ q.A)
    ugrow [herror', hpow_lt (lt_add_one q.A), hpow q.A]
  constructor
  · intro n
    have hj : Ev (∀ k ∈ Iic n, ∀ x, jnorm k (v ∘ back) x ≤
        h ^ (-q.P - 10 - (1+q.ε)*k)) := by
      refine (finite_Iic n).eventually_all.mpr fun k _ => ev_forall.mpr fun x => ?_
      have hb : jnorm k (v ∘ back) x ≲[b] h ^ (-q.P - 9 - (1+q.ε)*k) :=
        (jet_dil_bound Rinv (hp k).smooth k _ _).trans ((hp k).bound _)
      have hl : -q.P - 10 - (1+q.ε)*k < -q.P - 9 - (1+q.ε)*k := by rarith []
      ugrow [hb, hpow_lt hl, hpow (-q.P - 10 - (1+q.ε)*k)]
    exact filter_all _i => ⟨_, (¡((hp 0).smooth)).comp (smooth_dil ..), ¡hj, ¡herror⟩
  · intro hr
    filter_upwards [herror, hz hr] with i hi h0
    have e : v ∘ back = 0 := by rw [h0]; rfl
    rwa [e, sub_zero] at hi

end

/-! ## Scalar system

We also record the component form. Fourier and PDO steps can then
work exclusively with complex scalar operations. The component
count is `Module.finrank` (there need not be any components).
-/

def entry (s t : Fin 4) : Mat4 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    (Matrix.entryLinearMap ℝ ℝ s t).toContinuousLinearMap

lemma pd_image {f : X → F} (hf : ContDiff ℝ ∞ f)
    (D : F →L[ℝ] G) (s : Fin 4) :
    pd s (D ∘ f) = D ∘ (pd s f) :=
  funext fun x => pd_clm_comp D (hf.differentiable (by simp) x)

lemma wave_image {f : X → F} (hf : ContDiff ℝ ∞ f)
    (D : F →L[ℝ] G) (a : Mat4) (x : X) :
    wavePrincipal a (D ∘ f) x = D (wavePrincipal a f x) := by
  simp only [wavePrincipal, map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [pd_image hf, pd_image (hf.pd t (by simp))]
  rfl

section
variable [Lab]

abbrev J := Fin (Module.finrank ℝ E)
def basis : Module.Basis J ℝ E := Module.finBasis ℝ E

def sample (i : J) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (basis.coord i).toContinuousLinearMap

def place (i : J) : ℂ →L[ℝ] E := Complex.reCLM.smulRight (basis i)

lemma sample_inv (u : E) : ∑ i : J, place i (sample i u) = u :=
  basis.sum_repr u

abbrev Input := E × (Fin 4 → E)

def readout (i : J) (v : Input) : Lower E →L[ℝ] ℂ :=
  (sample i).comp (ContinuousLinearMap.apply ℝ E v)
def read₀ (i j : J) := readout i (basis j,0)
def read₁ (i j : J) (s : Fin 4) := readout i (0,Pi.single s (basis j))

lemma bits (u : E) (p : Fin 4 → E) :
    ∑ j : J, ((basis.coord j u) • ((basis j,0) : Input) +
      ∑ s, (basis.coord j (p s)) • (0,Pi.single s (basis j))) = (u,p) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.fst_add, Prod.smul_fst, smul_zero,
      Finset.sum_const_zero, add_zero]
    exact basis.sum_repr u
  · simp only [Prod.snd_sum, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    funext s
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Eq.trans ?_ (basis.sum_repr (p s))
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single s]
    · rw [Pi.single_eq_same]
      rfl
    · intro t _ ht
      rw [Pi.single_eq_of_ne ht.symm, smul_zero]
    · simp

lemma read_bits (i : J) (b' : Lower E) (u : E) (p : Fin 4 → E) :
    sample i (b' (u,p)) =
      ∑ j, (read₀ i j b' * sample j u + ∑ s, read₁ i j s b' * sample j (p s)) := by
  rw [← bits]
  simp only [map_sum, map_add, map_smul, Complex.real_smul]
  refine Finset.sum_congr rfl fun j _ =>
    congrArg₂ _ (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

variable [Scene]

def soln (i : J) : Hy (X → ℂ) := sample i ∘ fieldU
def rhs (i : J) : Hy (X → ℂ) := sample i ∘ fieldF
def topC (s t : Fin 4) : Hy (X → ℂ) := entry s t ∘ fieldA
def botC (i j : J) : Hy (X → ℂ) := read₀ i j ∘ fieldB
def midC (i j : J) (s : Fin 4) : Hy (X → ℂ) := read₁ i j s ∘ fieldB

lemma component_eq (i : J) : Ev (
    ∑ s, ∑ t, topC s t * pd s (pd t (soln i)) =
      (∑ j, (R^2 • (botC i j * soln j) +
        R • ∑ s, midC i j s * pd s (soln j))) + R^2 • rhs i) := by
  filter_upwards [periodicU.smooth, torus_pde, Rpos] with n hu he hr
  funext x
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, Pi.add_apply]
  change wavePrincipal (fieldA x) (sample i ∘ fieldU) x = _
  rw [wave_image hu, he x, map_smul, map_add, read_bits, smul_add]
  refine congrArg₂ _ ?_ rfl
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun s _ => ?_)
  unfold soln
  rw [Pi.smul_apply, map_smul, mul_smul_comm, smul_smul, sq, mul_assoc,
    mul_inv_cancel₀ hr.ne', mul_one, pd_image hu]
  rfl

/-- Regularity of each coefficient about to be paraproduct-truncated. -/
structure Coef (a : Hy (X → ℂ)) : Prop where
  low : Peak a 20 1
  typed : ¬ Rough → Typed a
  rough : Rough → Energy a (q.m-1) (h ^ (-q.P))

lemma coef_top (s t : Fin 4) : Coef (topC s t) where
  low := lowA.clm _
  typed hr := (typedA hr).clm _
  rough hr := hr.boundA.clm _

lemma coef_lower (D : Lower E →L[ℝ] ℂ) : Coef (D ∘ fieldB) where
  low := lowB.clm D
  typed hr := (typedB hr).clm D
  rough hr := hr.boundB.clm D

lemma coef_mid (i j : J) (s : Fin 4) : Coef (midC i j s) := coef_lower _
lemma coef_bot (i j : J) : Coef (botC i j) := coef_lower _

lemma rhs_reg (i : J) : Periodic (rhs i) := periodicF.clm _
lemma rhs_typed (i : J) : Typed (rhs i) := typedF.clm _

lemma soln_energy (i : J) : Energy (soln i) q.m (h ^ (-q.P)) :=
  boundU.clm _

lemma soln_faint (i : J) (hr : Rough) : Faint (soln i) :=
  hr.faintU.clm _

lemma sample_soln [UIdx] (c : X → ℝ) (i : J) :
    c • soln i = sample i ∘ (c • fieldU) :=
  funext fun _ => (map_smul (sample i) _ _).symm

lemma soln_porch (i : J) : Energy (pull porch • soln i) q.m (h ^ (-q.P₀)) := by
  simp only [sample_soln]
  exact porch_energy.clm _

lemma soln_centre (i : J) : Energy (pull centre • soln i) q.m (h ^ (-q.P)) := by
  simp only [sample_soln]
  exact centre_energy.clm _

lemma soln_centre_faint (i : J) (hr : Rough) : Faint (pull centre • soln i) := by
  simp only [sample_soln]
  exact hr.centre_faint.clm _

theorem goal_of_components (ht : ∀ i, Tuned (pull centre • soln i)) : Goal := by
  have he [UIdx] : ∑ i, place i ∘ (pull centre • soln i) = pull centre • fieldU := by
    simp only [sample_soln]
    funext x
    rw [Finset.sum_apply]
    exact sample_inv _
  apply goal_of_tuned
  simpa only [he] using Tuned.sum Finset.univ
    (f:=fun i => place i ∘ (pull centre • soln i)) (fun i _ => (ht i).clm (place i))

end

/-! ## The rate

Finalize the choice of the transport rate `S` needed in this lab.
Only limiting symbols at normalized characteristic points matter.
The rate must beat the total charge for all lower order coefficients
in the positive commutator estimate.
-/

variable [Lab]

/-- Model for the order-one part of the para-equation's Weyl symbol,
normalized to physical units. The principal symbol is positive
`quad` (meaning plus sign); the differentiated coefficient
terms come from placing the coefficient left of both D's. -/
def model (i j : J) (d : GradMat) (b' : Lower E) (n : X) : ℂ :=
  (if i = j then ∑ s, ∑ t, (Complex.I/2 *
      (entry s t (d s) * n t + entry s t (d t) * n s)) else 0) +
    ∑ s, Complex.I * (read₁ i j s b' * n s)

def Frame.model (i j : J) (p : Frame) : ℂ :=
  Inner.model i j p.D p.2.1 p.N

lemma model_cont (i j : J) : Continuous (Frame.model i j) := by
  unfold Frame.model model Frame.D Frame.N
  split <;> fun_prop

def count : ℝ := Fintype.card J

def Wins (s : ℝ) : Prop :=
  ∀ p ∈ frames, ∀ i, count + 3 + ∑ j, ‖Frame.model i j p‖^2 <
    2 * |α p.A p.N| * s

lemma exists_wins : ∃ s > 0, Wins s := by
  let f (p : Frame) :=
    (count + 3 + ∑ i, ∑ j, ‖Frame.model i j p‖^2) / (2 * |α p.A p.N|)
  have hc : ContinuousOn f frames := by
    have ha : Continuous (fun p : Frame => α p.A p.N) :=
      α_cd.continuous.comp (continuous_fst.fst.prodMk continuous_snd.snd)
    exact (continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (model_cont i j).norm.pow 2)).continuousOn.div
      (continuous_const.mul ha.abs).continuousOn (fun _ hp =>
        mul_ne_zero (by norm_num) (abs_ne_zero.mpr (Frame.α_ne hp)))
  obtain ⟨C,hC⟩ := (frames_compact.image_of_continuousOn hc).bddAbove
  refine ⟨|C|+1, by positivity, fun p hp i => ?_⟩
  have hl : f p < |C|+1 :=
    ((hC (mem_image_of_mem _ hp)).trans (le_abs_self _)).trans_lt (lt_add_one _)
  have hpos : 0 < 2 * |α p.A p.N| := mul_pos (by norm_num) (abs_pos.mpr (Frame.α_ne hp))
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀' hpos).mp hl)
  exact add_le_add (le_refl _) (Finset.single_le_sum
    (f:=fun i => ∑ j, ‖Frame.model i j p‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma rate_reduction (h : ∀ [Scene], Wins S → Goal) : HasRate :=
  let ⟨s,hs,hw⟩ := exists_wins
  ⟨s, hs, fun e => h (by rw [e]; exact hw)⟩

variable [Scene]

def fieldD : Hy (X → GradMat) := fun x => R⁻¹ • grad fieldA x

def fieldModel (i j : J) : Hy (X → X → ℂ) :=
  fun x n => model i j (fieldD x) (fieldB x) n

/--
A characteristically localized model for the para-symbol:
* `v` will be ∂ξ p / λ, `f` will be −∂x p / (R λ²),
* `d` the lower terms of the Weyl symbol divided by R λ.
All comparisons are on the periodic side.
-/
structure Probe (x n v f : Hy X) (d : Hy (J → J → ℂ)) : Prop where
  region : Ev (loc x ∈ core 4)
  unit : n ⬝ᵥ n - 1 ≺[b] 1
  char : quad (fieldA x) n ≺[b] 1
  vel : ‖v - rise (fieldA x) n‖ ≺[b] 1
  force : ‖f + qGrad (fieldD x) n‖ ≺[b] 1
  lower : ∀ i j : J, ‖d i j - fieldModel i j x n‖ ≺[b] 1

variable {x n v f : Hy X} {d : Hy (J → J → ℂ)}

namespace Probe
variable (g : Probe x n v f d)
include g

lemma full : Ev (loc x ∈ w.full q) :=
  g.region.mono fun hi => core_sub (by norm_num) hi

lemma data : Ev (fieldA x = w.a (loc x) ∧ fieldD x = grad w.a (loc x) ∧
    fieldB x = w.b (loc x)) := by
  filter_upwards [g.region, on_patch, Rpos] with i hx he hr
  obtain ⟨h₁,h₂,h₃⟩ := he _ hx
  exact ⟨h₁, by rw [fieldD, h₂, inv_smul_smul₀ hr.ne'], h₃⟩

lemma char_ref : quad (ag (loc x)) n ≺[b] 1 := by
  obtain ⟨N,_,hn⟩ := near_direction n g.unit.strict
  obtain ⟨P,hP⟩ := exists_near_of_norm_le (x:=jet w.a (loc x)) (C:=l.B)
    (filter_all _i => (jet_bound _ _).trans
      ((jnorm_mono (by decide)).trans ((¡hw).low_a _ ¡(g.full))))
  have hm : Match fast P (jet w.a (loc x)) (jet ag (loc x)) :=
    ⟨hP, coeff_close g.full⟩
  have hm' : Match fast P.1 (ag (loc x)) (fieldA x) :=
    hm.fst.symm.replace (g.data.left.mono fun hi => hi.symm)
  have hd : quad (ag (loc x)) n - quad (fieldA x) n ≺[b] 1 :=
    (hm'.quad (.refl _ hn)).diff
  simpa only [sub_add_cancel] using
    (show quad (ag (loc x)) n - quad (fieldA x) n + quad (fieldA x) n ≺[b] 1 by ugrow [hd,g.char])

variable {p : Frame}

lemma principal (hp : OnFrame (loc x) n p) :
    Match fast p.1 (jet ag (loc x)) (fieldA x,fieldD x) :=
  hp.principal.symm.replace (g.data.mono fun hi => Prod.ext hi.1.symm hi.2.1.symm)

lemma match_v (hp : OnFrame (loc x) n p) :
    Match fast (rise p.A p.N) (rise (ag (loc x)) n) v := by
  refine ((g.principal hp).fst.rise (.refl _ hp.direction)).trans_dist ?_
  simp only [dist_eq_norm']
  exact g.vel

lemma match_f (hp : OnFrame (loc x) n p) :
    Match fast (-qGrad p.D p.N) (-qGrad (grad ag (loc x)) n) f := by
  refine ((g.principal hp).snd.qGrad (.refl _ hp.direction)).neg.trans_dist ?_
  simp only [dist_eq_norm', sub_neg_eq_add]
  exact g.force

lemma time (hp : OnFrame (loc x) n p) :
    Near (𝓝 (α p.A p.N)) (v 0) :=
  (g.match_v hp).right.map_nhds (continuous_apply 0).continuousAt

lemma near_d (hp : OnFrame (loc x) n p) (i j : J) :
    Near (𝓝 (Frame.model i j p)) (d i j) := by
  have hb : Near (𝓝 p.2.1) (fieldB x) :=
    hp.lower.congr (g.data.mono fun hi => hi.2.2.symm)
  have hn := (g.principal hp).right.prodMk (hb.prodMk hp.direction)
  have hm : Near (𝓝 (Frame.model i j p)) (fieldModel i j x n) :=
    hn.map_nhds (model_cont i j).continuousAt
  apply hm.trans_dist
  simp only [dist_eq_norm']
  exact near_zero (g.lower i j).strict

lemma frame : ∃ p, OnFrame (loc x) n p :=
  exists_frame g.full g.unit g.char_ref

lemma regular : ∃ a : ℝ, a ≠ 0 ∧ Near (𝓝 a) (v 0) := by
  obtain ⟨p,hp⟩ := g.frame
  exact ⟨_, Frame.α_ne hp.mem, g.time hp⟩

lemma nz : Ev (v 0 ≠ 0) :=
  let ⟨_,ha,h⟩ := g.regular
  h.ev_ne (.const 0) ha

lemma charge (hw : Wins S) (i : J) :
    Ev (count + 3 + ∑ j, ‖d i j‖^2 < 2 * |v 0| * S) := by
  obtain ⟨p,hp⟩ := g.frame
  have hsum : Near (𝓝 (∑ j, ‖Frame.model i j p‖^2)) (∑ j, ‖d i j‖^2) :=
    tendsto_finsetSum _ fun j _ => (g.near_d hp i j).norm.pow 2
  exact ((Near.const _).add hsum).ev_lt
    (((Near.const 2).mul (g.time hp).norm).mul (.const S)) (hw p hp.mem i)

lemma step : RayStep (loc x) n ((v 0)⁻¹ • v) ((v 0)⁻¹ • f) (v 0) := by
  obtain ⟨p,hp⟩ := g.frame
  have he (y : Hy X) : Ev (y = v 0 • (v 0)⁻¹ • y) :=
    g.nz.mono fun hi => (smul_inv_smul₀ hi _).symm
  refine ⟨g.region, g.unit, g.char_ref, ?_, ?_, ?_⟩
  · exact g.nz.mono fun hi => inv_mul_cancel₀ hi
  · exact ((g.match_v hp).replace (he v)).symm.sub_err
  · simpa only [sub_neg_eq_add] using! ((g.match_f hp).replace (he f)).symm.sub_err

end Probe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.High.Inner
