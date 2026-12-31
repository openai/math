module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Reg.Fluid
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import OAI.Analysis.Fourier.RectangularTorus.Lattice
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Cube
public import OAI.Analysis.Calculus.JetBounds.Inverse
public import OAI.Analysis.Calculus.JetBounds.Taylor


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Reg

open VortexLayer Phys
open Set Filter Metric
open scoped FastVector Topology ContDiff

/-! ## Global warp and tangent -/

section

open Pack

variable {g : Grid}

namespace Fluid
variable (f : Fluid g) (u : ℝ)

/-- Position displacement in physical reference space. -/
def step (x : R3) := g.R⁻¹ • P (f.core u x)
/-- Putative parameter variation of position in physical reference space. -/
def vel (x : R3) := g.R⁻¹ • Y (f.core u x)

/-- Registration map `Γ`, from reference to actual physical space. -/
def warp (x : R3) := x + f.step u x
def warpInv : R3 → R3 := Function.invFun (f.warp u)
/-- Position variation, unwarped to actual points. -/
def Z := f.vel u ∘ f.warpInv u

namespace Wet

variable {f} {u} {n : ℕ} {A : ℝ} (h : f.Wet u n A) {x y : R3}
include h

lemma n_pos : (n : ℕ∞ω) ≠ 0 := by
  exact_mod_cast ((show 0 < 10 by decide).trans_le h.high).ne'

lemma step_per : IsPer g.period (f.step u) :=
  h.core_per.comp (fun b => g.R⁻¹ • P b)

lemma vel_per : IsPer g.period (f.vel u) :=
  h.core_per.comp (fun b => g.R⁻¹ • Y b)

lemma step_contDiff : ContDiff ℝ n (f.step u) :=
  (P.read.contDiff.comp h.core_contDiff).const_smul _

lemma vel_contDiff : ContDiff ℝ n (f.vel u) :=
  (Y.read.contDiff.comp h.core_contDiff).const_smul _

/- Transfer a label Jacobian to physical space. -/
private lemma transfer {q : R3 → R3} {k : M3} {p : R3 → R3}
    (hy : y ∈ g.chart.dom)
    (hd : DifferentiableAt ℝ q (g.F y))
    (hdp : HasFDerivAt p (k * (g.R • fderiv ℝ g.F y)) y)
    (eq : ∀ z ∈ g.chart.dom, q (g.F z) = g.R⁻¹ • p z) :
    fderiv ℝ q (g.F y) = k := by
  have he := (hd.hasFDerivAt.comp y (h.grid.chart.diff h.grid.time hy).hasFDerivAt).unique
    ((hdp.const_smul g.R⁻¹).congr_of_eventuallyEq
      (eventually_of_mem (h.grid.chart.dom_open.mem_nhds hy) eq))
  apply DFunLike.ext; intro v
  obtain ⟨s, rfl⟩ := (h.grid.chart.inv_fderiv h.grid.time hy).surjective v
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, mul_apply_eq_comp, map_smul,
    inv_smul_smul₀ h.grid.rpos.ne'] using DFunLike.congr_fun he s

structure FrameRead (b : Pack) (k t : M3) : Prop where
  base : K b = k
  inv : H b = invert k - 1
  tan : T b = t * invert k

/-- Packet reads `K,H,T` entries via spatial differentials globally. -/
lemma frame (x : R3) :
    FrameRead (f.core u x) (fderiv ℝ (f.step u) x) (fderiv ℝ (f.vel u) x) := by
  rcases lt_or_ge (g.fire x) 0.81 with hx | hx
  · have hs : f.step u =ᶠ[𝓝 x] 0 := (h.cold_germ hx).mono (by
      intro y hy; simp [step, hy])
    have hv : f.vel u =ᶠ[𝓝 x] 0 := (h.cold_germ hx).mono (by
      intro y hy; simp [vel, hy])
    rw [h.cold hx, hs.fderiv_eq, hv.fderiv_eq]
    constructor <;> simp
  obtain ⟨y, ⟨hy, j, rfl⟩, _, hy'⟩ := h.grid.label hx
  have dk := h.transfer hy (h.step_contDiff.differentiable h.n_pos _)
    (h.dp h.turn.1 (Grid.warm_of hy'))
    (fun z hz => by rw [step, h.core_F hz]; rfl)
  have dt := h.transfer hy (h.vel_contDiff.differentiable h.n_pos _)
    (h.dp_tan hy') (fun z hz => by rw [vel, h.core_F hz]; rfl)
  rw [h.core_per.perShift, h.step_per.fderiv.perShift, h.vel_per.fderiv.perShift,
    h.core_F hy, dk, dt]
  exact ⟨rfl, rfl, rfl⟩

omit h in
lemma warp_sub (x : R3) :
    f.warp u x - x = g.R⁻¹ • P (f.core u x) :=
  add_sub_cancel_left ..

lemma warp_contDiff : ContDiff ℝ n (f.warp u) :=
  contDiff_id.add h.step_contDiff

lemma warp_diff : Differentiable ℝ (f.warp u) := h.warp_contDiff.differentiable h.n_pos

lemma d_warp (x : R3) : fderiv ℝ (f.warp u) x = 1 + K (f.core u x) := by
  rw [(h.frame x).base]
  exact ((hasFDerivAt_id x).add
    (h.step_contDiff.differentiable h.n_pos x).hasFDerivAt).fderiv

lemma inverter_warp (x : R3) :
    inverter (f.warp u) x = 1 + H (f.core u x) := by
  rw [inverter, h.d_warp, (h.frame x).base, (h.frame x).inv, add_sub_cancel]
  rfl

lemma weak (x : R3) : ‖f.core u x‖ ≤ 1 / 2 := (h.tiny x).trans (by payfund [])

lemma d_inv (x : R3) : (fderiv ℝ (f.warp u) x).IsInvertible := by
  rw [h.d_warp]
  exact invertible_small (((K.le _).trans (h.weak x)).trans_lt (by norm_num))

lemma homeo : ∃ e : R3 ≃ₜ R3, (e : R3 → R3) = f.warp u := by
  have approx : ApproximatesLinearOn (f.warp u)
      (ContinuousLinearEquiv.refl ℝ R3).toContinuousLinearMap univ (1 / 2) := by
    intro x hx y hy
    change ‖x + _ - (y + _) - (x - y)‖ ≤ _
    rw [add_sub_add_comm, add_sub_cancel_left]
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h.step_contDiff.differentiable h.n_pos z) ?_ hy hx
    intro z _
    push_cast
    rw [← (h.frame z).base]
    exact (K.le _).trans (h.weak z)
  exact ⟨approx.toHomeomorph _ (.inr (by norm_num)), rfl⟩

lemma bij : Function.Bijective (f.warp u) := by
  obtain ⟨e, he⟩ := h.homeo
  exact he ▸ e.bijective

lemma left (x : R3) : f.warpInv u (f.warp u x) = x := Function.leftInverse_invFun h.bij.1 _
lemma right (x : R3) : f.warp u (f.warpInv u x) = x := Function.rightInverse_invFun h.bij.2 _

def equiv (h : f.Wet u n A) : R3 ≃ R3 := ⟨f.warp u, f.warpInv u, h.left, h.right⟩

lemma warpInv_contDiff : ContDiff ℝ n (f.warpInv u) := by
  obtain ⟨e, he⟩ := h.homeo
  have he' : f.warpInv u = e.symm := by
    funext x; apply e.injective
    rw [e.apply_symm_apply, he, h.right]
  choose D hD using h.d_inv
  rw [he']
  exact e.contDiff_symm (f₀' := D) (fun x => he.symm ▸ (hD x).symm ▸
    (h.warp_diff x).hasFDerivAt) (he.symm ▸ h.warp_contDiff)

lemma d_warpInv (x : R3) :
    fderiv ℝ (f.warpInv u) (f.warp u x) = inverter (f.warp u) x := by
  apply DFunLike.ext; intro v
  obtain ⟨r, rfl⟩ := (h.d_inv x).surjective v
  rw [inverter, (h.d_inv x).inverse_apply_eq.mpr rfl]
  exact DFunLike.congr_fun (((h.warpInv_contDiff.differentiable h.n_pos _).hasFDerivAt.comp x
    (h.warp_diff x).hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall h.left))) r

lemma Z_eq (x : R3) : f.Z u (f.warp u x) = g.R⁻¹ • Y (f.core u x) := by
  rw [Z, Function.comp_apply, h.left, vel]

lemma Z_contDiff : ContDiff ℝ n (f.Z u) := h.vel_contDiff.comp h.warpInv_contDiff

lemma d_Z (x : R3) : fderiv ℝ (f.Z u) (f.warp u x) = T (f.core u x) := by
  rw [Z, fderiv_comp _ (h.vel_contDiff.differentiable h.n_pos _)
    (h.warpInv_contDiff.differentiable h.n_pos _), h.left, h.d_warpInv,
    inverter, h.d_warp, (h.frame x).base, (h.frame x).tan]
  rfl

lemma warp_shift (x k) : f.warp u (x + perShift g.period k) =
    f.warp u x + perShift g.period k := by rw [warp, h.step_per.perShift, add_right_comm, warp]

lemma warpInv_shift (x k) : f.warpInv u (x + perShift g.period k) =
    f.warpInv u x + perShift g.period k := h.bij.1 (by rw [h.right, h.warp_shift, h.right])

lemma per_warpInv {E : Type} {p : R3 → E} (hp : IsPer g.period p) :
    IsPer g.period (p ∘ f.warpInv u) :=
  isPer_iff.mpr fun x k => by rw [Function.comp_apply, h.warpInv_shift, hp.perShift]; rfl

lemma Z_per : IsPer g.period (f.Z u) := h.per_warpInv h.vel_per

/-! ### Support and temperatures -/

lemma distance (x : R3) :
    ‖f.warp u x - x‖ ≤ (g.cash 179900)⁻¹ / g.R := by
  rw [warp_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.grid.rpos.le)]
  payfund [h.grid.deep, h.tiny x, P.le (f.core u x)]

/-- Temperature change, also for another fire at the same depth. -/
lemma temperature_other {b : Flat} {c : Chart} {I} (hd : g.d.Deck b c I)
    (ht : g.t ∈ I) (hr : c.R g.t = g.R) (x : R3) :
    |c.push g.period g.t b.hot (f.warp u x) - c.push g.period g.t b.hot x| ≤ 0.01 :=
  (hd.fire_lipschitz ht ..).trans (by rw [hr]; payfund [h.distance x, h.grid.deep, hd.one])

lemma temperature (x : R3) : |g.fire (f.warp u x) - g.fire x| ≤ 0.01 :=
  h.temperature_other h.grid.deck h.grid.time rfl x

lemma ring (hx : 6 * g.p.seat < ‖x‖) (hy : ‖x‖ ≤ 0.95 * g.period) :
    f.warp u x = x ∧ f.Z u x = 0 := by
  have hc : g.fire x < 0.81 := by
    by_contra! he
    obtain ⟨z, ⟨hz, k, rfl⟩, _⟩ := h.grid.label he
    have hz' := h.grid.deck.near _ h.grid.time z hz
    by_cases hk : k = 0
    · rw [hk, perShift_zero, add_zero] at hx
      exact hx.not_ge (hz'.trans (by payfund []))
    have aux (x y : R3) : ‖y‖ ≤ ‖x + y‖ + ‖x‖ := by simpa using norm_sub_le (x + y) x
    have hle := ((le_abs_self _).trans (norm_perShift_lower g.period hk)).trans
      ((aux (g.F z) _).trans (add_le_add hy hz'))
    have hs : g.d.p.seat < 0.05 * g.period := by payfund [h.grid.length]
    linarith only [hs, hle]
  have hw : f.warp u x = x := by rw [← sub_eq_zero, warp_sub, h.cold hc, map_zero, smul_zero]
  exact ⟨hw, by rw [← hw, h.Z_eq, h.cold hc, map_zero, smul_zero]⟩

lemma support (hx : x ∈ cube 0 g.period) (hy : 6 * g.p.seat < ‖x‖) :
    f.warp u x = x ∧ f.Z u x = 0 := by
  have hp : 0 < g.period := by payfund [h.grid.length]
  have hb : x ∈ perBox (1.01 * g.period) := by
    intro i
    have he := abs_le.mp (mem_cube_iff.mp hx i)
    simp at he
    constructor <;> linarith only [he, hp]
  exact h.ring hy ((norm_le_of_mem_perBox_three (by positivity) hb).trans (by linarith))

lemma box_iff (x : R3) : f.warp u x ∈ perBox g.period ↔ x ∈ perBox g.period := by
  have hx : ‖f.warp u x - x‖ ≤ 0.01 * g.period :=
    (h.distance x).trans (by payfund [h.grid.deep, h.grid.length])
  have he := abs_le.mp ((abs_norm_sub_norm_le ..).trans hx)
  rcases le_or_gt ‖x‖ (6 * g.p.seat) with hc | hc
  · have hs : 6 * g.p.seat < 0.4 * g.period := by payfund [h.grid.length]
    have hp : 0 < g.period := by payfund [h.grid.length]
    constructor <;> intro <;> apply ball_subset_perBox <;> rw [mem_ball, dist_zero_right]
      <;> linarith only [he, hc, hs, hp]
  rcases le_or_gt ‖x‖ (0.95 * g.period) with hb | hb
  · rw [(h.ring hc hb).1]
  have hp : 0 ≤ g.period := by payfund [h.grid.length]
  constructor <;> intro hm <;>
    linarith only [hb, hp, he, norm_le_of_mem_perBox_three hp hm]

lemma bij_box : BijOn (f.warp u) (perBox g.period) (perBox g.period) := by
  refine ⟨fun _ => (h.box_iff _).mpr, h.bij.1.injOn, ?_⟩
  rintro x hx
  obtain ⟨y, rfl⟩ := h.bij.2 x
  exact ⟨y, (h.box_iff y).mp hx, rfl⟩

end Wet
end Fluid

/-! ### Unwarping jets -/

def Grid.work (g : Grid) (A : ℝ) := (g.V * A ^ 10)⁻¹
attribute [trop_rule] Grid.work.eq_1

namespace Fluid.Wet

variable {f : Fluid g} {u : ℝ} {n : ℕ} {A : ℝ} (h : f.Wet u n A)
include h

lemma inverter_le (x : R3) : ‖inverter (f.warp u) x‖ ≤ 2 := by
  rw [h.inverter_warp]
  refine (norm_add_le ..).trans ?_
  rw [norm_one]
  linarith only [(H.le _).trans (h.weak x)]

/-- Charge positive derivatives of `Γ`. Crucially `DΓ` itself has
packet price even as the jet radius shrinks. -/
lemma warp_jet {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ g.scale A) (x : R3) :
    jetSeminorm n 2 r (f.warp u) x ≤ r * A := by
  have j : JetBoundAt n 2 r (fderiv ℝ (f.warp u)) x A := by
    rw [funext h.d_warp]
    exact ((JetBoundAt.const 1).add (K.jet ((h.core_jet x).shrink hs))).weaken
      (by rw [norm_one]; payfund [h.capital])
  refine (jetSeminorm_mono (Nat.le_succ n) le_rfl le_rfl).trans (jetSeminorm_le_fderiv.trans ?_)
  rw [max_eq_right hr]
  exact mul_le_mul_of_nonneg_left j.le hr

lemma work_scale : g.work A ≤ g.scale A := by payfund [h.capital]

lemma warp_work (x : R3) : jetSeminorm n 2 (g.work A) (f.warp u) x ≤ g.scale A :=
  (h.warp_jet (by payfund [h.capital]) h.work_scale x).trans (by payfund [h.capital])

lemma warpInv_work (x : R3) : jetSeminorm n 2 (g.work A) (f.warpInv u) x ≤ g.scale A := by
  refine (jetSeminorm_rightInverse h.warp_contDiff.contDiffAt h.warpInv_contDiff.contDiffAt
    (Eventually.of_forall h.right)
    (h.warp_jet (by payfund [h.capital]) le_rfl _)
    (L := inverter (f.warp u) _) (fun r => (h.d_inv _).inverse_apply_eq.mpr rfl)
    (h.inverter_le _) (s := g.scale A / A ^ 2) ?_ ?_ ?_ ?_).trans ?_
  all_goals payfund [h.capital]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : R3 → E} {B : ℝ}

lemma pullback (j : JetBoundOn n 2 (g.scale A) p univ B) (x : R3) :
    JetBoundAt n 2 (g.work A) (p ∘ f.warp u) x B :=
  (j _ trivial).comp' h.warp_contDiff.contDiffAt (h.warp_work x)

lemma unwarp (j : JetBoundOn n 2 (g.scale A) (p ∘ f.warp u) univ B) (x : R3) :
    JetBoundAt n 2 (g.work A) p x B := by
  simpa only [Function.comp_apply, h.right] using (j _ trivial).comp'
    h.warpInv_contDiff.contDiffAt (h.warpInv_work x)

end Fluid.Wet

/-! ### Standard allowance for enlarging jet radii -/

structure Stored (p : TierBudgets) (k : ℕ) : Prop where
  order : crudeOrder k + (1 : ℝ) ≤ p.tierBudget 0
  steep (i : ℕ) : p.tierBudget i ^ crudeOrder k ≤ p.tierBudget (i + 1)

lemma stored (k : ℕ) : ∀ᶠ p in funded, Stored p k := by
  filter_upwards [pennies (crudeOrder k + (1 : ℝ)), steep (crudeOrder k)]
    with p hp hs
  exact ⟨hp, fun i => by simpa using hs i _ (Nat.lt_succ_self i)⟩

lemma Stored.up {p : TierBudgets} {k n : ℕ} (st : Stored p k) (i : ℕ)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r s A B : ℝ} {q : E → F} {x : E}
    (j : JetBoundAt n 2 r q x A)
    (hn : n ≤ crudeOrder k)
    (hs : 0 ≤ s) (hs' : s * p.tierBudget 0 ≤ p.tierBudget i * r)
    (hb : p.tierBudget (i + 1) * A ≤ B) :
    JetBoundAt n 1 s q x B := by
  have hi : 1 ≤ p.tierBudget i := by payfund []
  refine (((j.scale hi).lower 1).shrink ?_).weaken ?_
  swap
  · exact ((mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hi hn).trans (st.steep i))
      ((norm_nonneg _).trans j.norm_le)).trans hb)
  · exact (le_div_iff₀ (by positivity)).mpr
      ((mul_le_mul_of_nonneg_left
        ((add_le_add_left (by exact_mod_cast hn) _).trans st.order) hs).trans hs')

end

/-! ## Impulse cancellation and Euler gauge -/

section

open Pack

variable {g : Grid}

namespace Fluid
variable (f : Fluid g) (u : ℝ)

/-- `B_loc`. -/
def gauge (x : R3) := dot (f.Z u x) (f.m u x)
/-- `π_loc`. -/
def impulseVar := pot (f.dm u) (f.gauge u)
/-- Tangent of vorticity with Lie correction. -/
def covar := f.dw u + lieTwo (f.Z u) (f.w u)

namespace Wet
variable {f} {u} {n : ℕ} {A : ℝ} (h : f.Wet u n A) {x y : R3}
include h

lemma m_contDiff : ContDiff ℝ n (f.m u) := contDiff_iff_contDiffAt.mpr fun x =>
  ((h.mShot.base u h.turn.1 x trivial).order h.jet_order).smooth
lemma dm_contDiff : ContDiff ℝ n (f.dm u) := contDiff_iff_contDiffAt.mpr fun x =>
  ((h.mShot.tan u h.turn x trivial).order h.jet_order).smooth

lemma gauge_contDiff : ContDiff ℝ n (f.gauge u) :=
  contDiff_dot h.Z_contDiff h.m_contDiff
lemma gauge_per : IsPer g.period (f.gauge u) :=
  fun i x => by rw [gauge, h.Z_per i, h.m_per i]; rfl
lemma imp_per : IsPer g.period (f.impulseVar u) := h.dm_per.add h.gauge_per.grad

/-- Kinematic cancellation: RHS features the *moving* variation
whenever `Z` agrees with point motion. -/
lemma cancel (x : R3) :
    f.impulseVar u x =
      (f.dm u x + fderiv ℝ (f.m u) x (f.Z u x)) +
        transp (fderiv ℝ (f.Z u) x) (f.m u x) +
        cross (f.Z u x) (f.w u x) := by
  rw [impulseVar, pot, Pi.add_apply]
  unfold gauge
  rw [grad_dot (h.Z_contDiff.differentiable h.n_pos x) (h.m_contDiff.differentiable h.n_pos x),
      ← h.curl_eq, cross_skew, cross_curl, jacobian_eq_fderiv, jacobian_eq_fderiv]
  abel

omit h in
lemma covar_eq (x : R3) : f.covar u x =
    f.dw u x + fderiv ℝ (f.w u) x (f.Z u x) - fderiv ℝ (f.Z u) x (f.w u x) +
      mtrace (fderiv ℝ (f.Z u) x) • f.w u x := by
  rw [covar, Pi.add_apply, lieTwo, lieBracket, advect_eq_fderiv, advect_eq_fderiv]
  rw [← add_assoc, ← add_sub_assoc]
  rfl

lemma covar_per : IsPer g.period (f.covar u) := by
  intro i x
  rw [covar_eq, covar_eq, h.dw_per i, h.w_per.fderiv i,
    h.Z_per i, h.Z_per.fderiv i, h.w_per i]

lemma core_coat (hy : y ∈ g.chart.dom) : f.core u (g.F y) =
    coat (g.mask 83 (g.F y), g.edge 83 (g.F y))
      (f.raw u y) (f.tan u y) g.S (g.L y).inverse := by
  rw [h.core_F hy, f.leaf_coat, Grid.brush_in _ hy, Grid.frame, Grid.clip_eq _ hy]

lemma warp_point (hy : 0.82 < g.b.hot y) :
    f.warp u (g.F y) = f.point u y := by
  rw [← sub_left_inj (a := g.F y), warp_sub,
    h.core_coat (h.grid.dom (Grid.lit_of_warm (Grid.full hy))),
    coat, P_pack, Cell.p_cell, h.pos h.turn.1 hy,
    inv_smul_smul₀ h.grid.rpos.ne']

lemma Z_point (hy : 0.82 < g.b.hot y) :
    f.Z u (f.point u y) = g.R⁻¹ • Cell.p (f.tan u y) := by
  rw [← h.warp_point hy, h.Z_eq,
    h.core_coat (h.grid.dom (Grid.lit_of_warm (Grid.full hy)))]
  rfl

lemma point_deriv_Z (hy : 0.82 < g.b.hot y) :
    HasDerivAt (fun v => f.point v y) (f.Z u (f.point u y)) u :=
  h.Z_point hy ▸ h.point_tan hy

/-- What the remaining entries of the core packet read out. -/
structure Output (g : Grid) (p : Pack) (mask : ℝ) (edge m w i : R3) (b : ℝ)
    (cov : R3) : Prop where
  mass : M p = mask • g.μ • m
  vort : W p = mask • g.ν • w
  imp : Pot p = mask • g.μ • i + (g.R * g.μ * b) • transp (1 + H p) edge
  covar : Ω p = mask • g.ν • cov

/-- Entry readings include potential with splicing term (`Pot`) and
cutoff covariant tangent (`Ω`). -/
abbrev Read (f : Fluid g) (u : ℝ) (x : R3) :=
  Output g (f.core u x) (g.mask 83 x) (g.edge 83 x)
    (f.m u (f.warp u x)) (f.w u (f.warp u x))
    (f.impulseVar u (f.warp u x)) (f.gauge u (f.warp u x)) (f.covar u (f.warp u x))

/-- In the full alignment region. Here the cancellation applies
with actual moving variations: `read_tan`. -/
lemma read_hot (hy : 0.82 < g.b.hot y) : Read f u (g.F y) := by
  have hd := h.grid.dom (Grid.lit_of_warm (Grid.full hy))
  have T_eq : Cell.k (f.tan u y) * invert (Cell.k (f.raw u y)) =
      fderiv ℝ (f.Z u) (f.point u y) := by
    rw [← h.warp_point hy, h.d_Z, h.core_coat hd]; rfl
  have pe : Cell.p (f.tan u y) = g.R • f.Z u (f.point u y) := by
    rw [h.Z_point hy, smul_inv_smul₀ h.grid.rpos.ne']
  unfold Read
  rw [h.warp_point hy, h.core_coat hd]
  constructor
  · rw [coat, M_pack, Cell.m_cell, h.impulse h.turn.1 hy]
  · rw [coat, W_pack, Cell.w_cell, h.vortex h.turn.1 hy]
  · have rn : g.R * g.ν = g.μ := by rw [Grid.ν, Grid.μ, sq, mul_div_assoc]
    rw [coat, Pot_pack, H_pack, Cell.m_cell, add_sub_cancel,
      h.impulse h.turn.1 hy, h.vortex h.turn.1 hy,
      h.read_tan hy Cell.m g.μ h.mShot (fun _ hv => h.impulse hv hy),
      ← h.Z_point hy, T_eq, pe, map_smul, cross_smul_left, cross_smul_right,
      smul_smul g.R, rn, ← smul_add, ← smul_add,
      dot_smul_left, dot_smul_right, ← mul_assoc, h.cancel, gauge]
  · rw [coat, Ω_pack, Cell.w_cell, h.vortex h.turn.1 hy,
      h.read_tan hy Cell.w g.ν h.wShot (fun _ hv => h.vortex hv hy),
      ← h.Z_point hy, T_eq, map_smul, smul_comm _ g.ν, ← smul_sub, ← smul_add, covar_eq]

/-- Global reading of core packet entries (including transitions). -/
lemma output (x : R3) : Read f u x := by
  rcases lt_or_ge (g.fire x) 0.81 with hx | hx
  · obtain ⟨hm, he⟩ := h.grid.cold (u := 83) (hx.trans (by norm_num))
    unfold Read
    rw [hm, he, h.cold hx]
    constructor <;> simp
  obtain ⟨y, ⟨hy, j, rfl⟩, _, hy'⟩ := h.grid.label hx
  unfold Read
  rw [h.core_per.perShift, (h.grid.mask_per _).perShift, (h.grid.edge_per _).perShift,
    h.warp_shift, h.m_per.perShift, h.w_per.perShift, h.imp_per.perShift, h.gauge_per.perShift,
    h.covar_per.perShift]
  by_cases hw : 0.82 < g.b.hot y
  · exact h.read_hot hw

  obtain ⟨hm, he⟩ := h.grid.cold (x := g.F y) (u := 83) (by
    rw [h.grid.fire_in (Grid.lit_of_warm (Grid.warm_of hy'))]
    linarith only [hw])
  rw [h.core_coat hy, hm, he]
  constructor <;> simp [coat]

/-- In the core. -/
structure World (g : Grid) (p : Pack) (m w i cov : R3) : Prop where
  mass : M p = g.μ • m
  vort : W p = g.ν • w
  imp : Pot p = g.μ • i
  covar : Ω p = g.ν • cov

lemma full (hx : 0.84 < g.fire x) :
    World g (f.core u x) (f.m u (f.warp u x)) (f.w u (f.warp u x))
      (f.impulseVar u (f.warp u x)) (f.covar u (f.warp u x)) := by
  obtain ⟨hm, he⟩ := h.grid.hot (u := 83) (x := x) (by linarith only [hx])
  have o := h.output x
  unfold Read at o
  rw [hm, he] at o
  obtain ⟨h1, h2, h3, h4⟩ := o
  simp only [one_smul, map_zero, smul_zero, add_zero] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end Wet

/-! ### Extra Euler structure -/

def pole (z : R3) :=
  transp (fderiv ℝ g.F z).inverse ez + grad (f.ℓ u) (g.F z)

/-- Fixed-time plane identity plus support. -/
structure Clear (B : R3 → ℝ) : Prop where
  id (z : R3) (hz : z ∈ g.lit) :
    f.dℓ u (g.F z) • f.m u (g.F z) + B (g.F z) • f.pole u z = 0
  off : ∀ x, g.fire x ≤ 0.995 →
    f.m u x = 0 ∧ pot (f.dm u) B x = 0 ∧ B x = 0
  spool : f.pool.Spool g.period u g.t B

end Fluid

lemma ideal_clear {d : Rigging} {k : ℕ} {e : Rival} {q s} (he : e.Good q d s k)
    {t} (ht : t ∈ d.plan.deep) :
    (ideal d k e t).Clear 0 (e.B t) :=
  ⟨he.identity _ ht, he.support 0 (by simp) _ ht, he.spool _ ht⟩

namespace Fluid.Wet

variable {f : Fluid g} {u : ℝ} {n : ℕ} {A : ℝ} (h : f.Wet u n A) {y : R3}
include h

/-- Balanced vertical column. -/
def column (g : Grid) (z : R3) := fderiv ℝ g.F z (g.S ez)

lemma vertical (hy : y ∈ g.warm) :
    g.v + fderiv ℝ (f.ℓ u) (f.point u y) (column g (f.z u y)) ≠ 0 := by
  intro hz
  have hz' := h.tilt_eq h.turn.1 hy ez
  apply (show ez ≠ 0 by simp [← norm_pos_iff])
  apply (h.tilt_inv h.turn.1 hy).injective
  apply h.grid.invS.injective
  rw [hz', map_zero, map_zero]
  change g.S ez + fderiv ℝ (f.ℓ u) (f.point u y) (column g (f.z u y)) • ez = 0
  rw [Grid.S, vertScale_ez, ← add_smul, hz, zero_smul]

lemma pole_column (z : R3) (hz : z ∈ g.lit) :
    dot (f.pole u z) (column g z) = g.v + fderiv ℝ (f.ℓ u) (g.F z) (column g z) := by
  rw [pole, dot_add_left, dot_grad_real, column, dot_transp,
    (h.grid.chart.inv_fderiv h.grid.time (h.grid.dom hz)).inverse_apply_eq.mpr rfl,
    Grid.S, vertScale_ez, dot_smul_right]
  simp [dot_self]

lemma var_column (hy : 0.82 < g.b.hot y) :
    ∃ r : ℝ, f.Z u (f.point u y) = r • column g (f.z u y) ∧
      f.dℓ u (f.point u y) =
        - (r * (g.v + fderiv ℝ (f.ℓ u) (f.point u y) (column g (f.z u y)))) := by
  let r := -GS.s (f.da u y)
  have hw := Grid.full hy
  have dj : g.S (jump (f.da u y)) = r • g.S ez := by rw [jump, ← neg_smul, map_smul]
  have hp := h.point_deriv hw
  rw [dj, map_smul] at hp
  refine ⟨r, (h.point_deriv_Z hy).unique hp, ?_⟩
  have dl := (track h.ℓShot h.turn h.near univ_mem).moving hp
    ((h.ℓShot.base u h.turn.1 _ trivial).smooth.differentiableAt h.positive)
  have eq := ((h.z_deriv hw).add (dl.smul_const ez)).unique
    ((hasDerivAt_const u y).congr_of_eventuallyEq
      (h.near.mono fun _ hv => h.forward hv (Grid.lit_of_warm hw)))
  rw [map_smul, dj] at eq
  change r • g.S ez + (f.dℓ u (f.point u y) +
    r * fderiv ℝ (f.ℓ u) (f.point u y) (column g (f.z u y))) • ez = 0 at eq
  rw [Grid.S, vertScale_ez, smul_smul, ← add_smul, smul_eq_zero] at eq
  linarith only [eq.resolve_right (by simp [← norm_pos_iff])]

variable {B : R3 → ℝ}

/-- Contract the plane identity against the chart column. With
`Z` vertical in that basis, this gives gauge coincidence. -/
lemma gauge_point (hc : f.Clear u B) (hy : 0.82 < g.b.hot y) :
    f.gauge u (f.point u y) = B (f.point u y) := by
  obtain ⟨r, hz, hl⟩ := h.var_column hy
  have hzl := h.z_lit h.turn.1 (Grid.full hy)
  have eq := congrArg (fun z => dot z (column g (f.z u y))) (hc.id _ hzl)
  unfold point at hl
  rw [dot_add_left, dot_smul_left, dot_smul_left, h.pole_column _ hzl, hl, dot_zero_left] at eq
  rw [gauge, hz, dot_smul_left, dot_comm]
  apply mul_right_cancel₀ (h.vertical (Grid.full hy))
  unfold point at *
  linear_combination -eq

/-- Exact agreement with the given gauge in Euler. -/
lemma gauge_clear (hc : f.Clear u B) : f.gauge u = B := by
  funext x
  rcases le_or_gt (g.fire x) 0.995 with hx | hx
  · rw [gauge, (hc.off x hx).1, (hc.off x hx).2.2, dot_zero_right]
  obtain ⟨z, rfl⟩ := h.bij.2 x
  have he : 0.82 < g.fire z := by linarith only [hx, abs_le.mp (h.temperature z)]
  obtain ⟨y, ⟨_, j, rfl⟩, hy, _⟩ := h.grid.label (le_trans (by norm_num) he.le)
  rw [hy] at he
  rw [h.warp_shift, h.gauge_per.perShift, hc.spool.reg.per.perShift,
    h.warp_point he, h.gauge_point hc he]

lemma imp_clear (hc : f.Clear u B) : f.impulseVar u = pot (f.dm u) B := by
  rw [impulseVar, h.gauge_clear hc]

/-- Packet captures the full Euler fields globally. -/
lemma clear_world (hc : f.Clear u B) (x : R3) :
    World g (f.core u x) (f.m u (f.warp u x)) (f.w u (f.warp u x))
      (pot (f.dm u) B (f.warp u x)) (f.covar u (f.warp u x)) := by
  rcases lt_or_ge 0.84 (g.fire x) with hx | hx
  · rw [← h.imp_clear hc]
    exact h.full hx
  have he : g.fire (f.warp u x) < 0.995 := by
    linarith only [hx, abs_le.mp (h.temperature x)]
  have hn := (h.grid.fire_cont.tendsto _).eventually (gt_mem_nhds he)
  obtain ⟨hm, hp, hb⟩ := hc.off _ he.le
  have hw : f.w u =ᶠ[𝓝 (f.warp u x)] 0 := by
    rw [← h.curl_eq]
    have hh : f.m u =ᶠ[𝓝 (f.warp u x)] 0 :=
      hn.mono fun _ hy => (hc.off _ (le_of_lt hy)).1
    exact (eventuallyEq_diffOp (e := hh) curl_op).trans (EventuallyEq.of_eq curl_op.zero)
  have hd : f.dw u (f.warp u x) = 0 := by
    have hh : pot (f.dm u) B =ᶠ[𝓝 (f.warp u x)] 0 :=
      hn.mono fun _ hy => (hc.off _ (le_of_lt hy)).2.1
    refine (congrFun hc.spool.curl_pot.symm _).trans ?_
    exact (curl_op.congr hh).trans (congrFun curl_op.zero _)

  have hcov : f.covar u (f.warp u x) = 0 := by
    rw [covar_eq, hw.fderiv_eq, hw.self_of_nhds, hd]
    simp
  obtain ⟨h1, h2, h3, h4⟩ := h.output x
  constructor
  · rw [h1, hm, smul_zero, smul_zero]
  · rw [h2, hw.self_of_nhds, Pi.zero_apply, smul_zero, smul_zero]
  · rw [h3, h.imp_clear hc, h.gauge_clear hc, hp, hb, mul_zero,
      zero_smul, smul_zero, smul_zero, add_zero]
  · rw [h4, hcov, smul_zero, smul_zero]

lemma unwarp_pick {r : ℝ} (hr : 1 ≤ r) (p : Pick Pack R3) {q : R3 → R3}
    (eq : ∀ x, p (f.core u x) = r • q (f.warp u x)) (x : R3) :
    JetBoundAt n 2 (g.work A) q x (g.cash 130000) := by
  apply h.unwarp
  have hq : q ∘ f.warp u = fun y => r⁻¹ • p (f.core u y) := by
    funext y
    rw [eq, inv_smul_smul₀ (zero_lt_one.trans_le hr).ne']
    rfl
  rw [hq]
  intro y _
  exact ((p.jet (h.core_jet y)).const_smul _).weaken (by payfund [hr])

lemma Z_jet (x : R3) : JetBoundAt n 2 (g.work A) (f.Z u) x (g.cash 130000) :=
  h.unwarp_pick (r := g.R) (by payfund [h.grid.deep]) Y
    (fun y => by rw [h.Z_eq, smul_inv_smul₀ h.grid.rpos.ne']) x

end Fluid.Wet

/-- Crude jet prices for Euler impulse and potential, by unwarping entries. -/
lemma Setup.crude {d : Rigging} {k : ℕ} (h : Setup d)
    (st : Stored d.p k) {e : Rival} {q s t} (he : e.Good q d s k)
    (ht : t ∈ d.plan.deep) (hb : Bounds d k e.plot 0 t) :
    JetBoundOn (k + 3) 1 1 (e.m 0 t) univ d.p.loose ∧
      JetBoundOn (k + 3) 1 1 (e.π t) univ d.p.loose := by
  have w := h.ideal_wet he ht hb
  have o := w.clear_world (ideal_clear he ht)
  have hr : 1 ≤ (late d t).μ := by payfund [w.grid.deep]

  let f := ideal d k e t
  have cheap (p : Pick Pack R3) {v : R3 → R3}
      (eq : ∀ x, p (f.core 0 x) = (late d t).μ • v (f.warp 0 x)) :
      JetBoundOn (k + 3) 1 1 v univ d.p.loose :=
    fun x _ => st.up 269100 ((w.unwarp_pick hr p eq x).order (by unfold order; omega))
      (by unfold crudeOrder; omega) zero_le_one (by payfund []) (by payfund [])
  exact ⟨cheap M (fun x => (o x).mass), cheap Pot (fun x => (o x).imp)⟩

/-! ### Resetting the gauge -/

namespace Fluid.Wet

variable {f : Fluid g} {u : ℝ} {n : ℕ} {A : ℝ} (h : f.Wet u n A)
include h

lemma price {x : R3} (hx : 0.84 < g.fire x) {C : ℝ} (hC : 0 < C)
    (low : ‖f.core u x‖ ≤ C / g.c) :
    f.pool.Prices u g.t (f.gauge u) (f.warp u x) g.R C := by
  have o := h.full hx
  have m : ‖f.m u (f.warp u x)‖ ≤ C / g.R ^ 2 := by
    have z := (M.le _).trans low
    rw [o.mass, norm_smul] at z
    payfund [z, h.grid.deep, hC]
  refine ⟨m, ?_, ?_, ?_⟩
  · change ‖f.w u (f.warp u x)‖ ≤ _
    have z := (W.le _).trans low
    rw [o.vort, norm_smul] at z
    payfund [z, h.grid.deep, hC]
  · rw [gauge, h.Z_eq, ← Real.norm_eq_abs]
    apply (norm_dot_le ..).trans
    rw [norm_smul]
    payfund [m, (Y.le _).trans (h.weak x), h.grid.deep, hC]
  · change ‖f.impulseVar u (f.warp u x)‖ ≤ _
    have z := (Pot.le _).trans low
    rw [o.imp, norm_smul] at z
    payfund [z, h.grid.deep, hC]

end Fluid.Wet

/-- Produce gauge reset at checkpoint. Need prices on actual points;
find good warm label by inverting warp and reading temperatures. -/
lemma Setup.reset {d : Rigging} {k : ℕ} (h : Setup d)
    (st : Stored d.p k) {v : Tape} {s a} (hv : v.Early d s k a)
    (hp : Paid d v.slowU) :
    v.Reset d k := by
  intro u hu
  let g := early d
  let f := warmUp d k v
  have w : f.Wet u (crudeOrder k) (d.p.tierBudget 269000) := h.warm_wet hv hp hu
  refine ⟨f.gauge u, w.gauge_per, ?_, ?_⟩
  · intro x _
    have hz : JetBoundAt (crudeOrder k) 1 1 (f.Z u) x (d.p.tierBudget 269300) :=
      st.up 269100 (w.Z_jet x) le_rfl zero_le_one (by payfund []) (by payfund [])
    have hm : JetBoundAt (crudeOrder k) 1 1 (f.m u) x (d.p.tierBudget 269000) :=
      w.mShot.base u w.turn.1 x trivial
    exact ((hz.dot hm).order (by unfold crudeOrder; omega)).weaken (by payfund [])
  intro z hz
  obtain ⟨x, rfl⟩ := w.bij.2 z
  change 0.87 ≤ g.fire (f.warp u x) at hz
  have hx : 0.84 < g.fire x := by linarith only [hz, abs_le.mp (w.temperature x)]
  obtain ⟨y, hy, _, he⟩ := w.grid.label (le_trans (by norm_num) hx.le)
  have hw := Grid.warm_of he
  have low : ‖f.core u x‖ ≤ g.cash 131000 * ‖f.data u y‖ / g.c := by
    rw [w.core_label hy]
    exact w.leaf_cost hw
  constructor
  · have hnorm : ‖f.data u y‖ ≤ d.p.tierBudget 172000 := (hp u hu y hw).1
    exact w.price hx (by payfund []) (by payfund [low, hnorm, w.grid.deep])
  · intro hT hW
    have hb : d.b ∈ Icc release d.f := ⟨h.ok.rb, h.ok.bf⟩
    have pull {b : Flat} {c : Chart} (deck : d.Deck b c (Icc release d.f))
        (hr : c.R d.b = g.R)
        (hc : c.push d.L d.b b.hot (f.warp u x) ≤ 0.97) :
        c.push d.L d.b b.hot (d.U.F d.b y) ≤ 0.98 := by
      have hx' : c.push d.L d.b b.hot x ≤ 0.98 := by
        have hle : |c.push d.L d.b b.hot (f.warp u x) - c.push d.L d.b b.hot x| ≤ 0.01 :=
          w.temperature_other deck hb hr x
        linarith only [hc, abs_le.mp hle]
      obtain ⟨j, hj⟩ := hy.2
      change x = d.U.F d.b y + perShift d.L j at hj
      rw [hj, (deck.fire_per hb).perShift] at hx'
      exact hx'
    have wing := h.ok.timing.wing_R d.b w.grid.time.2
    have hnorm : ‖f.data u y‖ ≤ d.p.D ^ (0.15 : ℝ) :=
      (hp u hu y hw).2 (pull h.ok.chartT rfl hT) (pull h.ok.chartWing wing hW)
    exact w.price hx (by payfund []) (by payfund [low, hnorm, w.grid.deep])

end

end VorticityPreparation.LayerGeneration.Reg

end

end OAI.MathematicalPhysics.NavierStokes
