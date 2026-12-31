module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPlayWedgeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Sector geometry

Elementary anisotropic scaling and the angular radius
(`Frame.Rates.Weights` namespace), then basic properties of sectors,
including the sector's backward dilation invariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff FastInstances FastInstances.Normed

namespace Frame.Rates

/-! ## Scales -/

variable (r : Rates)

/-- Weights admissible for our sector geometry. -/
structure Weights : Prop where
  κ_pos : 0 < r.κ
  α (i : Fin 2) : r.α i ∈ Ioo 0 1

lemma Valid.weights {r : Rates} {a : ℕ} (h : r.Valid a) : r.Weights :=
  ⟨h.κ_pos, fun i => ⟨h.α_pos i, (h.α_small i).trans (by norm_num)⟩⟩

/-- Dilation weights, including time as weight zero. -/
def weight4 : V 4 := tx 0 r.weight

def weights4 (l : List (Fin 4)) : ℝ := (l.map r.weight4).sum

@[simp] lemma weight4_zero : r.weight4 0 = 0 := rfl
@[simp] lemma weight4_succ (i : Fin 3) : r.weight4 i.succ = r.weight i := rfl

@[simp] lemma weights4_nil : r.weights4 [] = 0 := rfl

@[simp] lemma weights4_cons (i : Fin 4) (l) :
    r.weights4 (i :: l) = r.weight4 i + r.weights4 l := by
  simp [weights4]

variable {d e : ℝ}

lemma scale_apply (d : ℝ) (i : Fin 3) : r.scale d i = d ^ r.weight i := rfl

@[simp] lemma scale_zero (d : ℝ) : r.scale d 0 = d := by
  rw [scale_apply, weight_zero, Real.rpow_one]

@[simp] lemma scale_succ (d : ℝ) (i : Fin 2) : r.scale d i.succ = d ^ r.α i := rfl

lemma scale_pos (hd : 0 < d) (i) : 0 < r.scale d i := Real.rpow_pos_of_pos hd _

lemma scale_mul (hd : 0 ≤ d) (he : 0 ≤ e) :
    r.scale (d * e) = r.scale d * r.scale e :=
  funext fun _ => Real.mul_rpow hd he

lemma scale_one : r.scale 1 = 1 :=
  funext fun _ => Real.one_rpow _

lemma scale_inv (hd : 0 ≤ d) : r.scale d⁻¹ = (r.scale d)⁻¹ :=
  funext fun _ => Real.inv_rpow hd _

@[simp] lemma scale4_zero (d : ℝ) : r.scale4 d 0 = 1 := rfl
@[simp] lemma scale4_succ (d : ℝ) (i : Fin 3) : r.scale4 d i.succ = r.scale d i := rfl

lemma scale4_apply (d : ℝ) (i : Fin 4) : r.scale4 d i = d ^ r.weight4 i := by
  refine Fin.cases ?_ (fun _ => rfl) i
  simp

lemma scale4_pos (hd : 0 < d) (i) : 0 < r.scale4 d i := by
  rw [scale4_apply]; exact Real.rpow_pos_of_pos hd _

lemma scale4_mul (hd : 0 ≤ d) (he : 0 ≤ e) :
    r.scale4 (d * e) = r.scale4 d * r.scale4 e := by
  funext i
  simp only [Pi.mul_apply, scale4_apply, Real.mul_rpow hd he]

lemma scale4_one : r.scale4 1 = 1 := by
  funext i; simp [scale4_apply]

lemma scale4_inv (hd : 0 ≤ d) : r.scale4 d⁻¹ = (r.scale4 d)⁻¹ := by
  funext i
  simp only [Pi.inv_apply, scale4_apply, Real.inv_rpow hd]

/-! ## Anisotropic radius -/

@[simp] lemma rho_zero : r.rho 0 = 0 := by simp [rho]

/-- The test for an ellipse of "radius" d. For θ nonzero there's a unique d > 0
with this equal to one, by the negative derivative. -/
def ell (θ : V 2) (d : ℝ) : ℝ :=
  ∑ i, (θ i / d ^ r.α i) ^ 2

lemma ell_eq (θ : V 2) (hd : 0 < d) :
    r.ell θ d = ∑ i, (θ i) ^ 2 * d ^ (-(r.α i * 2)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [div_pow, Real.rpow_neg hd.le, div_eq_mul_inv, ← Real.rpow_mul_natCast hd.le]
  norm_num

lemma ell_zero (d : ℝ) : r.ell 0 d = 0 := by simp [ell]

namespace Weights
variable {r} {θ : V 2} (h : r.Weights)
include h

lemma weight (i : Fin 3) : r.weight i ∈ Ioc 0 1 := by
  refine Fin.cases ⟨zero_lt_one, le_rfl⟩ (fun j => ?_) i
  exact ⟨(h.α j).1, (h.α j).2.le⟩

lemma weight4 (i : Fin 4) : r.weight4 i ∈ Icc 0 1 := by
  refine Fin.cases ⟨le_rfl, zero_le_one⟩ (fun j => ?_) i
  exact ⟨(h.weight j).1.le, (h.weight j).2⟩

lemma κ_mul_weight (i : Fin 3) : r.κ * r.weight i = r.speed i := by
  refine Fin.cases (by simp) (fun j => ?_) i
  rw [weight_succ, speed_succ, Rates.α, mul_div_cancel₀ _ h.κ_pos.ne']

lemma scale_exp (t : ℝ) : r.scale (Real.exp (t * r.κ)) = r.dil t := by
  funext i
  rw [scale_apply, ← Real.exp_mul, mul_assoc, h.κ_mul_weight]
  rfl

protected lemma eventually : ∀ᶠ r' in 𝓝 r, r'.Weights := by
  have hk := (contDiff_κ (k := 0)).continuous.continuousAt (x := r)
  have ha := contDiffAt_pi.mp (contDiffAt_α (k := 0) h.κ_pos.ne')
  filter_upwards [hk.eventually (lt_mem_nhds h.κ_pos),
    eventually_all.mpr (fun i =>
      (ha i).continuousAt.eventually (isOpen_Ioo.mem_nhds (h.α i)))] with r' a b
  exact ⟨a, b⟩

private lemma cd_ell (θ : V 2) (hd : 0 < d) :
    ContDiffAt ℝ ∞ (fun p : (Rates × V 2) × ℝ => p.1.1.ell p.1.2 p.2) ((r, θ), d) := by
  unfold ell
  refine ContDiffAt.sum (fun i _ => ?_)
  have ha := contDiffAt_pi.mp (contDiffAt_α (k := ∞) h.κ_pos.ne') i
  apply ContDiffAt.pow
  apply ContDiffAt.div
  · exact contDiffAt_pi.mp contDiffAt_fst.snd i
  · exact contDiffAt_snd.rpow (ha.comp ((r, θ), d) contDiffAt_fst.fst) hd.ne'
  · exact (Real.rpow_pos_of_pos hd _).ne'

private lemma cont_ell (θ) : ContinuousOn (r.ell θ) (Ioi 0) :=
  fun _ hd => ((h.cd_ell θ hd).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private lemma deriv_ell (hθ : θ ≠ 0) (hd : 0 < d) : deriv (r.ell θ) d < 0 := by
  let a i := -(r.α i * 2)
  have hdv : HasDerivAt (r.ell θ)
      (∑ i, (θ i) ^ 2 * (a i * d ^ (a i - 1))) d := by
    apply HasDerivAt.congr_of_eventuallyEq (f := fun z => ∑ i, (θ i) ^ 2 * z ^ (a i))
    · exact HasDerivAt.fun_sum fun i _ =>
        (Real.hasDerivAt_rpow_const (.inl hd.ne')).const_mul _
    · filter_upwards [Ioi_mem_nhds hd] with z hz using r.ell_eq _ hz
  have ha i : a i * d ^ (a i - 1) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (h.α i).1 zero_lt_two))
      (Real.rpow_pos_of_pos hd _)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hθ
  rw [hdv.deriv]
  exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (ha j).le)
    ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (ha i)⟩

private lemma ell_decr (hθ : θ ≠ 0) : StrictAntiOn (r.ell θ) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _) (h.cont_ell _) fun _ hd =>
    h.deriv_ell hθ (interior_subset hd)

lemma rho_spec (hθ : θ ≠ 0) : 0 < r.rho θ ∧ r.rhoEq θ (r.rho θ) := by
  rw [rho, ite_eq_right hθ]
  apply Classical.epsilon_spec (p := fun d => 0 < d ∧ r.rhoEq θ d)
  have ha i := mul_pos (h.α i).1 zero_lt_two
  have h₁ : Tendsto (r.ell θ) atTop (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_rpow_neg_atTop (ha i)).const_mul ((θ i) ^ 2)
    simp only [mul_zero, Finset.sum_const_zero] at this
    apply this.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd using (r.ell_eq _ hd).symm
  have h₂ : Tendsto (r.ell θ) (𝓝[>] 0) atTop := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hθ
    apply tendsto_atTop_mono' _ _
      ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos (ha i))).const_mul_atTop
        (sq_pos_of_ne_zero hi))
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [ell_eq r _ hd]
    exact Finset.single_le_sum (f := fun j => (θ j) ^ 2 * d ^ (-(r.α j * 2))) (fun _ _ =>
      mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hd _).le) (Finset.mem_univ i)
  obtain ⟨_, ha, ha'⟩ :=
    ((eventually_gt_atTop 0).and (h₁.eventually (ge_mem_nhds zero_lt_one))).exists
  obtain ⟨_, hb, hb'⟩ :=
    (eventually_mem_nhdsWithin.and (h₂.eventually (eventually_ge_atTop 1))).exists
  exact isPreconnected_Ioi.intermediate_value ha hb (h.cont_ell _) ⟨ha', hb'⟩

lemma rho_pos (hθ : θ ≠ 0) : 0 < r.rho θ := (h.rho_spec hθ).1

lemma rho_nonneg (θ : V 2) : 0 ≤ r.rho θ :=
  if hθ : θ = 0 then by rw [hθ, rho_zero] else (h.rho_pos hθ).le

lemma rho_pos_iff : 0 < r.rho θ ↔ θ ≠ 0 := by
  refine ⟨fun hp he => ?_, h.rho_pos⟩
  rw [he, rho_zero] at hp
  exact hp.false

lemma ell_rho (hθ : θ ≠ 0) : r.ell θ (r.rho θ) = 1 := (h.rho_spec hθ).2

lemma rho_lt_iff (hd : 0 < d) : r.rho θ < d ↔ r.ell θ d < 1 := by
  by_cases hθ : θ = 0
  · simp [hθ, hd, ell_zero]
  rw [← h.ell_rho hθ]
  exact ((h.ell_decr hθ).lt_iff_gt hd (h.rho_pos hθ)).symm

lemma lt_rho_iff (hd : 0 < d) : d < r.rho θ ↔ 1 < r.ell θ d := by
  by_cases hθ : θ = 0
  · simp [hθ, hd.not_gt, ell_zero]
  rw [← h.ell_rho hθ]
  exact ((h.ell_decr hθ).lt_iff_gt (h.rho_pos hθ) hd).symm

lemma rho_le_iff (hd : 0 < d) : r.rho θ ≤ d ↔ r.ell θ d ≤ 1 := by
  rw [← not_lt, h.lt_rho_iff hd, not_lt]

lemma rho_eq_iff (hd : 0 < d) : r.rho θ = d ↔ r.ell θ d = 1 := by
  have hl : d ≤ r.rho θ ↔ 1 ≤ r.ell θ d := by rw [← not_lt, h.rho_lt_iff hd, not_lt]
  rw [le_antisymm_iff, h.rho_le_iff hd, hl, ← le_antisymm_iff]

lemma abs_le (θ) (i : Fin 2) : |θ i| ≤ r.rho θ ^ r.α i := by
  by_cases hθ : θ = 0
  · rw [hθ, Pi.zero_apply, abs_zero]
    exact Real.rpow_nonneg (h.rho_nonneg _) _
  have hp := Real.rpow_pos_of_pos (h.rho_pos hθ) (r.α i)
  have hb : (θ i / r.rho θ ^ r.α i) ^ 2 ≤ 1 := by
    rw [← h.ell_rho hθ]
    exact Finset.single_le_sum (f := fun j => (θ j / r.rho θ ^ r.α j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hp,
    div_le_one hp] at hb
  exact hb

lemma rho_scale (hd : 0 < d) (θ) :
    r.rho (sp (r.scale d) * θ) = d * r.rho θ := by
  by_cases hθ : θ = 0
  · simp [hθ]
  rw [h.rho_eq_iff (mul_pos hd (h.rho_pos hθ)), ← h.ell_rho hθ]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.mul_apply, sp_apply, scale_succ, Real.mul_rpow hd.le (h.rho_nonneg θ),
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hd _).ne']

/-! ### Regularity of the radius

Jointly smooth in rates and θ for θ ≠ 0 by the implicit function theorem.
At θ = 0 the radius is continuous (test against the fixed-radius ellipse);
it's o(|θ|), since some component of θ is comparable with ρ ^ α. To see
continuity of its θ derivative, write that derivative as

`(derivative at z) ∘ (multiply coordinatewise by b)`

where b has components ρ ^ (1 − α) and z is on the unit circle. This follows
by scaling. Treat z as a free parameter on the circle: the formula is then jointly
continuous and vanishes at θ = 0. Thus convergence to zero uniformly in z
(the tube lemma), as required.
-/

omit h in
private lemma inv_real (L : ℝ →L[ℝ] ℝ) (hL : L 1 ≠ 0) : L.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext_ring
    change L ((L 1)⁻¹ • 1) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hL]
  · apply ContinuousLinearMap.ext_ring
    exact inv_mul_cancel₀ hL

lemma contDiffAt_rho (hθ : θ ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : Rates × V 2 => p.1.rho p.2) (r, θ) := by
  let F (p : (Rates × V 2) × ℝ) := p.1.1.ell p.1.2 p.2
  let d := r.rho θ
  have hd : 0 < d := h.rho_pos hθ
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hc : ContDiffAt ℝ ∞ F ((r, θ), d) := h.cd_ell θ hd
  let L := fderiv ℝ F ((r, θ), d) ∘L .inr ℝ _ _
  have hi : L.IsInvertible := by
    have hfd : HasFDerivAt (r.ell θ) L d :=
      (hc.differentiableAt hn).hasFDerivAt.comp d
        ((hasFDerivAt_const (r, θ) d).prodMk (hasFDerivAt_id d))
    apply inv_real
    rw [← hfd.hasDerivAt.deriv]
    exact (h.deriv_ell hθ hd).ne
  let g := hc.implicitFunction hn hi
  have hg : ContDiffAt ℝ ∞ g (r, θ) := hc.contDiffAt_implicitFunction hn hi
  have ge : g (r, θ) = d := hc.implicitFunction_apply_self hn hi
  apply hg.congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually (lt_mem_nhds (ge.symm ▸ hd)),
    continuousAt_fst.eventually h.eventually, hc.eventually_apply_implicitFunction hn hi]
    with p hp hr he
  exact (hr.rho_eq_iff hp).mpr (he.trans (h.ell_rho hθ))

lemma continuousAt_rho (θ : V 2) :
    ContinuousAt (fun p : Rates × V 2 => p.1.rho p.2) (r, θ) := by
  by_cases hθ : θ = 0
  · subst θ
    apply tendsto_order.2
    change (∀ z < r.rho 0, _) ∧ (∀ z > r.rho 0, _)
    rw [rho_zero]
    have hr : ∀ᶠ p : Rates × V 2 in 𝓝 (r, 0), p.1.Weights :=
      continuousAt_fst.eventually h.eventually
    constructor
    · intro z hz
      filter_upwards [hr] with p hp using hz.trans_le (hp.rho_nonneg _)
    · intro z hz
      have he : ContinuousAt (fun p : Rates × V 2 => p.1.ell p.2 z) (r, 0) :=
        (h.cd_ell 0 hz).continuousAt.comp (f := fun p => (p, z))
          (continuousAt_id.prodMk continuousAt_const)
      have : r.ell 0 z < 1 := by rw [ell_zero]; exact zero_lt_one
      filter_upwards [hr, he.eventually (gt_mem_nhds this)] with p hp he using
        (hp.rho_lt_iff hz).mpr he
  exact (h.contDiffAt_rho hθ).continuousAt

lemma continuous_rho : Continuous r.rho :=
  continuous_iff_continuousAt.mpr fun θ =>
    (h.continuousAt_rho θ).comp (continuousAt_const.prodMk continuousAt_id)

lemma hasFDerivAt_rho_zero : HasFDerivAt r.rho (0 : V 2 →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  simp only [rho_zero, zero_apply, sub_zero]
  intro c hc
  have hm i : ∀ᶠ θ in 𝓝 (0 : V 2), r.rho θ ^ (1 - r.α i) ≤ c / 2 := by
    have ha := sub_pos.mpr (h.α i).2
    apply ((h.continuous_rho.rpow continuous_const (fun _ => .inr ha)).continuousAt).eventually
      (ge_mem_nhds _)
    simpa only [rho_zero, Real.zero_rpow ha.ne'] using half_pos hc
  filter_upwards [eventually_all.mpr hm] with θ hθ
  by_cases he : θ = 0
  · simp [he]
  have hp := h.rho_pos he
  calc
    ‖r.rho θ‖ = r.ell θ (r.rho θ) * r.rho θ := by
      rw [h.ell_rho he, one_mul, Real.norm_of_nonneg hp.le]
    _ ≤ ∑ _i : Fin 2, (c / 2) * ‖θ‖ := by
      rw [ell, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have ha := Real.rpow_pos_of_pos hp (r.α i)
      have ht : |θ i / r.rho θ ^ (r.α i)| ≤ 1 := by
        rw [abs_div, abs_of_pos ha, div_le_one ha]
        exact h.abs_le θ i
      rw [← sq_abs, sq]
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) ht) hp.le)
      rw [abs_div, abs_of_pos ha, div_mul_eq_mul_div, mul_comm |θ i|,
        ← div_mul_eq_mul_div]
      apply mul_le_mul _ (norm_le_pi_norm θ i) (abs_nonneg _) (half_pos hc).le
      simpa only [Real.rpow_sub hp, Real.rpow_one] using hθ i
    _ = c * ‖θ‖ := by rw [Fin.sum_univ_two, ← add_mul, add_halves]

lemma differentiable_rho : Differentiable ℝ r.rho := by
  intro θ
  by_cases he : θ = 0
  · exact he.symm ▸ h.hasFDerivAt_rho_zero.differentiableAt
  exact ((h.contDiffAt_rho he).comp θ
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

private lemma cont_rho_deriv (hθ : θ ≠ 0) :
    ContinuousAt (fun p : Rates × V 2 => fderiv ℝ p.1.rho p.2) (r, θ) := by
  refine (ContDiffAt.fderiv (f := fun (p : Rates × V 2) z => p.1.rho z)
    (n := ∞) (m := ∞) ?_ contDiffAt_snd (by simp)).continuousAt
  exact (h.contDiffAt_rho hθ).comp ((r, θ), θ) (f := fun p => (p.1.1, p.2))
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma fderiv_rho_repr (θ : V 2) (hd : 0 < d) :
    fderiv ℝ r.rho θ = fderiv ℝ r.rho (sp (r.scale d⁻¹) * θ) ∘L
      ContinuousLinearMap.mul ℝ (V 2) (fun i => d ^ (1 - r.α i)) := by
  let L := ContinuousLinearMap.mul ℝ (V 2) (sp (r.scale d⁻¹))
  have he : (fun i => d ^ (1 - r.α i)) = d • sp (r.scale d⁻¹) := by
    funext i
    rw [Real.rpow_sub hd, Real.rpow_one, Pi.smul_apply, sp_apply, scale_succ, smul_eq_mul,
      Real.inv_rpow hd.le, div_eq_mul_inv]
  rw [he, map_smul, ContinuousLinearMap.comp_smul]
  have hc : HasFDerivAt (fun z => d • r.rho (L z))
      (d • (fderiv ℝ r.rho (L θ) ∘L L)) θ :=
    ((h.differentiable_rho (L θ)).hasFDerivAt.comp θ L.hasFDerivAt).const_smul d
  have eq : (fun z => d • r.rho (L z)) = r.rho := by
    funext z
    rw [smul_eq_mul, show L z = sp (r.scale d⁻¹) * z from rfl,
      h.rho_scale (inv_pos.mpr hd) z, mul_inv_cancel_left₀ hd.ne']
  rw [eq] at hc
  exact hc.fderiv

lemma isCompact_rho_le (d : ℝ) : IsCompact {θ | r.rho θ ≤ d} := by
  apply (isCompact_closedBall (0 : V 2) (max d 1)).of_isClosed_subset
    (isClosed_le h.continuous_rho continuous_const)
  intro θ hθ
  have hd : 1 ≤ max d 1 := le_max_right _ _
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (zero_le_one.trans hd)]
  intro i
  calc
    ‖θ i‖ = |θ i| := Real.norm_eq_abs _
    _ ≤ r.rho θ ^ r.α i := h.abs_le ..
    _ ≤ max d 1 ^ r.α i := Real.rpow_le_rpow (h.rho_nonneg _)
      (le_trans hθ (le_max_left _ _)) (h.α i).1.le
    _ ≤ max d 1 := Real.rpow_le_self_of_one_le hd (h.α i).2.le

lemma rho_one_iff : r.rho θ = 1 ↔ ∑ i, (θ i) ^ 2 = 1 := by
  rw [h.rho_eq_iff zero_lt_one]
  simp [ell]

lemma continuousAt_fderiv_rho (θ : V 2) :
    ContinuousAt (fun p : Rates × V 2 => fderiv ℝ p.1.rho p.2) (r, θ) := by
  by_cases hθ : θ ≠ 0
  · exact h.cont_rho_deriv hθ
  rw [not_ne_iff] at hθ
  subst θ
  change Tendsto _ _ (𝓝 (fderiv ℝ r.rho 0))
  rw [h.hasFDerivAt_rho_zero.fderiv]
  let K := {z | r.rho z = 1}
  have hK : IsCompact K :=
    (h.isCompact_rho_le 1).of_isClosed_subset (isClosed_eq h.continuous_rho continuous_const)
      (fun _ h => le_of_eq h)
  let b (p : Rates × V 2) : V 2 := fun i => p.1.rho p.2 ^ (1 - p.1.α i)
  have he : b (r, 0) = 0 := by
    funext i
    simp only [b, rho_zero, Real.zero_rpow (sub_pos.mpr (h.α i).2).ne', Pi.zero_apply]
  have hb : ContinuousAt b (r, 0) := by
    apply continuousAt_pi.mpr
    intro i
    have ha := (contDiffAt_pi.mp (contDiffAt_α (k := ∞) h.κ_pos.ne') i).continuousAt
    have hh : ContinuousAt (fun p : Rates × V 2 => p.1.α i) (r, 0) :=
      ha.tendsto.comp continuousAt_fst
    exact (h.continuousAt_rho 0).rpow (continuousAt_const.sub hh)
      (.inr (sub_pos.mpr (h.α i).2))
  let F (p : (Rates × V 2) × V 2) :=
    fderiv ℝ p.1.1.rho p.2 ∘L ContinuousLinearMap.mul ℝ (V 2) (b p.1)
  intro U hU
  have sub : {(r, 0)} ×ˢ K ⊆ interior (F ⁻¹' U) := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain rfl : p = (r, 0) := hp
    have hne : z ≠ 0 := h.rho_pos_iff.mp (zero_lt_one.trans_eq (Eq.symm hz))
    rw [mem_interior_iff_mem_nhds]
    have hc : Tendsto F (𝓝 ((r, 0), z)) (𝓝 0) := by
      have hproj : ContinuousAt Prod.fst ((r, (0 : V 2)), z) := continuousAt_fst
      have h1 : ContinuousAt (fun p : (Rates × V 2) × V 2 => fderiv ℝ p.1.1.rho p.2) ((r, 0), z) :=
        (h.cont_rho_deriv hne).tendsto.comp (hproj.fst.prodMk continuousAt_snd)
      have h2 : ContinuousAt (fun p => b p.1) ((r, 0), z) := hb.tendsto.comp hproj
      have hv : ContinuousAt F ((r, 0), z) := h1.clm_comp
        ((ContinuousLinearMap.mul ℝ (V 2)).continuous.continuousAt.comp h2)
      have hzero : F ((r, 0), z) = 0 := by simp [F, he]
      simpa only [hzero] using hv.tendsto
    exact hc hU
  obtain ⟨u, v, uo, -, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior sub
  rw [mem_map]
  filter_upwards [uo.mem_nhds (hu (mem_singleton _)),
    continuousAt_fst.eventually h.eventually] with p hp hr
  rcases p with ⟨s, x⟩
  change fderiv ℝ s.rho x ∈ U
  change s.Weights at hr
  by_cases hx : x = 0
  · rw [hx, hr.hasFDerivAt_rho_zero.fderiv]
    exact mem_of_mem_nhds hU
  let z := sp (s.scale (s.rho x)⁻¹) * x
  have hz : z ∈ K := by
    apply h.rho_one_iff.mpr
    apply hr.rho_one_iff.mp
    rw [hr.rho_scale (inv_pos.mpr (hr.rho_pos hx)) x, inv_mul_cancel₀ (hr.rho_pos hx).ne']
  rw [hr.fderiv_rho_repr x (hr.rho_pos hx)]
  change ((s, x), z) ∈ F ⁻¹' U
  exact interior_subset (huv ⟨hp, hv hz⟩)

lemma contDiff_rho : ContDiff ℝ 1 r.rho :=
  contDiff_one_iff_fderiv.mpr ⟨h.differentiable_rho,
    continuous_iff_continuousAt.mpr fun θ =>
      (h.continuousAt_fderiv_rho θ).comp (continuousAt_const.prodMk continuousAt_id)⟩

end Weights
end Frame.Rates

namespace Wedge

/-! ## Sector sets -/

namespace Sector

lemma ρ_tx (S : Sector) (v : ℝ) (θ : V 2) : S.ρ (tx v θ) = S.r.rho θ := by
  simp [ρ]

lemma lo_le {S : Sector} {x : V 4} (hx : x ∈ S.band) :
    S.ρ (sp x) * S.lo ≤ sp x 0 :=
  le_of_not_gt fun h => hx.2 ⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, h⟩

lemma mem_band {S : Sector} {x : V 4} (hx : x ∈ S.domain)
    (h : S.ρ (sp x) * S.lo ≤ sp x 0) : x ∈ S.band :=
  ⟨hx, fun he => h.not_gt he.2.2.2⟩

namespace Valid

variable {S : Sector} (h : S.Valid) {x : V 3}
include h

lemma weights : S.r.Weights :=
  ⟨h.κ, fun i => ⟨(h.α i).1, (h.α i).2.trans (by norm_num)⟩⟩

lemma R_pos : 0 < S.R := h.R.1
lemma R_lt : S.R < 1 := h.R.2
lemma lo_neg : S.lo < 0 := h.lo.trans (neg_neg_of_pos zero_lt_one)
lemma hi_pos : 0 < S.hi := zero_lt_one.trans h.hi
lemma bot_neg : S.bot < 0 := h.bot.trans (mul_neg_of_pos_of_neg h.R_pos h.lo_neg)

lemma ρ_nonneg (x) : 0 ≤ S.ρ x :=
  h.weights.rho_nonneg _

lemma ρ_lt_one (hx : x ∈ S.space) : S.ρ x < 1 :=
  hx.1.trans h.R_lt

lemma ρ_lt_one_domain {x : V 4} (hx : x ∈ S.domain) : S.ρ (sp x) < 1 :=
  h.ρ_lt_one hx.2

lemma ρ_lt_one_band {x : V 4} (hx : x ∈ S.band) : S.ρ (sp x) < 1 :=
  h.ρ_lt_one_domain hx.1

lemma barrier_nonneg (hx : S.ρ x ≤ S.R) :
    0 ≤ S.ρ x * (S.hi - S.ρ x ^ S.δ) :=
  mul_nonneg (h.ρ_nonneg x) (sub_nonneg.mpr
    ((Real.rpow_le_one (h.ρ_nonneg x) (hx.trans h.R_lt.le) h.δ.1.le).trans h.hi.le))

lemma v_lt (hx : x ∈ S.space) : x 0 < S.ρ x * S.hi :=
  hx.2.2.trans_le <| mul_le_mul_of_nonneg_left
    (sub_le_self _ (Real.rpow_nonneg (h.ρ_nonneg _) _)) (h.ρ_nonneg _)

lemma ρ_pos {x : V 4} (hx : x ∈ S.band) : 0 < S.ρ (sp x) := by
  rcases (h.ρ_nonneg (sp x)).eq_or_lt with he | he
  · have := lt_of_le_of_lt (lo_le hx) (h.v_lt hx.1.2)
    rw [← he, zero_mul, zero_mul] at this
    exact this.false.elim
  exact he

lemma bot_lt (hx : S.ρ x ≤ S.R) : S.bot < S.ρ x * S.lo :=
  h.bot.trans_le (mul_le_mul_of_nonpos_right hx h.lo_neg.le)

lemma lowerSpace_subset : S.lowerSpace ⊆ S.space :=
  fun x hx => ⟨hx.1, hx.2.1, lt_of_lt_of_le (hx.2.2.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (h.ρ_nonneg x) h.lo_neg.le))
    (h.barrier_nonneg hx.1.le)⟩

lemma lower_subset : S.lower ⊆ S.domain :=
  fun _ hx => ⟨hx.1, h.lowerSpace_subset hx.2⟩

lemma abs_v_le {x : V 4} (hx : x ∈ S.band) :
    |sp x 0| ≤ S.ρ (sp x) * max S.hi (-S.lo) := by
  rw [abs_le', ← neg_le, ← mul_neg]
  constructor
  · exact (h.v_lt hx.1.2).le.trans <| mul_le_mul_of_nonneg_left
      (le_max_left _ _) (h.ρ_nonneg _)
  · exact le_trans (mul_le_mul_of_nonneg_left
      (neg_le.mpr (le_max_right _ _)) (h.ρ_nonneg _)) (lo_le hx)

lemma abs_band {x : V 4} (hx : x ∈ S.band) (i : Fin 3) :
    |sp x i| ≤ S.r.scale (S.ρ (sp x)) i * max S.hi (-S.lo) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Frame.Rates.scale_zero] using h.abs_v_le hx
  · refine (h.weights.abs_le (sp (sp x)) j).trans ?_
    exact le_mul_of_one_le_right (S.r.scale_pos (h.ρ_pos hx) j.succ).le
      (h.hi.le.trans (le_max_left ..))

lemma norm_lt (hx : x ∈ S.space) : ‖x‖ < 0.25 := by
  rw [pi_norm_lt_iff (by norm_num : (0:ℝ) < 0.25)]
  intro i
  rw [Real.norm_eq_abs]
  refine Fin.cases ?_ (fun j => ?_) i
  · exact abs_lt.mpr ⟨h.bot_small.trans hx.2.1, (h.v_lt hx).trans
      ((mul_lt_mul_of_pos_right hx.1 h.hi_pos).trans h.hi_small)⟩
  · exact lt_of_le_of_lt (h.weights.abs_le (sp x) j) <|
      lt_of_le_of_lt (Real.rpow_le_rpow (h.ρ_nonneg _) hx.1.le (h.α j).1.le) (h.side_small j)

omit h in
private lemma continuous_sp {n : ℕ} : Continuous (sp : V (n+1) → V n) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_ρ : Continuous S.ρ :=
  h.weights.continuous_rho.comp continuous_sp

lemma isOpen_space : IsOpen S.space :=
  (isOpen_lt h.continuous_ρ continuous_const).inter
    ((isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) (h.continuous_ρ.mul (continuous_const.sub
        (h.continuous_ρ.rpow continuous_const fun _ => .inr h.δ.1)))))

lemma isOpen_lowerSpace : IsOpen S.lowerSpace :=
  (isOpen_lt h.continuous_ρ continuous_const).inter
    ((isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) (h.continuous_ρ.mul continuous_const)))

lemma isOpen_domain : IsOpen S.domain :=
  (h.time.preimage (continuous_apply _)).inter (h.isOpen_space.preimage continuous_sp)

lemma isOpen_lower : IsOpen S.lower :=
  (h.time.preimage (continuous_apply _)).inter (h.isOpen_lowerSpace.preimage continuous_sp)

/-! ## Scaling -/

variable {d : ℝ}

lemma ρ_scale (hd : 0 < d) (x : V 3) :
    S.ρ (S.r.scale d * x) = d * S.ρ x :=
  h.weights.rho_scale hd (sp x)

lemma scale_space (hd : d ∈ Ioc 0 1) (hx : x ∈ S.space) : S.r.scale d * x ∈ S.space := by
  have hn := h.ρ_nonneg x
  have hle : d * S.ρ x ≤ S.ρ x := mul_le_of_le_one_left hn hd.2
  simp only [space, mem_ofPred, h.ρ_scale hd.1, Pi.mul_apply, Frame.Rates.scale_zero]
  refine ⟨lt_of_le_of_lt hle hx.1, ?_, ?_⟩
  · exact lt_of_le_of_lt ((one_mul _).symm.le.trans
      (mul_le_mul_of_nonpos_right hd.2 h.bot_neg.le))
      (mul_lt_mul_of_pos_left hx.2.1 hd.1)
  rw [mul_assoc]
  apply mul_lt_mul_of_pos_left _ hd.1
  exact hx.2.2.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Real.rpow_le_rpow (mul_nonneg hd.1.le hn) hle h.δ.1.le) _) hn)

lemma scale_lowerSpace_iff (hd : d ∈ Ioc 0 1) (hx : x ∈ S.space) :
    S.r.scale d * x ∈ S.lowerSpace ↔ x ∈ S.lowerSpace := by
  have hy := h.scale_space hd hx
  simp only [lowerSpace, mem_ofPred, hx.1, hx.2.1, hy.1, hy.2.1, true_and]
  rw [h.ρ_scale hd.1, Pi.mul_apply, Frame.Rates.scale_zero,
    mul_assoc, mul_lt_mul_iff_right₀ hd.1]

lemma scale_lowerSpace (hd : d ∈ Ioc 0 1) (hx : x ∈ S.lowerSpace) :
    S.r.scale d * x ∈ S.lowerSpace :=
  (h.scale_lowerSpace_iff hd (h.lowerSpace_subset hx)).mpr hx

lemma scale_band (hd : d ∈ Ioc 0 1) {t : ℝ} (ht : t ∈ S.time) {x : V 4} (hx : x ∈ S.band) :
    tx t (S.r.scale d * sp x) ∈ S.band := by
  have h1 : sp x ∉ S.lowerSpace := fun he => hx.2 ⟨hx.1.1, he⟩
  simpa only [band, domain, lower, Set.mem_sdiff, mem_ofPred, tx_zero, sp_tx, ht, true_and,
    h.scale_lowerSpace_iff hd hx.1.2] using And.intro (h.scale_space hd hx.1.2) h1

end Valid

end Sector

/-! ## Zoom maps -/

end Wedge

namespace Frame.Rates
variable (r : Rates)

/-- Anisotropic scaling as linear map. -/
def scaleL (d : ℝ) : V 4 →L[ℝ] V 4 :=
  ContinuousLinearMap.mul ℝ (V 4) (r.scale4 d)

variable {d e : ℝ}

lemma scaleL_apply (d) (x) : r.scaleL d x = r.scale4 d * x := rfl

lemma scaleL_mul (hd : 0 ≤ d) (he : 0 ≤ e) :
    r.scaleL (d * e) = r.scaleL d ∘L r.scaleL e := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply, scaleL_apply, scaleL_apply, scaleL_apply,
    scale4_mul r hd he, mul_assoc]

lemma scaleL_one (x) : r.scaleL 1 x = x := by
  rw [scaleL_apply, scale4_one, one_mul]

lemma scaleL_scaleL_inv (hd : 0 < d) (x) : r.scaleL d (r.scaleL d⁻¹ x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← scaleL_mul r hd.le (inv_nonneg.mpr hd.le),
    mul_inv_cancel₀ hd.ne', scaleL_one]

lemma scaleL_inv_scaleL (hd : 0 < d) (x) : r.scaleL d⁻¹ (r.scaleL d x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← scaleL_mul r (inv_nonneg.mpr hd.le) hd.le,
    inv_mul_cancel₀ hd.ne', scaleL_one]

variable {r}

lemma Weights.norm_scaleL (h : r.Weights) (hd : 0 < d) :
    ‖r.scaleL d‖ ≤ max d 1 := by
  have hm : 1 ≤ max d 1 := le_max_right _ _
  have hn := zero_le_one.trans hm
  have hr : ‖r.scale4 d‖ ≤ max d 1 := by
    rw [pi_norm_le_iff_of_nonneg hn]
    intro i
    rw [Real.norm_of_nonneg (r.scale4_pos hd i).le, scale4_apply]
    exact (Real.rpow_le_rpow hd.le (le_max_left _ _) (h.weight4 i).1).trans
      (Real.rpow_le_self_of_one_le hm (h.weight4 i).2)
  exact (r.scaleL d).opNorm_le_bound hn fun x =>
    (norm_mul_le (r.scale4 d) x).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

end Frame.Rates

namespace Wedge.Sector

variable (S : Sector)

@[simp] lemma zoom_zero (x) : S.zoom x 0 = x := by simp [zoom]

def unzoom (x y : V 4) : V 4 := S.r.scaleL (S.ρ (sp x))⁻¹ (y - x)

@[simp] lemma unzoom_self (x) : S.unzoom x x = 0 := by simp [unzoom]

lemma zoom_def (x y) : S.zoom x y = x + S.r.scaleL (S.ρ (sp x)) y := rfl

lemma contDiff_zoom {n : ℕ∞ω} (x) : ContDiff ℝ n (S.zoom x) :=
  contDiff_const.add (S.r.scaleL _).contDiff

lemma contDiff_unzoom {n : ℕ∞ω} (x) : ContDiff ℝ n (S.unzoom x) :=
  (S.r.scaleL _).contDiff.comp (contDiff_id.sub contDiff_const)

lemma tendsto_zoom (x) : Tendsto (S.zoom x) (𝓝 0) (𝓝 x) := by
  simpa only [zoom_zero] using (S.contDiff_zoom (n := 0) x).continuous.tendsto 0

lemma tendsto_unzoom (x) : Tendsto (S.unzoom x) (𝓝 x) (𝓝 0) := by
  simpa only [unzoom_self] using (S.contDiff_unzoom (n := 0) x).continuous.tendsto x

lemma hasFDerivAt_zoom (x y) :
    HasFDerivAt (S.zoom x) (S.r.scaleL (S.ρ (sp x))) y :=
  (S.r.scaleL _).hasFDerivAt.const_add _

lemma Valid.zoom_unzoom {S} (h : Valid S) {x} (hx : x ∈ S.band) (y) :
    S.zoom x (S.unzoom x y) = y := by
  rw [zoom_def, unzoom, S.r.scaleL_scaleL_inv (h.ρ_pos hx), add_sub_cancel]

lemma Valid.unzoom_zoom {S} (h : Valid S) {x} (hx : x ∈ S.band) (y) :
    S.unzoom x (S.zoom x y) = y := by
  rw [unzoom, zoom_def, add_sub_cancel_left, S.r.scaleL_inv_scaleL (h.ρ_pos hx)]

end Wedge.Sector

namespace Wedge
open Ultra

/-! ## Families of sectors -/

theorem Sector.Valid.wvalid {S : Sector} (h : S.Valid) : WValid S := by
  have h0 : 0 ≺ 1 := strict_zero_iff.mpr (.of_forall one_ne_zero)
  exact ⟨.of_forall h, S, h, by simpa only [sub_self, norm_zero] using h0,
    by simpa only [sub_self] using h0, by simpa only [sub_self] using h0,
    by simpa only [sub_self] using h0, by simpa only [sub_self] using h0,
    by simpa only [sub_self] using h0⟩

namespace WValid

/-- A fixed reference. Time domains needn't be close. -/
structure Ref (S : Hy Sector) (S₀ : Sector) : Prop where
  valid : S₀.Valid
  r : Near (𝓝 S₀.r) S.r
  R : Near (𝓝 S₀.R) S.R
  bot : Near (𝓝 S₀.bot) S.bot
  lo : Near (𝓝 S₀.lo) S.lo
  hi : Near (𝓝 S₀.hi) S.hi
  δ : Near (𝓝 S₀.δ) S.δ

private theorem near_of_sub {x : Hy ℝ} {a : ℝ} (h : x - a ≺ 1) : Near (𝓝 a) x := by
  simpa only [Near, sub_add_cancel, zero_add] using (near_zero_iff.mpr h).tendsto.add_const a

theorem exists_ref {S : Hy Sector} (h : WValid S) : ∃ S₀, Ref S S₀ := by
  obtain ⟨S₀, v, r, R, b, l, u, d⟩ := h.near
  exact ⟨S₀, v, near_nhds_iff.mpr (by simpa only [dist_eq_norm] using r),
    near_of_sub R, near_of_sub b, near_of_sub l, near_of_sub u, near_of_sub d⟩

private theorem same {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) (ha : a ≠ 0) : x ≐ 1 := by
  refine ⟨.of_big (h.tendsto.isBigO_one _), ?_⟩
  by_contra hs
  have := near_zero_iff.mpr (show x ≺ 1 from hs)
  exact ha (tendsto_nhds_unique h.tendsto this.tendsto)

variable {S : Hy Sector}

theorem R (h : WValid S) : S.R ≐ 1 := by
  obtain ⟨_, H⟩ := h.exists_ref
  exact same H.R H.valid.R_pos.ne'

theorem lo (h : WValid S) : S.lo ≐ 1 := by
  obtain ⟨_, H⟩ := h.exists_ref
  exact same H.lo H.valid.lo_neg.ne

theorem hi (h : WValid S) : S.hi ≐ 1 := by
  obtain ⟨_, H⟩ := h.exists_ref
  exact same H.hi H.valid.hi_pos.ne'

theorem bot (h : WValid S) : S.bot ≐ 1 := by
  obtain ⟨_, H⟩ := h.exists_ref
  exact same H.bot H.valid.bot_neg.ne

theorem δ (h : WValid S) : S.δ ≐ 1 := by
  obtain ⟨_, H⟩ := h.exists_ref
  exact same H.δ H.valid.δ.1.ne'

theorem κ (h : WValid S) : S.r.κ ≐ 1 := by
  obtain ⟨_, H⟩ := h.exists_ref
  exact same (H.r.map continuousAt_fst) H.valid.κ.ne'

theorem α (h : WValid S) (i : Fin 2) : S.r.α i ≐ 1 := by
  obtain ⟨_, H⟩ := h.exists_ref
  exact same (H.r.map (contDiffAt_pi.mp
    (Frame.Rates.contDiffAt_α (k := 0) H.valid.κ.ne') i).continuousAt)
    (H.valid.α i).1.ne'

theorem coord (h : WValid S) {x : Hy (V 4)} (hx : Ev (x ∈ S.band)) (i : Hy (Fin 3)) :
    sp x i ≲ S.r.scale (S.ρ (sp x)) i := by
  apply Bound.trans (y := S.r.scale (S.ρ (sp x)) i * max S.hi (-S.lo))
  · apply Bound.of_abs_le
    filter_upwards [h.valid, hx] with _ hv hx using
      (hv.abs_band hx i).trans (le_abs_self _)
  · obtain ⟨_, H⟩ := h.exists_ref
    have hb : max S.hi (-S.lo) ≲ 1 :=
      .of_big ((H.hi.tendsto.max H.lo.tendsto.neg).isBigO_one _)
    simpa only [mul_one] using (Bound.refl (S.r.scale (S.ρ (sp x)) i)).mul hb

end WValid
end Wedge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
