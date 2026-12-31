module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.LinearAlgebra.Trace

/-!
# Angular tensors and round frames

For the news construction on the cone (cf. CLK §NP). Elementary
calculus in the ambient representation used throughout. Includes
the vanishing of transverse trace-free tensors on the round sphere.
Also basic frame algebra (using a projection/trace argument to get
completeness), the shear shift to set up transport, and frame
intertwiners.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped SmoothBranching.SmoothAt TangentTactic TensorLinear TensorRing.Gen

open _root_.Set _root_.Filter News
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {p : V 4} {σ τ : News}

/-! ## Dimension two -/

lemma sum_zero {f : Fin 3 → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∑ i, f i = 0) (i : Fin 3) : f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).mp h i (Finset.mem_univ _)

lemma sums_nonneg {f : Fin 3 → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i :=
  Finset.sum_nonneg fun _ _ => hf _

/-- Wedge a covector with a two-form; vanishes. We just compute the
squared norm (including summing over a tight frame for the covector). -/
lemma sky_wedge (hp : p ∈ cyl) (B : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, B i j = -B j i)
    (ht : ∀ i j, ∑ k, q p i k * B k j = B i j) (a i j k : Fin 3) :
    q p i a * B j k + q p j a * B k i + q p k a * B i j = 0 := by
  have h : ∑ a, ∑ i, ∑ j, ∑ k,
      (q p i a * B j k + q p j a * B k i + q p k a * B i j)^2 = 0 := by
    tensor_ring [q_symm p, hs, q_mul hp, ht, q_trace hp]
  replace h := sum_zero (fun _ => sums_nonneg fun _ => sums_nonneg fun _ =>
    sums_nonneg fun _ => sq_nonneg _) h a
  replace h := sum_zero (fun _ => sums_nonneg fun _ => sums_nonneg fun _ => sq_nonneg _) h i
  replace h := sum_zero (fun _ => sums_nonneg fun _ => sq_nonneg _) h j
  exact sq_eq_zero_iff.mp (sum_zero (fun _ => sq_nonneg _) h k)

/-- The curl in two slots is determined by its trace. -/
lemma skew_trace (hp : p ∈ cyl) (T : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j k, T i j k = -T j i k)
    (h₁ : ∀ i j k, ∑ l, q p i l * T l j k = T i j k)
    (h₃ : ∀ i j k, ∑ l, q p k l * T i j l = T i j k)
    (i j k : Fin 3) :
    T i j k = q p i k * (∑ l, T l j l) - q p j k * (∑ l, T l i l) := by
  have h : ∑ l, (q p i k * T j l l + q p j k * T l i l + q p l k * T i j l) = 0 :=
    Finset.sum_eq_zero fun l _ =>
      sky_wedge hp (fun i j => T i j l) (fun _ _ => hs ..) (fun _ _ => h₁ ..) k i j l
  tensor_linear [h, hs, h₃, q_symm p]

/-- A symmetric trace-free tensor in ambient format. -/
structure STF (p : V 4) (T : Mat 3 3) : Prop where
  hp : p ∈ cyl
  sy : Tᵀ = T
  tan : T *ᵥ sp p = 0
  tr : ∑ i, T i i = 0

namespace STF

variable {T S : Mat 3 3} (h : STF p T)
include h

lemma pr : q p * T = T := by
  tensor_linear unfolding [q] [h.sy, h.tan]

/-- Kulkarni–Nomizu product with q vanishes. -/
lemma wedge (i j k a : Fin 3) :
    q p i a * T j k - q p j a * T i k =
      q p i k * T j a - q p j k * T i a := by
  have hp := h.hp
  convert skew_trace hp (fun i j k => q p i a * T j k - q p j a * T i k) ?_ ?_ ?_ i j k using 1
  · tensor_linear [h.pr, h.tr, h.sy, q_symm p]
  · tensor_linear
  · tensor_linear [h.pr, q_mul hp]
  · tensor_linear [h.pr, h.sy]

lemma comp (h' : STF p S) (i a : Fin 3) :
    (∑ k, T i k * S k a) + (∑ k, S i k * T k a) =
      q p i a * ∑ j, ∑ k, T j k * S j k := by
  tensor_linear [h.wedge, h'.pr, h.sy, h'.sy, q_symm p, h'.tr]

end STF

/-! ## Derivatives -/

/-- Regularity rule for `smooth_at`. -/
lemma da_rule {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → F} {k : ℕ∞ω} (i : Fin 3) (h : ContDiffAt ℝ (k+1) f p) :
    ContDiffAt ℝ k (da i f) p :=
  cd_da h le_rfl i

lemma sp_time (p : V 4) : HasTan p (Pi.single 0 1) sp 0 :=
  ⟨differentiable_sp p, pd0_sp p⟩

lemma sp_angle (p : V 4) (i : Fin 3) : HasTan p (ea i p) sp (q p i) :=
  ⟨differentiable_sp p, funext fun k => (da_sp p i k).trans (q_symm p k i)⟩

/-- Solve routine regularity goals for cylinder derivatives. -/
scoped macro &"sky_cd" : tactic =>
  `(tactic| (
    intros
    try apply ContDiffAt.differentiableAt_one
    smooth_at [da_rule, cd_q]
    all_goals decide))

/-- Expand cylinder derivatives. -/
scoped syntax &"sky_deriv" (&" at " ident)? : tactic

macro_rules
  | `(tactic| sky_deriv $[at $loc]?) =>
      `(tactic| tangent_deriv (along := da) (disch := sky_cd) [sp_time, sp_angle] $[at $loc]?)

/-- A local hypothesis on the cylinder. -/
structure Around (p : V 4) (P : V 4 → Prop) : Prop where
  hp : p ∈ cyl
  ev : ∀ᶠ y in 𝓝[cyl] p, P y

namespace Around

variable {P Q : V 4 → Prop} (h : Around p P)
include h

lemma here : P p := h.ev.self_of_nhdsWithin h.hp

lemma near : ∀ᶠ y in 𝓝[cyl] p, Around y P := by
  filter_upwards [eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr h.ev]
    with _ hy hy' using ⟨hy, hy'⟩

lemma imp (f : ∀ y, Around y P → Q y) : Around p Q :=
  ⟨h.hp, h.near.mono f⟩

end Around

/-- A local angular tensor. -/
abbrev Shear (σ : News) (p : V 4) := Around p (AngularAt σ)

namespace Shear

variable (h : Shear σ p)
include h

lemma stf : STF p (σ p) :=
  ⟨h.hp, h.here.symm, h.here.tangent, h.here.trace⟩

lemma cd : ContDiffAt ℝ ∞ σ p := h.here.cd

lemma ev_sy : (fun y => (σ y)ᵀ) =ᶠ[𝓝[cyl] p] σ :=
  h.ev.mono fun _ hy => hy.symm

lemma ev_tan : (fun y => σ y *ᵥ sp y) =ᶠ[𝓝[cyl] p] fun _ => 0 :=
  h.ev.mono fun _ hy => hy.tangent

lemma ev_tr : (fun y => ∑ i, σ y i i) =ᶠ[𝓝[cyl] p] fun _ => 0 :=
  h.ev.mono fun _ hy => hy.trace

lemma nearby : ∀ᶠ y in 𝓝[cyl] p, Shear σ y := h.near

lemma time_here : AngularAt (pd 0 σ) p := by
  have := h.cd
  constructor
  · sky_cd
  · have e := pd0_congr h.hp h.ev_sy (by sky_cd) (by sky_cd)
    sky_deriv at e
    exact e
  · have e := pd0_congr h.hp h.ev_tan (by sky_cd) (by sky_cd)
    sky_deriv at e
    simpa using e
  · have e := pd0_congr h.hp h.ev_tr (by sky_cd) (by sky_cd)
    sky_deriv at e
    exact e

lemma time : Shear (pd 0 σ) p :=
  ⟨h.hp, h.nearby.mono fun _ hy => hy.time_here⟩

lemma da_sy (i : Fin 3) : (da i σ p)ᵀ = da i σ p := by
  have := h.cd
  have e := da_congr h.hp h.ev_sy (by sky_cd) (by sky_cd) i
  sky_deriv at e
  exact e

lemma da_tan (i : Fin 3) : da i σ p *ᵥ sp p = -σ p i := by
  have := h.cd
  have e := da_congr h.hp h.ev_tan (by sky_cd) (by sky_cd) i
  sky_deriv at e
  tensor_linear [e, h.stf.pr, h.stf.sy]

lemma da_tr (i : Fin 3) : ∑ j, da i σ p j j = 0 := by
  have := h.cd
  have e := da_congr h.hp h.ev_tr (by sky_cd) (by sky_cd) i
  sky_deriv at e
  exact e

lemma codazzi (i j k : Fin 3) :
    da i σ p j k - da j σ p i k + sp p j * σ p i k - sp p i * σ p j k =
      q p i k * divT σ p j - q p j k * divT σ p i := by
  let T (a b c : Fin 3) :=
    da a σ p b c - da b σ p a c + sp p b * σ p a c - sp p a * σ p b c
  have htr (b : Fin 3) : ∑ a, T a b a = divT σ p b := by
    unfold T divT
    tensor_linear [h.da_tr, h.da_sy, h.stf.tr, h.stf.tan]
  rw [← htr, ← htr]
  apply skew_trace h.hp T
  · unfold T
    tensor_linear
  · unfold T
    tensor_linear unfolding [q] [da_tangent σ h.hp, h.da_tan, h.da_sy,
      h.stf.tan, h.stf.sy, cyl_dot h.hp]
  · unfold T
    tensor_linear unfolding [q] [h.da_tan, h.stf.tan, h.stf.sy]

lemma divTan : sp p ⬝ᵥ divT σ p = 0 := by
  tensor_linear unfolding [divT] [h.da_tan, h.stf.tr]

lemma div_pr : q p *ᵥ divT σ p = divT σ p := by
  tensor_linear unfolding [q] [h.divTan]

end Shear

/-! ## Coefficients on a cut -/

lemma divT_cd (h : ContDiffAt ℝ ∞ σ p) : ContDiffAt ℝ ∞ (divT σ) p := by
  unfold divT
  sky_cd

lemma mag_sy (σ : News) (p : V 4) : (mag σ p)ᵀ = -mag σ p := by
  tensor_linear unfolding [mag]

namespace Shear

variable (h : Shear σ p)
include h

lemma cd_div : ContDiffAt ℝ ∞ (divT σ) p :=
  divT_cd h.cd

lemma cd_mag : ContDiffAt ℝ ∞ (mag σ) p := by
  have := h.cd
  have := h.cd_div
  unfold mag
  sky_cd

lemma radA_shear : Shear (radA σ) p := h.time.time

lemma B_tan : sp p ⬝ᵥ radB σ p = 0 := by rw [radB, dotProduct_neg, h.time.divTan, neg_zero]

lemma B_pr : q p *ᵥ radB σ p = radB σ p := by
  rw [radB, Matrix.mulVec_neg, h.time.div_pr]

lemma cd_B : ContDiffAt ℝ ∞ (radB σ) p := h.time.cd_div.neg

lemma cd_P : ContDiffAt ℝ ∞ (screenP σ) p := by
  have := h.cd
  unfold screenP
  sky_cd

lemma pd_div : pd 0 (divT σ) p = -radB σ p := by
  rw [radB, neg_neg]
  have := h.cd
  unfold divT
  sky_deriv
  simp only [pd0_da (h.cd.of_le (by decide))]

lemma pd_B : pd 0 (radB σ) p = -divT (radA σ) p := by
  have := h.time.cd_div
  unfold radB
  sky_deriv
  rw [h.time.pd_div, radB, neg_neg]
  rfl

lemma pd_P : pd 0 (screenP σ) p = -radA σ p := by
  have := h.cd
  unfold screenP
  sky_deriv
  unfold radA
  tensor_linear [pd0_q p]

lemma da_div_tan (i : Fin 3) : sp p ⬝ᵥ da i (divT σ) p = -divT σ p i := by
  have := h.cd_div
  have ev : (fun y => sp y ⬝ᵥ divT σ y) =ᶠ[𝓝[cyl] p] fun _ => 0 :=
    h.nearby.mono fun _ hy => hy.divTan
  have e := da_congr h.hp ev (by sky_cd) (by sky_cd) i
  sky_deriv at e
  tensor_linear [e => [1], h.div_pr]

lemma mag_tan : mag σ p *ᵥ sp p = 0 := by
  unfold mag
  tensor_linear [h.stf.tan, h.stf.sy, h.time.stf.tan, h.time.stf.sy,
    h.da_div_tan, da_tangent (divT σ) h.hp, cyl_dot h.hp, h.divTan]

lemma mag_pr : q p * mag σ p = mag σ p := by
  tensor_linear unfolding [q] [mag_sy σ p, h.mag_tan]

lemma da_mag_tan (i : Fin 3) :
    da i (mag σ) p *ᵥ sp p = mag σ p i := by
  have := h.cd_mag
  have ev : (fun y => mag σ y *ᵥ sp y) =ᶠ[𝓝[cyl] p] fun _ => 0 :=
    h.nearby.mono fun _ hy => hy.mag_tan
  have e := da_congr h.hp ev (by sky_cd) (by sky_cd) i
  sky_deriv at e
  tensor_linear [e, mag_sy σ p, h.mag_pr]

lemma bDot_tangent (c : V 4 → ℝ) : sp p ⬝ᵥ bDot σ c p = 0 := by
  tensor_linear unfolding [bDot, divT] [h.da_mag_tan, mag_sy σ p, da_tangent c h.hp,
    h.stf.sy, h.stf.tan]

lemma pd_da_div (i : Fin 3) :
    pd 0 (da i (divT σ)) p = -da i (radB σ) p := by
  have := h.cd_div
  have := h.cd_B
  have ev : pd 0 (divT σ) =ᶠ[𝓝[cyl] p] fun y => -radB σ y :=
    h.nearby.mono fun _ hy => hy.pd_div
  rw [pd0_da (h.cd_div.of_le (by decide)), da_congr h.hp ev (by sky_cd) (by sky_cd)]
  sky_deriv
  rfl

lemma pd_mag (i j : Fin 3) :
    pd 0 (mag σ) p i j =
      (da i (radB σ) p j + sp p j * radB σ p i)
      - (da j (radB σ) p i + sp p i * radB σ p j)
      - (∑ k, σ p i k * radA σ p j k) + ∑ k, σ p j k * radA σ p i k := by
  have := h.cd
  have := h.cd_div
  unfold mag
  sky_deriv
  tensor_linear unfolding [radA] [h.pd_da_div, h.pd_div]

end Shear

/-! ## Rigidity on the whole sky

A tangential TT tensor is zero. We give a maximum principle proof to
fit this representation. In fact, in *ambient Cartesian components*
all its entries are harmonic! This follows easily by commuting the
curl and divergence relations (keeping track of radial components).
-/

lemma Shear.lap (h : Shear σ p)
    (hd : divT σ =ᶠ[𝓝[cyl] p] fun _ => 0)
    (j k : Fin 3) : ∑ i, da i (da i σ) p j k = 0 := by
  have := h.cd
  have ed : ∑ i, da j (da i σ) p i k = 0 := by
    unfold divT at hd
    have e := da_congr h.hp hd (by sky_cd) (by sky_cd) j
    sky_deriv at e
    exact congrFun e k
  have ec (i : Fin 3) :
      da i (da i σ) p j k - da i (da j σ) p i k +
      (q p i j * σ p i k + sp p j * da i σ p i k) -
      (q p i i * σ p j k + sp p i * da i σ p j k) = 0 := by
    have ev : (fun y =>
        da i σ y j k - da j σ y i k + sp y j * σ y i k - sp y i * σ y j k)
        =ᶠ[𝓝[cyl] p] fun _ => 0 := by
      filter_upwards [h.nearby, hd] with y hy he
      simp [hy.codazzi, he]
    have e := da_congr h.hp ev (by sky_cd) (by sky_cd) i
    sky_deriv at e
    tensor_linear [e]
  tensor_linear unfolding [divT] [ec, da_comm (h.cd.of_le (by decide)), ed,
    h.da_sy, h.da_tan, da_tangent σ h.hp, hd.self_of_nhdsWithin h.hp,
    h.stf.pr, q_symm p, q_trace h.hp, h.stf.sy]

private lemma second_deriv_nonpos {g : ℝ → ℝ}
    (hc : ContinuousAt g 0) (hm : IsLocalMax g 0) : deriv (deriv g) 0 ≤ 0 := by
  by_contra! hp
  have hw := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hw, hm] with t h₁ h₂ using le_antisymm h₂ h₁
  rw [he.deriv.deriv_eq] at hp
  simp at hp

/-- Local maximum testing in spatial directions. -/
private lemma second_nonpos {g : V 4 → ℝ} (hc : ContDiffAt ℝ 2 g p)
    (hm : ∀ᶠ y in 𝓝 p, y 0 = p 0 → g y ≤ g p)
    (v : V 4) (hv : v 0 = 0) :
    fderiv ℝ g p v = 0 ∧ fderiv ℝ (fderiv ℝ g) p v v ≤ 0 := by
  let c (t : ℝ) := p + t • v
  have dc : ∀ t, HasDerivAt c v t := by
    intro t
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add p)
  have ce : c 0 = p := by simp [c]
  have ct : Tendsto c (𝓝 0) (𝓝 p) := ce ▸ (dc 0).continuousAt
  have cm : IsLocalMax (g ∘ c) 0 := by
    filter_upwards [ct.eventually hm] with t ht
    dsimp
    rw [ce]
    apply ht
    simp [c, hv]
  have hc0 : ContDiffAt ℝ 2 g (c 0) := by rwa [ce]
  have he : deriv (g ∘ c) =ᶠ[𝓝 0] fun t => fderiv ℝ g (c t) v := by
    filter_upwards [ct.eventually (hc.eventually (by decide))] with t ht
    exact ((ht.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (dc t)).deriv
  rw [← ce]
  constructor
  · rw [← he.eq_of_nhds]
    exact cm.deriv_eq_zero
  have h2 : HasDerivAt (fun t => fderiv ℝ g (c t) v)
      (fderiv ℝ (fderiv ℝ g) (c 0) v v) 0 := by
    have df := (hc0.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    simpa using (df.hasFDerivAt.comp_hasDerivAt 0 (dc 0)).clm_apply (hasDerivAt_const _ v)
  rw [← h2.deriv, ← he.deriv_eq]
  exact second_deriv_nonpos (hc0.continuousAt.comp (dc 0).continuousAt) cm

private lemma dd_nonpos {g : V 4 → ℝ} (hc : ContDiffAt ℝ 2 g p)
    (hm : ∀ᶠ y in 𝓝 p, y 0 = p 0 → g y ≤ g p)
    (i : Fin 3) : da i (da i g) p ≤ 0 := by
  have hv : da i (ea i) p 0 = 0 := by rw [da_ea, tx_zero]
  have h₁ := (second_nonpos hc hm _ hv).1
  have h₂ := (second_nonpos hc hm _ (ea_zero i p)).2
  change da i (fun y => fderiv ℝ g y (ea i y)) p ≤ 0
  tangent_deriv (along := da)
  · rw [h₁, add_zero]
    exact h₂
  · exact (hc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  · exact df_ea i p

lemma dd_nonpos_slice {f : V 4 → ℝ} (hp : p ∈ cyl) (hc : ContDiffAt ℝ 2 f p)
    (hm : ∀ y ∈ cyl, y 0 = p 0 → f y ≤ f p)
    (i : Fin 3) : da i (da i f) p ≤ 0 := by
  let g := f ∘ toCyl
  have hg : ContDiffAt ℝ 2 g p :=
    (show ContDiffAt ℝ 2 f (toCyl p) by rwa [toCyl_eq hp]).comp p
      (cd_toCyl (cyl_sp_ne hp))
  have he (y : V 4) : y ∈ cyl → f y = g y := by
    intro hy; rw [show g y = f (toCyl y) from rfl, toCyl_eq hy]
  have he' : da i f =ᶠ[𝓝[cyl] p] da i g := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (hc.eventually (by decide)),
      nhdsWithin_le_nhds (hg.eventually (by decide))] with y hy h₁ h₂
    exact da_congr hy (eventually_mem_nhdsWithin.mono he)
      (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide)) i
  rw [da_congr hp he' (by sky_cd) (by sky_cd)]
  refine dd_nonpos hg ?_ i
  filter_upwards [continuous_sp.continuousAt.eventually_ne (cyl_sp_ne hp)] with y hy e
  rw [← he p hp]
  exact hm (toCyl y) (toCyl_mem hy) e

def energy (σ : News) (p : V 4) : ℝ :=
  ∑ j, ∑ k, σ p j k * σ p j k

lemma energy_nonneg (σ : News) (p : V 4) : 0 ≤ energy σ p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma Shear.da_energy (h : Shear σ p) (i : Fin 3) :
    da i (energy σ) p = 2 * ∑ j, ∑ k, σ p j k * da i σ p j k := by
  have := h.cd
  unfold energy
  sky_deriv
  tensor_linear

lemma Shear.cd_energy (h : Shear σ p) : ContDiffAt ℝ ∞ (energy σ) p := by
  have := h.cd
  unfold energy
  sky_cd

lemma Shear.dd_energy (h : Shear σ p) (i : Fin 3) :
    da i (da i (energy σ)) p =
      2 * ∑ j, ∑ k, (da i σ p j k ^ 2 + σ p j k * da i (da i σ) p j k) := by
  have := h.cd
  have := h.cd_energy
  have he : da i (energy σ) =ᶠ[𝓝[cyl] p]
      fun y => 2 * ∑ j, ∑ k, σ y j k * da i σ y j k :=
    h.nearby.mono fun _ hy => hy.da_energy i
  rw [da_congr h.hp he (by sky_cd) (by sky_cd)]
  sky_deriv
  tensor_linear

lemma Shear.zero_at_max (h : Shear σ p) (hd : divT σ =ᶠ[𝓝[cyl] p] fun _ => 0)
    (hm : ∀ y ∈ cyl, y 0 = p 0 → energy σ y ≤ energy σ p) :
    σ p = 0 := by
  have lap : (∑ i, da i (da i (energy σ)) p) = 2 * ∑ i, ∑ j, ∑ k, da i σ p j k ^ 2 := by
    tensor_linear [h.dd_energy, h.lap hd]
  have hz : ∑ i, ∑ j, ∑ k, da i σ p j k ^ 2 = 0 := by
    refine le_antisymm ?_ (sums_nonneg fun _ => sums_nonneg fun _ =>
      sums_nonneg fun _ => sq_nonneg _)
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
    rw [mul_zero, ← lap]
    exact Finset.sum_nonpos fun i _ => dd_nonpos_slice h.hp
      (h.cd_energy.of_le (by decide)) hm i
  funext i
  have e : da i σ p = 0 := by
    funext j k
    replace hz := sum_zero (fun _ => sums_nonneg fun _ =>
      sums_nonneg fun _ => sq_nonneg _) hz i
    replace hz := sum_zero (fun _ => sums_nonneg fun _ => sq_nonneg _) hz j
    exact sq_eq_zero_iff.mp (sum_zero (fun _ => sq_nonneg _) hz k)
  change σ p i = 0
  simpa [e] using (h.da_tan i).symm

lemma compact_slice (u : ℝ) : IsCompact {p ∈ cyl | p 0 = u} := by
  have e : {p ∈ cyl | p 0 = u} = (tx u '' sky) := by
    ext p
    constructor
    · rintro ⟨hp, rfl⟩; exact ⟨sp p, hp, tx_sp p⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨tx_mem_cyl.mpr hx,rfl⟩
  rw [e]
  exact (isCompact_rad_eq 1).image (continuous_const.tx continuous_id)

/-- Vanishing of round TT tensors. -/
theorem tt (hp : p ∈ cyl)
    (h : ∀ y ∈ cyl, y 0 = p 0 →
      Shear σ y ∧ divT σ =ᶠ[𝓝[cyl] y] fun _ => 0) :
    σ p = 0 := by
  obtain ⟨y,⟨hy,e⟩,hm⟩ := (compact_slice (p 0)).exists_isMaxOn ⟨p,hp,rfl⟩
    (fun z hz => (h z hz.1 hz.2).1.cd_energy.continuousAt.continuousWithinAt)
  have he := h y hy e
  have hz := he.1.zero_at_max he.2 fun _ ha ha' => hm ⟨ha,ha'.trans e⟩
  have h0 : energy σ p = 0 := le_antisymm ((hm ⟨hp,rfl⟩).trans (by simp [energy,hz]))
    (energy_nonneg ..)
  funext i j
  replace h0 := sum_zero (fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) h0 i
  exact mul_self_eq_zero.mp (sum_zero (fun _ => mul_self_nonneg _) h0 j)

/-! ## Spacetime and tractor frame algebra -/

open Cartan
variable {T U : SkyFrame} {A B : Conn} {z z' v v' : V 4 → V 4} {w w' : V 4 → ℝ}

private lemma proj_one {d : ℕ} {P : Mat d d}
    (he : P * P = P) (ht : ∑ i, P i i = (d : ℝ)) :
    P = 1 := by
  change Matrix.trace P = _ at ht
  have h : IsIdempotentElem P := he
  suffices 1 - P = 0 from (sub_eq_zero.mp this).symm
  apply Matrix.toLinAlgEquiv'.injective
  rw [map_zero]
  apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (h.one_sub.map _)
  rw [show Matrix.toLinAlgEquiv' (1-P) = Matrix.toLin' (1-P) from rfl, Matrix.trace_toLin'_eq]
  simp [ht]

section Screen

variable {G : Mat 4 4} {l n : V 4} {e : Fin 3 → V 4} (hs : Screen p G l e)
include hs

lemma pr_e (i : Fin 3) : ∑ j, q p i j • e j = e i := by
  tensor_linear unfolding [q] [hs.tangent]

lemma lastSlot_valid (seed : V 4) (hy : bil G seed l ≠ 0) :
    LastSlot G l e (lastSlot G l e seed) := by
  let t := (bil G seed l)⁻¹ • seed
  let u := t - ∑ i, bil G t (e i) • e i
  have ht : bil G t l = 1 := by
    unfold t
    tensor_linear unfolding [bil] [inv_mul_cancel₀ hy]
  have hu : bil G u l = 1 := by
    unfold u
    tensor_linear unfolding [bil] [ht, hs.symm, hs.le]
  have hu' (i : Fin 3) : bil G u (e i) = 0 := by
    unfold u
    tensor_linear unfolding [bil] [hs.ee, q_symm p, pr_e hs]
  change LastSlot _ _ _ (u - (bil G u u / 2) • l)
  constructor <;> tensor_linear unfolding [bil] [hs.ll, hs.le, hs.symm, hu, hu']

lemma spacetime_complete (h : LastSlot G l e n) :
    (Matrix.vecMulVec l n + Matrix.vecMulVec n l + ∑ i, Matrix.vecMulVec (e i) (e i)) * G = 1 := by
  apply proj_one
  · tensor_linear unfolding [bil] [hs.ll, hs.le, hs.symm, hs.ee, h.vl, h.ve, h.vv,
      pr_e hs]
  · norm_num
    tensor_linear unfolding [bil] [hs.ee, hs.symm, h.vl, q_trace hs.mem]

lemma spacetime_expand (h : LastSlot G l e n) (u : V 4) :
    bil G n u • l + bil G l u • n + ∑ i, bil G (e i) u • e i = u := by
  tensor_linear unfolding [bil] [spacetime_complete hs h]

lemma lastSlot_unique {n' : V 4} (h : LastSlot G l e n) (h' : LastSlot G l e n') : n = n' := by
  have he : n' = bil G n n' • l + n := by
    tensor_linear unfolding [bil] [spacetime_expand hs h n' => [3], h'.vl, h'.ve, hs.symm]
  have hz : bil G n n' = 0 := by
    have hu : bil G (bil G n n' • l + n) n' = 0 := by rw [← he, h'.vv]
    tensor_linear unfolding [bil] [hu => [1], h'.vl, hs.symm]
  simpa [hz] using he.symm

end Screen

lemma pair_X : pair X X = 0 := by rw [pair_X_right]; rfl

lemma adapted_screen {f : Frame}
    (ht : BasisAt T p) (ha : AdaptedAt T f z w v p) (hf : ∀ i, pair X (f i) = 0) :
    Screen p (w p ^ 2 • gram f) (pd 0 z p) (fun i => da i z p) ∧
    LastSlot (w p ^ 2 • gram f) (pd 0 z p) (fun i => da i z p) (v p) := by
  obtain ⟨r,hr⟩ := ha.N
  have step (u v' : V 4) (s t : ℝ) :
      bil (w p ^ 2 • gram f) u v' =
        pair (w p • evalOne f u + s • X) (w p • evalOne f v' + t • X) := by
    tensor_linear unfolding [gram, pair, bil, evalOne] [hf, pair_X, transpose_tau]
  refine ⟨⟨ht.mem, (isSymm_gram f).smul _, ?_, ?_, ?_, da_tangent z ht.mem⟩, ⟨?_,?_,?_⟩⟩
  · rw [step, ← ha.L, ht.LL]
  · intro; rw [step, ← ha.L, ← ha.E, ht.LE]
  · intro i j; rw [step, ← ha.E, ← ha.E, ht.EE]
  · rw [step, ← hr, ← ha.L, Cartan.pair_comm, ht.LN]
  · intro; rw [step, ← hr, ← ha.E, ht.NE]
  · rw [step, ← hr, ht.NN]

lemma basis_pr (ht : BasisAt T p) (i : Fin 3) :
    ∑ j, q p i j • T.E j p = T.E i p := by
  tensor_linear unfolding [q] [ht.tangent]

/-- Tensor calculations with tractor frames. -/
scoped syntax &"frame_linear" term:max (&" degree " num)?
  (&" unfolding " "[" ident,* "]")? (" [" TensorLinear.triggerRule,* "]")? : tactic

macro_rules
  | `(tactic| frame_linear $h $[degree $d]? $[unfolding [$ds,*]]? $[[$rs,*]]?) => do
      let ds := (ds.map (·.getElems)).getD #[]
      let rs := (rs.map (·.getElems)).getD #[]
      `(tactic| tensor_linear $[degree $d]? unfolding [Cartan.wedge, dyad, pair, bil, $ds,*]
        [ ($h).ξξ, ($h).ξY, ($h).ξL, ($h).ξN, ($h).ξE,
          ($h).YY, ($h).YL, ($h).YN, ($h).YE, ($h).LL, ($h).LN, ($h).LE,
          ($h).NN, ($h).NE, ($h).EE, ($h).tangent, basis_pr $h,
          transpose_tau, $rs,*])

lemma frame_map_at (ht : BasisAt T p) (hu : BasisAt U p) :
    FrameMapAt T U (T.map U p) p := by
  constructor <;> unfold SkyFrame.map <;> frame_linear ht [basis_pr hu, q_symm p]

lemma frame_right (V : SkyFrame) {h : Mat 6 6} (hh : FrameMapAt T U h p) :
    h * V.map T p = V.map U p := by
  tensor_linear unfolding [SkyFrame.map, dyad] [hh.ξ, hh.Y, hh.L, hh.N, hh.E]

lemma frame_one (ht : BasisAt T p) : T.map T p = 1 := by
  refine proj_one (frame_right T (frame_map_at ht ht)) ?_
  norm_num
  frame_linear ht unfolding [SkyFrame.map] [q_trace ht.mem]

lemma basis_expand (ht : BasisAt T p) (x : V 6) :
    pair (T.Y p) x • T.ξ p + pair (T.ξ p) x • T.Y p +
      pair (T.N p) x • T.L p + pair (T.L p) x • T.N p +
      ∑ i, pair (T.E i p) x • T.E i p = x := by
  tensor_linear unfolding [pair, bil, SkyFrame.map, dyad] [frame_one ht, transpose_tau]

lemma frame_map (ht : BasisAt T p) (hu : BasisAt U p) :
    (T.map U p)ᵀ * tau * T.map U p = tau ∧
    FrameMapAt T U (T.map U p) p := by
  refine ⟨?_, frame_map_at ht hu⟩
  have e : (T.map U p)ᵀ * tau = tau * U.map T p := by
    tensor_linear unfolding [SkyFrame.map, dyad] [transpose_tau]
  rw [e, Matrix.mul_assoc, frame_right T (frame_map_at hu ht), frame_one ht, Matrix.mul_one]

lemma eq_frame_map (ht : BasisAt T p) {h : Mat 6 6} (hh : FrameMapAt T U h p) :
    h = T.map U p := by
  rw [← frame_right T hh, frame_one ht, Matrix.mul_one]

lemma cd_map (ht : SmoothAt T p) (hu : SmoothAt U p) :
    ContDiffAt ℝ ∞ (T.map U) p := by
  cases ht; cases hu
  unfold SkyFrame.map dyad Matrix.vecMulVec
  sky_cd

lemma basis_ext (ht : BasisAt T p) {x y : V 6}
    (hξ : pair (T.ξ p) x = pair (T.ξ p) y)
    (hL : pair (T.L p) x = pair (T.L p) y)
    (hE : ∀ i, pair (T.E i p) x = pair (T.E i p) y)
    (hY : pair (T.Y p) x = pair (T.Y p) y)
    (hN : pair (T.N p) x = pair (T.N p) y) :
    x = y := by
  rw [← basis_expand ht x, ← basis_expand ht y]
  simp_rw [hξ, hL, hE, hY, hN]

lemma matrix_ext (ht : BasisAt T p) {a b : Mat 6 6}
    (hξ : a *ᵥ T.ξ p = b *ᵥ T.ξ p)
    (hL : a *ᵥ T.L p = b *ᵥ T.L p)
    (hE : ∀ i, a *ᵥ T.E i p = b *ᵥ T.E i p)
    (hY : a *ᵥ T.Y p = b *ᵥ T.Y p)
    (hN : a *ᵥ T.N p = b *ᵥ T.N p) : a = b := by
  rw [← Matrix.mul_one a, ← Matrix.mul_one b, ← frame_one ht]
  tensor_linear unfolding [SkyFrame.map, dyad] [hξ, hL, hE, hY, hN]

/-! ## The shear shift -/

lemma shift_skew (T : SkyFrame) (σ : News) (p : V 4) (i : Fin 3) :
    skew (shift T σ p i) := by
  unfold shift
  apply skew.sub
  · apply skew.sub <;> exact skew_sum fun _ _ => (skew_wedge ..).smul _
  · exact (skew_wedge ..).smul _

lemma shift_tangent (T : SkyFrame) (hs : Shear σ p) :
    ∑ i, sp p i • shift T σ p i = 0 := by
  tensor_linear unfolding [shift] [hs.stf.sy, hs.stf.tan, hs.time.stf.sy,
    hs.time.stf.tan, hs.divTan]

section Shift

variable (ht : BasisAt T p)
include ht

lemma shift_ann (σ : News) (i : Fin 3) : shift T σ p i *ᵥ T.ξ p = 0 := by
  frame_linear ht unfolding [shift]

lemma shiftL (σ : News) (i : Fin 3) : shift T σ p i *ᵥ T.L p = 0 := by
  frame_linear ht unfolding [shift]

lemma shiftE (hs : Shear σ p) (i j : Fin 3) :
    shift T σ p i *ᵥ T.E j p = pd 0 σ p i j • T.ξ p - σ p i j • T.L p := by
  frame_linear ht unfolding [shift] [hs.time.stf.sy, hs.time.stf.pr, hs.stf.sy,
    hs.stf.pr, q_symm p]

lemma shiftY (σ : News) (i : Fin 3) :
    shift T σ p i *ᵥ T.Y p = divT σ p i • T.L p - ∑ j, pd 0 σ p i j • T.E j p := by
  frame_linear ht unfolding [shift]

lemma shiftN (σ : News) (i : Fin 3) :
    shift T σ p i *ᵥ T.N p = (∑ j, σ p i j • T.E j p) - divT σ p i • T.ξ p := by
  frame_linear ht unfolding [shift]

variable {a a' : Mat 6 6} {d d' : Fin 3 → Mat 6 6} (hr : RowsAt T a d σ p)
include hr

lemma rows_unique (hr' : RowsAt T a' d' σ p) : a = a' ∧ d = d' := by
  constructor
  · refine matrix_ext ht (add_left_cancel (hr.lξ.trans hr'.lξ.symm))
      (add_left_cancel (hr.lL.trans hr'.lL.symm))
      (fun i => add_left_cancel ((hr.lE i).trans (hr'.lE i).symm))
      (add_left_cancel (hr.lY.trans hr'.lY.symm))
      (add_left_cancel (hr.lN.trans hr'.lN.symm))
  · funext i
    exact matrix_ext ht
      (add_left_cancel ((hr.eξ i).trans (hr'.eξ i).symm))
      (add_left_cancel ((hr.eL i).trans (hr'.eL i).symm))
      (fun j => add_left_cancel ((hr.eE i j).trans (hr'.eE i j).symm))
      (add_left_cancel ((hr.eY i).trans (hr'.eY i).symm))
      (add_left_cancel ((hr.eN i).trans (hr'.eN i).symm))

lemma rows_iff (hs : ∀ᶠ y in 𝓝[cyl] p, AngularAt σ y)
    (ht' : ∀ᶠ y in 𝓝[cyl] p, AngularAt τ y)
    (a' : Mat 6 6) (d' : Fin 3 → Mat 6 6) :
    RowsAt T a' d' τ p ↔
      a' = a ∧ ∀ i, d' i = d i + shift T τ p i - shift T σ p i := by
  replace hs : Shear σ p := ⟨ht.mem, hs⟩
  replace ht' : Shear τ p := ⟨ht.mem, ht'⟩
  have hw : RowsAt T a (fun i => d i + shift T τ p i - shift T σ p i) τ p := by
    refine ⟨hr.lξ,hr.lL,hr.lE,hr.lY,hr.lN,?_,?_,?_,?_,?_⟩
    · tensor_linear [hr.eξ, shift_ann ht σ, shift_ann ht τ]
    · tensor_linear [hr.eL, shiftL ht σ, shiftL ht τ]
    · tensor_linear unfolding [screenP] [hr.eE, shiftE ht hs, shiftE ht ht']
    · tensor_linear unfolding [screenP] [hr.eY, shiftY ht σ, shiftY ht τ]
    · tensor_linear [hr.eN, shiftN ht σ, shiftN ht τ]
  constructor
  · intro h
    have he := rows_unique ht h hw
    exact ⟨he.1, congrFun he.2⟩
  · rintro ⟨he,h⟩; rw [he, funext h]; exact hw

end Shift

lemma config_congr (ht : ConfigAt T A z w v σ p)
    (ha : AngularAt τ p)
    (he : σ =ᶠ[𝓝[cyl] p] τ) : ConfigAt T A z w v τ p := by
  have hp := ht.basis.mem
  have es := he.self_of_nhdsWithin hp
  have d₁ := ht.angular.cd.differentiableAt (by decide)
  have d₂ := ha.cd.differentiableAt (by decide)
  have ep : screenP σ p = screenP τ p := by
    simp only [screenP, pd0_congr hp he d₁ d₂]
  have ed : divT σ p = divT τ p := by
    unfold divT
    simp only [da_congr hp he d₁ d₂]
  exact { ht with
    angular := ha
    rows := { ht.rows with
      eE := by rw [← ep, ← es]; exact ht.rows.eE
      eY := by rw [← ep, ← ed]; exact ht.rows.eY
      eN := by rw [← es, ← ed]; exact ht.rows.eN } }

lemma goal_skew (T : SkyFrame) (σ : News) (c : V 4 → ℝ) (b : V 4 → V 3) (p : V 4) :
    skew (goalLV T σ c p) ∧ ∀ i, skew (goalVA T σ c b p i) :=
  ⟨skew_wedge .., fun _ => skew_wedge ..⟩

lemma goal_tangent {b : V 4 → V 3}
    (T : SkyFrame) (c : V 4 → ℝ) (hs : Shear σ p) (hb : sp p ⬝ᵥ b p = 0) :
    ∑ i, sp p i • goalVA T σ c b p i = 0 := by
  tensor_linear unfolding [goalVA, Cartan.wedge, dyad]
    [mag_sy σ p, hs.mag_tan, hb, q_symm p, q_sp hs.hp]

/-! ## Tangential differentiation -/

inductive Dir where
  | time
  | ang (i : Fin 3)

open Dir

def Dir.vec (t : Dir) (p : V 4) : V 4 :=
  match t with
  | time => Pi.single 0 1
  | ang i => ea i p

section Deriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V 4 → E}

def tang (t : Dir) (f : V 4 → E) (p : V 4) : E :=
  fderiv ℝ f p (t.vec p)

lemma tang_time (f : V 4 → E) : tang time f = pd 0 f := rfl

lemma tang_ang (i : Fin 3) (f : V 4 → E) : tang (ang i) f = da i f := rfl

lemma tang_congr (hp : p ∈ cyl) (h : f =ᶠ[𝓝[cyl] p] g)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (t : Dir) :
    tang t f p = tang t g p := by
  cases t
  · exact pd0_congr hp h hf hg
  · exact da_congr hp h hf hg _

lemma cd_tang {k : ℕ∞ω} (t : Dir) (hf : ContDiffAt ℝ (k + 1) f p) :
    ContDiffAt ℝ k (tang t f) p := by
  cases t
  · rw [tang_time]; smooth_at
  · exact da_rule _ hf

def br (p : V 4) (s t : Dir) : ℝ :=
  match s, t with
  | ang i, ang _ => sp p i
  | _, _ => 0

lemma tang_comm (hf : ContDiffAt ℝ 2 f p) (s t : Dir) :
    tang s (tang t f) p - tang t (tang s f) p =
      br p s t • tang t f p - br p t s • tang s f p := by
  cases s <;> cases t
  · simp
  · simp [tang_time, tang_ang, br, pd0_da hf]
  · simp [tang_time, tang_ang, br, pd0_da hf]
  · exact da_comm hf _ _

end Deriv

/-- Pullback connection potential. -/
def pot (A : Conn) (z : V 4 → V 4) (t : Dir) (p : V 4) : Mat 6 6 :=
  evalOne (A (z p)) (tang t z p)

/-- Tangential pullback derivative. -/
def cov (A : Conn) (z : V 4 → V 4) (t : Dir) (s : V 4 → V 6) (p : V 4) : V 6 :=
  tang t s p + pot A z t p *ᵥ s p

lemma pot_skew (hg : Good (A (z p))) (t : Dir) : skew (pot A z t p) :=
  skew_evalOne _ hg.sk _

variable {k : ℕ∞ω} {f g : V 4 → V 6}

lemma cd_pot (t : Dir) (ha : ContDiffAt ℝ k A (z p)) (hz : ContDiffAt ℝ (k+1) z p) :
    ContDiffAt ℝ k (pot A z t) p :=
  cd_evalOne (ha.comp p (hz.of_le le_self_add)) (cd_tang t hz)

lemma cd_cov (t : Dir) (hf : ContDiffAt ℝ (k+1) f p)
    (ha : ContDiffAt ℝ k A (z p)) (hz : ContDiffAt ℝ (k+1) z p) :
    ContDiffAt ℝ k (cov A z t f) p := by
  unfold cov
  smooth_at [cd_tang, cd_pot]
  exact le_self_add

lemma cov_congr (hp : p ∈ cyl) (h : f =ᶠ[𝓝[cyl] p] g)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (t : Dir) :
    cov A z t f p = cov A z t g p := by
  unfold cov
  rw [tang_congr hp h hf hg, h.self_of_nhdsWithin hp]

lemma cov_pair (ha : Good (A (z p)))
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (t : Dir) :
    pair (cov A z t f p) (g p) + pair (f p) (cov A z t g p) =
      tang t (fun y => pair (f y) (g y)) p := by
  unfold pair bil
  tangent_deriv (along := tang) (disch := assumption)
  tensor_linear unfolding [cov] [pot_skew ha t]

lemma cov_zero (A : Conn) (z : V 4 → V 4) (t : Dir) (p : V 4) :
    cov A z t (fun _ => 0) p = 0 := by simp [cov, tang]

lemma cov_smul {c : V 4 → ℝ} (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p)
    (t : Dir) :
    cov A z t (fun y => c y • f y) p =
      tang t c p • f p + c p • cov A z t f p := by
  unfold cov
  tangent_deriv (along := tang) (disch := assumption)
  tensor_linear

scoped macro &"cov_cd" : tactic =>
  `(tactic| (
    intros
    try apply ContDiffAt.differentiableAt_one
    smooth_at [cd_cov, cd_pot, cd_tang, da_rule, cd_q, cd_pair, cd_evalOne]
    all_goals decide))

lemma tang_pot (ha : DifferentiableAt ℝ A (z p)) (hz : ContDiffAt ℝ 2 z p)
    (s t : Dir) :
    tang s (pot A z t) p =
      evalOne (A (z p)) (tang s (tang t z) p) +
      evalOne (fderiv ℝ A (z p) (tang s z p)) (tang t z p) := by
  unfold pot evalOne
  tangent_deriv (along := tang) (disch := first | assumption | cov_cd)
  tensor_linear

def curv (A : Conn) (z : V 4 → V 4) (p : V 4) (s t : Dir) : Mat 6 6 :=
  evalTwo (F A (z p)) (tang s z p) (tang t z p)

lemma tang_curl (ha : DifferentiableAt ℝ A (z p)) (hz : ContDiffAt ℝ 2 z p)
    (s t : Dir) :
    tang s (pot A z t) p - tang t (pot A z s) p +
      pot A z s p * pot A z t p - pot A z t p * pot A z s p =
      (br p s t • pot A z t p - br p t s • pot A z s p) + curv A z p s t := by
  rw [tang_pot ha hz, tang_pot ha hz, fderiv_apply_eq_sum_pd, fderiv_apply_eq_sum_pd]
  tensor_linear unfolding [pot, evalOne, curv, evalTwo, F] [tang_comm hz s t]

lemma cov_comm (ha : ContDiffAt ℝ ∞ A (z p)) (hz : ContDiffAt ℝ ∞ z p)
    (hf : ContDiffAt ℝ ∞ f p) (s t : Dir) :
    cov A z s (cov A z t f) p - cov A z t (cov A z s f) p =
      (br p s t • cov A z t f p - br p t s • cov A z s f p) +
      curv A z p s t *ᵥ f p := by
  unfold cov
  tangent_deriv (along := tang) (disch := cov_cd)
  tensor_linear [tang_comm (hf.of_le (by decide)) s t,
    tang_curl (ha.differentiableAt (by decide)) (hz.of_le (by decide)) s t]

lemma curv_skew (ha : Regular A ∞ (z p)) (s t : Dir) :
    skew (curv A z p s t) := by
  unfold curv evalTwo
  apply skew_sum
  intro i _
  apply skew_sum
  intro j _
  exact ((ha.of_le (by decide)).skew_F i j).smul _

lemma cov_pull {I : V 4 → V 6} (hi : DifferentiableAt ℝ I (z p))
    (hz : DifferentiableAt ℝ z p) (t : Dir) :
    cov A z t (fun y => I (z y)) p = evalOne (D A I (z p)) (tang t z p) := by
  unfold cov
  tangent_deriv (along := tang) (disch := assumption)
  rw [fderiv_apply_eq_sum_pd]
  tensor_linear unfolding [pot, evalOne, D]

/-- The row equations in terms of `cov`. -/
structure Table (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (σ : News) (p : V 4) : Prop where
  lξ : cov A z time T.ξ p = T.L p
  lL : cov A z time T.L p = 0
  lE : ∀ i, cov A z time (T.E i) p = 0
  lY : cov A z time T.Y p = -((2⁻¹ : ℝ) • T.L p)
  lN : cov A z time T.N p = -(T.Y p) + (2⁻¹ : ℝ) • T.ξ p
  eξ : ∀ i, cov A z (ang i) T.ξ p = T.E i p
  eL : ∀ i, cov A z (ang i) T.L p = 0
  eE : ∀ i j, cov A z (ang i) (T.E j) p =
    -(sp p j • T.E i p) - σ p i j • T.L p - q p i j • T.Y p -
    screenP σ p i j • T.ξ p
  eY : ∀ i, cov A z (ang i) T.Y p =
    (∑ j, screenP σ p i j • T.E j p) + divT σ p i • T.L p
  eN : ∀ i, cov A z (ang i) T.N p =
    (∑ j, σ p i j • T.E j p) - divT σ p i • T.ξ p

lemma table (ht : ConfigAt T A z w v σ p) : Table T A z σ p :=
  let r := ht.rows
  ⟨r.lξ,r.lL,r.lE,r.lY,r.lN,r.eξ,r.eL,r.eE,r.eY,r.eN⟩

lemma Table.toRows (r : Table T A z σ p) : RowsAt T (alongL A z p) (alongE A z p) σ p :=
  ⟨r.lξ,r.lL,r.lE,r.lY,r.lN,r.eξ,r.eL,r.eE,r.eY,r.eN⟩

/-! ## Intertwining -/

variable {H : V 4 → Mat 6 6}

lemma intertwine_iff :
    IntertwinesAt A z B z' H p ↔
      ∀ t, tang t H p + pot B z' t p * H p = H p * pot A z t p := by
  constructor
  · rintro h (_|i)
    · exact h.l
    · exact h.angular i
  · exact fun h => ⟨h time, fun i => h (ang i)⟩

lemma intertwine_test (hp : p ∈ cyl)
    (hd : DifferentiableAt ℝ H p) (he : (fun y => H y *ᵥ f y) =ᶠ[𝓝[cyl] p] g)
    (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g p) (t : Dir) :
    (tang t H p + pot B z' t p * H p) *ᵥ f p = (H p * pot A z t p) *ᵥ f p ↔
      H p *ᵥ cov A z t f p = cov B z' t g p := by
  have d : DifferentiableAt ℝ (fun y => H y *ᵥ f y) p := hd.matrix_mulVec df
  rw [← cov_congr hp he d dg]
  unfold cov
  tangent_deriv (along := tang) (disch := assumption)
  constructor <;> intro h <;> tensor_linear [h => [2]]

lemma map_intertwines (hp : p ∈ cyl)
    (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
    (hu : ∀ᶠ y in 𝓝[cyl] p, ConfigAt U B z' w' v' σ y) :
    IntertwinesAt A z B z' (T.map U) p := by
  have hm : ∀ᶠ y in 𝓝[cyl] p, FrameMapAt T U (T.map U y) y := by
    filter_upwards [ht,hu] with y h g using frame_map_at h.basis g.basis
  replace ht := ht.self_of_nhdsWithin hp
  replace hu := hu.self_of_nhdsWithin hp
  have m := hm.self_of_nhdsWithin hp
  have d := (cd_map ht.smooth hu.smooth).differentiableAt (by decide)
  have r := table ht
  have s := table hu
  cases ht.smooth
  cases hu.smooth
  rw [intertwine_iff]
  intro t
  apply matrix_ext ht.basis
  · rw [intertwine_test hp d (g := U.ξ) (hm.mono (fun _ h => h.ξ)) (by cov_cd) (by cov_cd)]
    cases t
    · rw [r.lξ,s.lξ,m.L]
    · rw [r.eξ,s.eξ,m.E]
  · rw [intertwine_test hp d (g := U.L) (hm.mono (fun _ h => h.L)) (by cov_cd) (by cov_cd)]
    cases t
    · rw [r.lL,s.lL,Matrix.mulVec_zero]
    · rw [r.eL,s.eL,Matrix.mulVec_zero]
  · intro i
    rw [intertwine_test hp d (g := U.E i) (hm.mono (fun _ h => h.E i)) (by cov_cd) (by cov_cd)]
    cases t
    · rw [r.lE,s.lE,Matrix.mulVec_zero]
    · tensor_linear [r.eE,s.eE,m.E,m.L,m.Y,m.ξ]
  · rw [intertwine_test hp d (g := U.Y) (hm.mono (fun _ h => h.Y)) (by cov_cd) (by cov_cd)]
    cases t
    · tensor_linear [r.lY,s.lY,m.L]
    · tensor_linear [r.eY,s.eY,m.E,m.L]
  · rw [intertwine_test hp d (g := U.N) (hm.mono (fun _ h => h.N)) (by cov_cd) (by cov_cd)]
    cases t
    · tensor_linear [r.lN,s.lN,m.Y,m.ξ]
    · tensor_linear [r.eN,s.eN,m.E,m.ξ]

structure Comparison (T U : SkyFrame) (A B : Conn) (z z' : V 4 → V 4)
    (H : V 4 → Mat 6 6) (σ : News) (p : V 4) : Prop where
  bt : BasisAt T p
  bu : BasisAt U p
  st : SmoothAt T p
  su : SmoothAt U p
  rt : Table T A z σ p
  ru : Table U B z' σ p
  ortho : IsOrtho (H p)
  line : ∃ r : ℝ, 0 < r ∧ H p *ᵥ T.ξ p = r • U.ξ p
  diff : DifferentiableAt ℝ H p
  inter : IntertwinesAt A z B z' H p

namespace Comparison

variable (c : Comparison T U A B z z' H σ p)
include c

lemma test (he : (fun y => H y *ᵥ f y) =ᶠ[𝓝[cyl] p] g)
    (df : DifferentiableAt ℝ f p) (dg : DifferentiableAt ℝ g p) (t : Dir) :
    H p *ᵥ cov A z t f p = cov B z' t g p :=
  (intertwine_test c.bt.mem c.diff he df dg t).mp (by rw [intertwine_iff.mp c.inter])

lemma line_pair :
    0 < pair (H p *ᵥ T.ξ p) (U.Y p) ∧
    H p *ᵥ T.ξ p = pair (H p *ᵥ T.ξ p) (U.Y p) • U.ξ p := by
  obtain ⟨r, hr, e⟩ := c.line
  rw [e, pair_smul_left, c.bu.ξY, mul_one]
  exact ⟨hr,rfl⟩

end Comparison

section

variable (h : Around p (Comparison T U A B z z' H σ))
include h

lemma match_ξ : H p *ᵥ T.ξ p = U.ξ p := by
  let r := fun y => pair (H y *ᵥ T.ξ y) (U.Y y)
  have c := h.here
  cases c.st
  cases c.su
  have dr : DifferentiableAt ℝ r p :=
    (differentiableAt_const tau).bil (c.diff.matrix_mulVec (by cov_cd)) (by cov_cd)
  have el : (fun y => H y *ᵥ T.ξ y) =ᶠ[𝓝[cyl] p] fun y => r y • U.ξ y :=
    h.ev.mono fun _ d => d.line_pair.2
  have eq (i j : Fin 3) : r p ^ 2 * q p i j = q p i j := by
    have eE (i : Fin 3) : H p *ᵥ T.E i p =
        tang (ang i) r p • U.ξ p + r p • U.E i p := by
      rw [← c.rt.eξ, c.test el (by cov_cd) (dr.smul (by cov_cd)), cov_smul dr (by cov_cd),
        c.ru.eξ]
    have he := c.ortho.pair_map (T.E i p) (T.E j p)
    rw [eE,eE,c.bt.EE] at he
    rw (occs := .pos [2]) [← he]
    frame_linear c.bu
  have sq : r p ^ 2 = 1 := by
    have e : r p ^ 2 * ∑ i, q p i i = ∑ i, q p i i := by tensor_linear [eq]
    rw [q_trace h.hp] at e
    tensor_linear [e]
  have pr : 0 < r p := c.line_pair.1
  simpa only [(show r p = 1 by nlinarith), one_smul] using el.self_of_nhdsWithin h.hp

lemma match_LE : H p *ᵥ T.L p = U.L p ∧ ∀ i, H p *ᵥ T.E i p = U.E i p := by
  have c := h.here
  cases c.st
  cases c.su
  have el : (fun y => H y *ᵥ T.ξ y) =ᶠ[𝓝[cyl] p] U.ξ :=
    h.near.mono fun _ hy => match_ξ hy
  have ht := c.test el (by cov_cd) (by cov_cd)
  constructor
  · rw [← c.rt.lξ, ht, c.ru.lξ]
  · intro; rw [← c.rt.eξ, ht, c.ru.eξ]

omit h in
lemma q_cancel {E : Type*} [AddCommGroup E] [Module ℝ E] {x y : E}
    (hp : p ∈ cyl) (he : ∀ i j, q p i j • x = q p i j • y) : x = y := by
  apply smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  rw [← q_trace hp, Finset.sum_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => he ..

lemma match_Y : H p *ᵥ T.Y p = U.Y p := by
  have c := h.here
  cases c.st
  cases c.su
  apply q_cancel h.hp
  intro i j
  have el : (fun y => H y *ᵥ T.E j y) =ᶠ[𝓝[cyl] p] U.E j :=
    h.near.mono fun _ hy => (match_LE hy).2 j
  have ht := c.test el (by cov_cd) (by cov_cd) (ang i)
  rw [c.rt.eE,c.ru.eE] at ht
  tensor_linear [ht => [2], (match_LE h).1, (match_LE h).2, match_ξ h]

omit h in
lemma N_unique (ht : BasisAt U p) {n : V 6}
    (hξ : pair (U.ξ p) n = 0) (hL : pair (U.L p) n = 1)
    (hE : ∀ i, pair (U.E i p) n = 0)
    (hY : pair (U.Y p) n = 0) (hN : pair n n = 0) : n = U.N p := by
  have he : pair (U.N p) n • U.L p + U.N p = n := by
    simpa [hξ,hL,hE,hY] using basis_expand ht n
  have hz : pair (U.N p) n = 0 := by
    have e : pair (pair (U.N p) n • U.L p + U.N p) n = 0 := by rw [he,hN]
    rw [pair_add_left,pair_smul_left,hL] at e
    tensor_linear [e]
  simpa [hz] using he.symm

lemma match_frame : FrameMapAt T U (H p) p := by
  obtain ⟨hl,he⟩ := match_LE h
  refine ⟨match_ξ h, hl, he, match_Y h, ?_⟩
  have c := h.here
  have ho := c.ortho.pair_map
  apply N_unique c.bu
  · rw [← match_ξ h, ho, c.bt.ξN]
  · rw [← hl, ho, c.bt.LN]
  · intro; rw [← he, ho, Cartan.pair_comm, c.bt.NE]
  · rw [← match_Y h, ho, c.bt.YN]
  · rw [ho,c.bt.NN]

end

lemma map_unique (hp : p ∈ cyl)
    (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
    (hu : ∀ᶠ y in 𝓝[cyl] p, ConfigAt U B z' w' v' σ y)
    (hh : ∀ᶠ y in 𝓝[cyl] p, IsGauge (H y) ∧ 0 < factor (H y) ∧
      DifferentiableAt ℝ H y ∧ IntertwinesAt A z B z' H y) :
    H p = T.map U p := by
  suffices h : Around p (Comparison T U A B z z' H σ) from
    eq_frame_map h.here.bt (match_frame h)
  refine ⟨hp, ?_⟩
  filter_upwards [ht,hu,hh] with y t u h
  obtain ⟨hg,hf,hd,hi⟩ := h
  refine ⟨t.basis,u.basis,t.smooth,u.smooth,table t,table u,hg.ortho,?_,hd,hi⟩
  have ht' := t.adapted.positive
  have hu' := u.adapted.positive
  refine ⟨w y * (factor (H y))⁻¹ / w' y, by positivity, ?_⟩
  rw [t.adapted.ξ, u.adapted.ξ, Matrix.mulVec_smul, hg.map_X, smul_smul, smul_smul,
    div_mul_cancel₀ _ hu'.ne']

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof
