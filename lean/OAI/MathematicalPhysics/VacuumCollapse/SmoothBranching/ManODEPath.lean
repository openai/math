module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsNem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Smooth dependence for ODEs in Banach spaces

Reparameterize a solution affinely onto `I`, writing its equation as
a zero of `pathResidual` in the space of continuous paths. The operator
is as smooth as the ODE (by Nemytskii), and the partial derivative
in the path variable is invertible (a Volterra operator). Thus the path
is determined smoothly.

This also works for compact-open convergence of vector fields and flows,
indeed with hypotheses localized along a single trajectory of the limiting
ODE; see `Evolution.Good.tendsCAt_flowPath` and `tendsCAt_flowMap`.

On `C(I,E)`, `I` the unit interval:

* `pathPrimitive` is integration, as a CLM.
* `pathVolterra` is the corresponding Volterra operator γ ↦ γ − ∫ A γ,
  with invertibility and an estimate (by linear ODEs).
* `P.flowPath` is the flow rescaled affinely to this interval;
  we characterize it by rescaled ODE + initial condition.

We also deduce the variational equation at C¹ regularity.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section

open Set
open scoped unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {γ δ : C(I, E)} {γ' : I → E}

/-! ## Differentiating and integrating -/

def pathProj : ℝ → I := projIcc 0 1 zero_le_one

lemma pathProj_coe (u : I) : pathProj u = u := by
  exact projIcc_of_mem _ u.2

/-- A path has a given derivative (within `I`). -/
def PathDeriv (γ : C(I, E)) (γ' : I → E) : Prop :=
  ∀ u : I, HasDerivWithinAt (γ ∘ pathProj) (γ' u) I u

lemma pathDeriv_mk {g : ℝ → E}
    (hd : ∀ u : I, HasDerivWithinAt g (γ' u) I u)
    (he : ∀ u : I, γ u = g u) :
    PathDeriv γ γ' := by
  intro u
  refine (hd u).congr_of_mem ?_ u.2
  rintro t ht
  exact (congrArg γ (pathProj_coe ⟨t, ht⟩)).trans (he _)

lemma pathDeriv_const (x : E) :
    PathDeriv (.const I x) (fun _ => 0) :=
  fun _ => hasDerivWithinAt_const ..

lemma PathDeriv.const_add (hd : PathDeriv γ γ') (x : E) :
    PathDeriv (.const I x + γ) γ' :=
  fun u => (hd u).const_add x

lemma PathDeriv.hasDerivWithinAt (hd : PathDeriv γ γ') (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (γ ∘ pathProj) (γ' (pathProj t)) I t := by
  rw [show pathProj t = _ from pathProj_coe ⟨t, ht⟩]
  exact hd _

lemma PathDeriv.unique (hd : PathDeriv γ γ') (hd' : PathDeriv δ γ') (h : γ 0 = δ 0) :
    γ = δ := by
  have e : EqOn (γ ∘ pathProj) (δ ∘ pathProj) I := by
    refine unique_linear_ode (A := fun _ => 0) (b := γ' ∘ pathProj)
      isPreconnected_Icc continuousOn_const (fun t ht => ?_) (fun t ht => ?_)
      unitInterval.zero_mem ?_
    · rw [zero_apply, zero_add]
      exact hd.hasDerivWithinAt t ht
    · rw [zero_apply, zero_add]
      exact hd'.hasDerivWithinAt t ht
    · simpa only [Function.comp_apply, show pathProj 0 = 0 from pathProj_coe 0]
  ext u
  simpa only [Function.comp_apply, pathProj_coe] using e u.2

section
variable [CompleteSpace E]

def pathPrimitiveAux : C(I, E) →ₗ[ℝ] C(I, E) where
  toFun γ := ⟨fun u => ∫ t in (0:ℝ)..u, γ (pathProj t), by
    have hc : Continuous (γ ∘ pathProj) := γ.continuous.comp continuous_projIcc
    exact (continuous_iff_continuousAt.mpr (fun t =>
      (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt)).comp continuous_subtype_val⟩
  map_add' γ δ := ContinuousMap.ext fun u =>
    intervalIntegral.integral_add (f := γ ∘ pathProj) (g := δ ∘ pathProj)
      ((γ.continuous.comp continuous_projIcc).intervalIntegrable ..)
      ((δ.continuous.comp continuous_projIcc).intervalIntegrable ..)
  map_smul' c γ := ContinuousMap.ext fun u =>
    intervalIntegral.integral_smul c (γ ∘ pathProj)

lemma pathPrimitiveAux_le (γ : C(I, E)) : ‖pathPrimitiveAux γ‖ ≤ 1 * ‖γ‖ := by
  rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
  intro u
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := γ ∘ pathProj) (fun t _ => γ.norm_coe_le_norm _)).trans ?_
  rw [sub_zero, abs_of_nonneg u.2.1]
  exact mul_le_of_le_one_right (norm_nonneg _) u.2.2

/-- Indefinite integral from zero on `C(I,E)`. -/
def pathPrimitive : C(I, E) →L[ℝ] C(I, E) :=
  pathPrimitiveAux.mkContinuous 1 pathPrimitiveAux_le

lemma norm_pathPrimitive_le : ‖(pathPrimitive : C(I, E) →L[ℝ] C(I, E))‖ ≤ 1 := by
  unfold pathPrimitive
  exact (pathPrimitiveAux (E := E)).mkContinuous_norm_le zero_le_one pathPrimitiveAux_le

lemma pathPrimitive_apply (γ : C(I, E)) (u : I) :
    pathPrimitive γ u = ∫ t in (0:ℝ)..u, γ (pathProj t) :=
  rfl

lemma pathPrimitive_zero (γ : C(I, E)) : pathPrimitive γ 0 = 0 :=
  (pathPrimitive_apply ..).trans intervalIntegral.integral_same

lemma pathDeriv_pathPrimitive (γ : C(I, E)) :
    PathDeriv (pathPrimitive γ) γ := by
  have hc : Continuous (γ ∘ pathProj) := γ.continuous.comp continuous_projIcc
  refine pathDeriv_mk (g := fun u => ∫ t in 0..u, γ (pathProj t)) ?_ (pathPrimitive_apply γ)
  intro u
  simpa only [Function.comp_apply, pathProj_coe] using
    ((hc.integral_hasStrictDerivAt 0 (u:ℝ)).hasDerivAt.hasDerivWithinAt (s := I))

lemma eq_pathPrimitive_iff {x : E} :
    γ = .const I x + pathPrimitive δ ↔ PathDeriv γ δ ∧ γ 0 = x := by
  have hd := (pathDeriv_pathPrimitive δ).const_add x
  have he : (.const I x + pathPrimitive δ) 0 = x :=
    (congrArg (x + ·) (pathPrimitive_zero δ)).trans (add_zero x)
  exact ⟨fun h => h.symm ▸ And.intro hd he,
    fun h => h.1.unique hd (h.2.trans he.symm)⟩

/-! ## Volterra operator -/

def pathVolterra (L : C(I, E) →L[ℝ] C(I, E)) : C(I, E) →L[ℝ] C(I, E) :=
  .id ℝ _ - pathPrimitive.comp L

variable {L : C(I, E) →L[ℝ] C(I, E)}

lemma surjective_pathVolterra {A : I → E →L[ℝ] E} (hA : Continuous A)
    (hL : ∀ γ u, L γ u = A u (γ u)) : Function.Surjective (pathVolterra L) := by
  intro γ
  -- Solve g' = A g + A γ on I with zero datum.
  have hc : Continuous (A ∘ pathProj) := hA.comp continuous_projIcc
  have hc' : Continuous ((L γ) ∘ pathProj) := (L γ).continuous.comp continuous_projIcc
  obtain ⟨g, hg0, hg⟩ := exists_linear_ode («I» := unitInterval)
    isPreconnected_Icc hc.continuousOn hc'.continuousOn unitInterval.zero_mem 0
  have cg : ContinuousOn g I := fun u hu => (hg u hu).continuousWithinAt
  let δ : C(I, E) := ⟨_, continuousOn_iff_continuous_domRestrict.mp cg⟩
  have hd : PathDeriv δ (L (δ + γ)) := by
    refine pathDeriv_mk (g := g) (fun u => ?_) (fun _ => rfl)
    rw [hL, ContinuousMap.add_apply, map_add, ← hL γ]
    change HasDerivWithinAt g (A u (g u) + _) _ _
    simpa only [Function.comp_apply, pathProj_coe] using hg u u.2
  have e : δ = pathPrimitive (L (δ + γ)) :=
    hd.unique (pathDeriv_pathPrimitive _) (hg0.trans (pathPrimitive_zero _).symm)
  exact ⟨δ + γ, sub_eq_iff_eq_add'.mpr (congrArg (· + γ) e)⟩

end

variable {K ε d : ℝ}

lemma PathDeriv.norm_le_gronwall (hd : PathDeriv γ γ') (hd' : ‖γ 0‖ ≤ d)
    (hK : 0 ≤ K) (hε : 0 ≤ ε) (hb : ∀ u, ‖γ' u‖ ≤ K * ‖γ u‖ + ε) :
    ‖γ‖ ≤ gronwallBound d K ε 1 := by
  have hd0 := (norm_nonneg _).trans hd'
  have hm := gronwallBound_mono hd0 hε hK
  have h0 : ‖(γ ∘ pathProj) 0‖ ≤ d := by
    rwa [Function.comp_apply, show pathProj 0 = 0 from pathProj_coe 0]
  refine (γ.norm_le ((hd0.trans_eq (gronwallBound_x0 d K ε).symm).trans
    (hm zero_le_one))).mpr ?_
  intro u
  have h := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := γ ∘ pathProj) (f' := γ' ∘ pathProj)
    (fun t ht => (hd.hasDerivWithinAt t ht).continuousWithinAt)
    (fun t ht => (hd.hasDerivWithinAt t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    h0 (fun _ _ => hb _) u u.2
  rw [Function.comp_apply, pathProj_coe, sub_zero] at h
  exact h.trans (hm u.2.2)

private lemma gronwall_one (d K : ℝ) :
    gronwallBound 0 K (K * d) 1 + d = Real.exp K * d := by
  by_cases h : K = 0
  · simp [h, gronwallBound_K0]
  simp only [gronwallBound_of_K_ne_0 h, mul_one, mul_div_cancel_left₀ _ h]
  ring

section
variable [CompleteSpace E]

lemma norm_le_pathVolterra {L : C(I, E) →L[ℝ] C(I, E)}
    (hK : 0 ≤ K) (hL : ∀ γ u, ‖L γ u‖ ≤ K * ‖γ u‖) (γ : C(I, E)) :
    ‖γ‖ ≤ Real.exp K * ‖pathVolterra L γ‖ := by
  let w := pathPrimitive (L γ)
  let δ := pathVolterra L γ
  have e : γ = w + δ := (add_sub_cancel w γ).symm
  change ‖γ‖ ≤ Real.exp K * ‖δ‖
  rw [e, ← gronwall_one]
  refine (norm_add_le ..).trans (add_le_add_left ?_ _)
  refine (pathDeriv_pathPrimitive (L γ)).norm_le_gronwall
    (by rw [pathPrimitive_zero, norm_zero]) hK (mul_nonneg hK (norm_nonneg _)) ?_
  intro u
  rw [← mul_add]
  refine (hL γ u).trans (mul_le_mul_of_nonneg_left ?_ hK)
  calc
    ‖γ u‖ = ‖w u + δ u‖ := by rw [e]; rfl
    _ ≤ _ := (norm_add_le ..).trans (add_le_add_right (δ.norm_coe_le_norm u) _)

private lemma inv_of_lower_bound (L : E →L[ℝ] E) {R : ℝ} (hR : 0 ≤ R)
    (hs : Function.Surjective L) (hb : ∀ x, ‖x‖ ≤ R * ‖L x‖) :
    L.IsInvertible ∧ ‖L.inverse‖ ≤ R := by
  have hi : Function.Injective L := by
    intro x y he
    have h := hb (x - y)
    rwa [map_sub, he, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
  have h : L.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr hs), rfl⟩
  refine ⟨h, L.inverse.opNorm_le_bound hR (fun x => ?_)⟩
  simpa only [h.self_apply_inverse] using hb (L.inverse x)

lemma pathVolterra_inverse {L : C(I, E) →L[ℝ] C(I, E)} {A : I → E →L[ℝ] E}
    (hA : Continuous A) (hL : ∀ γ u, L γ u = A u (γ u)) (hK : ∀ u, ‖A u‖ ≤ K) :
    (pathVolterra L).IsInvertible ∧ ‖(pathVolterra L).inverse‖ ≤ Real.exp K :=
  inv_of_lower_bound (pathVolterra L) (Real.exp_nonneg _) (surjective_pathVolterra hA hL)
    (norm_le_pathVolterra ((norm_nonneg _).trans (hK 0)) (fun γ u => by
      rw [hL]
      exact (A u).le_of_opNorm_le (hK u) _))
end

/-! ## Affine time rescaling -/

variable {s t : ℝ}

def pathTime (s t : ℝ) : C(I, ℝ) where
  toFun u := s + u * (t - s)
  continuous_toFun := continuous_const.add (continuous_subtype_val.mul continuous_const)

lemma pathTime_apply (u : I) : pathTime s t u = s + u * (t - s) := rfl

lemma pathTime_zero (s t : ℝ) : pathTime s t 0 = s := by simp [pathTime_apply]
lemma pathTime_one (s t : ℝ) : pathTime s t 1 = t := by simp [pathTime_apply]

lemma range_pathTime (s t : ℝ) : range (pathTime s t) = uIcc s t := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact Subset.antisymm
    (by rintro _ ⟨u, rfl⟩; exact ⟨_, u.2, rfl⟩)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩)

lemma pathTime_mem (s t : ℝ) (u : I) : pathTime s t u ∈ uIcc s t := by
  rw [← range_pathTime]
  exact mem_range_self u

lemma pathDeriv_rescale {g g' : ℝ → E}
    (hd : ∀ u ∈ uIcc s t, HasDerivWithinAt g (g' u) (uIcc s t) u)
    (he : ∀ u, γ u = g (pathTime s t u)) :
    PathDeriv γ (fun u => (t - s) • g' (pathTime s t u)) := by
  let f (u : ℝ) := s + u * (t - s)
  have hm : MapsTo f I (uIcc s t) := fun u hu => pathTime_mem s t ⟨u, hu⟩
  refine pathDeriv_mk (g := g ∘ f) (fun u => ?_) he
  have hf : HasDerivAt f (t - s) u := by
    simpa only [one_mul] using
      (((hasDerivAt_id' (u:ℝ)).mul_const (t - s)).const_add s)
  exact (hd _ (hm u.2)).scomp _ hf.hasDerivWithinAt hm

lemma PathDeriv.unscale (hne : s ≠ t)
    (hd : PathDeriv γ (fun u => (t - s) • γ' u)) :
    ∃ g : ℝ → E, (∀ u, g (pathTime s t u) = γ u) ∧
      ∀ u, HasDerivWithinAt g (γ' u) (uIcc s t) (pathTime s t u) := by
  let f (u : ℝ) := (u - s) / (t - s)
  have hn := sub_ne_zero.mpr hne.symm
  have he (u : I) : f (pathTime s t u) = u := by
    simp only [pathTime_apply, f, add_sub_cancel_left, mul_div_cancel_right₀ _ hn]
  have hm : MapsTo f (uIcc s t) I := by
    rw [← range_pathTime]
    rintro _ ⟨u, rfl⟩
    rw [he]
    exact u.2
  refine ⟨(γ ∘ pathProj) ∘ f, fun u => ?_, fun u => ?_⟩
  · simp only [Function.comp_apply, he, pathProj_coe]
  · have hf : HasDerivAt f (1 / (t - s)) (pathTime s t u) :=
      ((hasDerivAt_id' _).sub_const s).div_const _
    have hd' : HasDerivWithinAt (γ ∘ pathProj) ((t - s) • γ' u) I (f (pathTime s t u)) := by
      rw [he]; exact hd u
    have h := hd'.scomp _ hf.hasDerivWithinAt hm
    rwa [smul_smul, div_mul_cancel₀ _ hn, one_smul] at h

/-! ## The flow path -/

namespace Evolution

section
variable {X : Type*} [TopologicalSpace X]

/-- Path from `s` to `t`, rescaled to the unit interval. -/
def flowPath (P : Evolution X) (p : ℝ × X × ℝ) : C(I, X) :=
  .mkD (P.flow p.1 p.2.1 ∘ pathTime p.1 p.2.2) (.const I p.2.1)

variable {P : Evolution X} (h : P.Good) {x : X}
include h

lemma Good.flowPath_apply (hl : P.Lives s x t) (u : I) :
    P.flowPath (s, x, t) u = P.flow s x (pathTime s t u) := by
  have hc : Continuous (P.flow s x ∘ pathTime s t) :=
    (h.continuousOn (h.sol_segment hl)).comp_continuous (pathTime s t).continuous
      (pathTime_mem s t)
  exact ContinuousMap.mkD_apply_of_continuous hc

lemma Good.flowPath_zero (hl : P.Lives s x t) :
    P.flowPath (s, x, t) 0 = x := by
  rw [h.flowPath_apply hl, pathTime_zero, flow_self]

lemma Good.flowPath_one (hl : P.Lives s x t) :
    P.flowPath (s, x, t) 1 = P.flow s x t := by
  rw [h.flowPath_apply hl, pathTime_one]

lemma Good.flowPath_mem (hl : P.Lives s x t) (u : I) :
    (pathTime s t u, P.flowPath (s, x, t) u) ∈ P.domain := by
  rw [h.flowPath_apply hl]
  exact h.maps (h.sol_segment hl) (pathTime_mem ..)

end

namespace Good

variable {D : Set (ℝ × E)} {v : ℝ × E → E} (h : (ode D v).Good) {x : E}
include h

lemma pathDeriv (hl : (ode D v).Lives s x t) :
    PathDeriv ((ode D v).flowPath (s, x, t))
      (fun u => (t - s) • v (pathTime s t u, (ode D v).flowPath (s, x, t) u)) := by
  simp only [h.flowPath_apply hl]
  exact pathDeriv_rescale (g' := fun u => v (u, (ode D v).flow s x u))
    (fun u hu => (h.sol_segment hl u hu).2) (h.flowPath_apply hl)

lemma flowPath_eq (hd : PathDeriv γ (fun u => (t - s) • v (pathTime s t u, γ u)))
    (hm : ∀ u, (pathTime s t u, γ u) ∈ D) (hx : γ 0 = x) :
    (ode D v).Lives s x t ∧ (ode D v).flowPath (s, x, t) = γ := by
  rcases eq_or_ne s t with rfl | hn
  · have h0 := hm 0
    rw [pathTime_zero, hx] at h0
    have hl := h.lives_refl h0
    have hd' := h.pathDeriv hl
    simp only [sub_self, zero_smul] at hd hd'
    exact ⟨hl, hd'.unique hd ((h.flowPath_zero hl).trans hx.symm)⟩
  obtain ⟨g, he, hg⟩ := hd.unscale hn
  have hsol : (ode D v).Sol g (uIcc s t) := by
    intro u hu
    rw [← range_pathTime] at hu
    obtain ⟨u, rfl⟩ := hu
    rw [he]
    exact ⟨hm u, hg u⟩
  have hs : g s = x := by simpa only [pathTime_zero, hx] using he 0
  rw [← hs]
  have hl : (ode D v).Lives s (g s) t := ⟨g, hsol, rfl⟩
  refine ⟨hl, ContinuousMap.ext fun u => ?_⟩
  rw [h.flowPath_apply hl, ← he]
  exact h.eq_of_sol isPreconnected_uIcc hsol left_mem_uIcc (pathTime_mem ..)

end Good

end Evolution

end

open Extensions

open Set _root_.Filter Topology
open scoped unitInterval ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Cₚ" => C(I, E)
local notation "Cₜ" => C(I, ℝ)
local notation "Cₛ" => C(I, ℝ × E)
local notation "Bₚ" => ℝ × E × ℝ

/-! ## Path operators -/

def pathTimeL : ℝ × ℝ →L[ℝ] Cₜ where
  toFun p := pathTime p.1 p.2
  map_add' _ _ := by
    ext
    simp only [ContinuousMap.add_apply, pathTime_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' _ _ := by
    ext
    simp [pathTime_apply]
    ring
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.fst.add
      ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_fst.snd.sub continuous_fst.fst)))

/-- Graph the path against affine time. -/
def pathTrack : Bₚ × Cₚ →L[ℝ] Cₛ where
  toFun p := pathProdL (pathTimeL (p.1.1, p.1.2.2), p.2)
  map_add' p q := by
    change pathProdL (pathTimeL ((p.1.1, p.1.2.2) + (q.1.1, q.1.2.2)), p.2 + q.2) = _
    rw [map_add]
    rfl
  map_smul' c p := by
    change pathProdL (pathTimeL (c • (p.1.1, p.1.2.2)), c • p.2) = _
    rw [map_smul]
    rfl
  cont := pathProdL.continuous.comp
    ((pathTimeL.continuous.comp
      (continuous_fst.fst.prodMk continuous_fst.snd.snd)).prodMk continuous_snd)

lemma pathTrack_apply (p : Bₚ × Cₚ) (u : I) :
    pathTrack p u = (pathTime p.1.1 p.1.2.2 u, p.2 u) :=
  rfl

lemma pathTrack_zero_left (γ : Cₚ) (u : I) :
    pathTrack ((0 : Bₚ), γ) u = (0, γ u) := by
  simp [pathTrack_apply, pathTime_apply]

variable [CompleteSpace E]

/-- Residual of the integral equation for the path. -/
def pathResidual (v : ℝ × E → E) (p : Bₚ × Cₚ) : Cₚ :=
  p.2 - pathPrimitive ((p.1.2.2 - p.1.1) • nem v (pathTrack p)) - pathConstL I p.1.2.1

attribute [local irreducible] pathTrack pathPrimitive

variable {D : Set (ℝ × E)} {v : ℝ × E → E} {s t : ℝ} {x : E} {γ : C(I, E)}
  {k : ℕ∞ω} {ι : Type*} {l : Filter ι} {w : ι → ℝ × E → E}

lemma pathResidual_eq_zero
    (hv : ∀ u, ContinuousAt v (pathTrack ((s, x, t), γ) u)) :
    pathResidual v ((s, x, t), γ) = 0 ↔
      PathDeriv γ (fun u => (t - s) • v (pathTime s t u, γ u)) ∧ γ 0 = x := by
  rw [pathResidual, sub_eq_zero, sub_eq_iff_eq_add]
  have he : ⇑((t - s) • nem v (pathTrack ((s, x, t), γ))) =
      (fun u => (t - s) • v (pathTime s t u, γ u)) := by
    funext u
    rw [ContinuousMap.smul_apply, nem_apply_of_continuousAt hv, pathTrack_apply]
  rw [← he]
  exact eq_pathPrimitive_iff

lemma tendsCAt_pathResidual {p : Bₚ × Cₚ}
    (hk : k ≠ ω) (hv : ∀ u, TendsCAt k l w v (pathTrack p u)) :
    TendsCAt k l (fun i => pathResidual (w i)) (pathResidual v) p := by
  have i := tendsCAt_id (n := k) (l := l) (x := p)
  have hn := (i.clm pathTrack).andThen (TendsCAt.nem hv hk)
  have hr := (((i.fst.snd.snd.sub i.fst.fst).smul hn).clm pathPrimitive)
  exact (i.snd.sub hr).sub (i.fst.snd.fst.clm (pathConstL I))

/-! ## Linearization and inverse -/

/-- Partial derivative at fixed time. -/
def odeDx (v : ℝ × E → E) (p : ℝ × E) :=
  fderiv ℝ (fun y => v (p.1, y)) p.2

omit [CompleteSpace E] in
lemma continuousAt_odeDx {p : ℝ × E} (hv : ContDiffAt ℝ 1 v p) :
    ContinuousAt (odeDx v) p :=
  ((hv.tendsCAt (l := pure ())).fderiv2 (m := 0) (by simp)).contDiffAt.continuousAt

lemma pathResidual_fderiv {p : Bₚ}
    (hv : ∀ u, ContDiffAt ℝ 1 v (pathTrack (p, γ) u)) :
    ∃ L, fderiv ℝ (fun δ => pathResidual v (p, δ)) γ = pathVolterra L ∧
      ∀ δ u, L δ u = (p.2.2 - p.1) • odeDx v (pathTrack (p, γ) u) (δ u) := by
  have ht := (pathTrack (E := E)).hasFDerivAt.comp γ (hasFDerivAt_prodMk_right p γ)
  have hn := ((hasFDerivAt_nem hv).comp γ ht).const_smul (p.2.2 - p.1)
  have hd := ((hasFDerivAt_id γ).sub
    ((pathPrimitive (E := E)).hasFDerivAt.comp γ hn)).sub_const (pathConstL I p.2.1)
  let D := nemCLM (nem (fderiv ℝ v) (pathTrack (p, γ)))
  refine ⟨(p.2.2 - p.1) • D.comp (pathTrack.comp (.inr ℝ _ _)), hd.fderiv, ?_⟩
  have hc (u : I) : ContinuousAt (fderiv ℝ v) (pathTrack (p, γ) u) :=
    ((hv u).fderiv_right (m := 0) (by simp)).continuousAt
  intro δ u
  change (p.2.2 - p.1) • nemCLM (nem (fderiv ℝ v) (pathTrack (p, γ))) (pathTrack (0, δ)) u = _
  rw [nemCLM_apply, nem_apply_of_continuousAt hc, pathTrack_zero_left,
    odeDx, fderiv_slice2 (hv u).differentiableAt_one]
  rfl

lemma pathResidual_inverse {K : ℝ} {p : Bₚ}
    (hv : ∀ u, ContDiffAt ℝ 1 v (pathTrack (p, γ) u))
    (hb : ∀ u, ‖odeDx v (pathTrack (p, γ) u)‖ ≤ K) :
    (fderiv ℝ (fun δ => pathResidual v (p, δ)) γ).IsInvertible ∧
      ‖(fderiv ℝ (fun δ => pathResidual v (p, δ)) γ).inverse‖ ≤
        Real.exp (|p.2.2 - p.1| * K) := by
  obtain ⟨L, hL, h⟩ := pathResidual_fderiv hv
  rw [hL]
  have hc : Continuous (odeDx v ∘ pathTrack (p, γ)) :=
    continuous_iff_continuousAt.mpr fun u =>
      (continuousAt_odeDx (hv u)).comp (pathTrack (p, γ)).continuous.continuousAt
  refine pathVolterra_inverse (hc.const_smul (p.2.2 - p.1)) h ?_
  intro u
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb u) (abs_nonneg _)

lemma isInvertible_pathResidual {p : Bₚ}
    (hv : ∀ u, ContDiffAt ℝ 1 v (pathTrack (p, γ) u)) :
    (fderiv ℝ (fun δ => pathResidual v (p, δ)) γ).IsInvertible := by
  let f : C(I, E →L[ℝ] E) := ⟨odeDx v ∘ pathTrack (p, γ),
    continuous_iff_continuousAt.mpr fun u =>
      (continuousAt_odeDx (hv u)).comp (pathTrack (p, γ)).continuous.continuousAt⟩
  exact (pathResidual_inverse hv f.norm_coe_le_norm).1

/-! ## Implicit function theorem for the path -/

namespace Evolution.Good

variable (h : (ode D v).Good) {D' : ι → Set (ℝ × E)}
include h

lemma flowPath_eq_of_residual {p : Bₚ} (hr : pathResidual v (p, γ) = 0)
    (hv : ∀ u, pathTrack (p, γ) u ∈ D ∧ ContinuousAt v (pathTrack (p, γ) u)) :
    p ∈ (ode D v).flowSet ∧ (ode D v).flowPath p = γ := by
  obtain ⟨s, x, t⟩ := p
  obtain ⟨hd, hx⟩ := (pathResidual_eq_zero (fun u => (hv u).2)).mp hr
  simp only [pathTrack_apply] at hv
  exact h.flowPath_eq hd (fun u => (hv u).1) hx

omit [CompleteSpace E] in
lemma along_pathTrack (hl : (ode D v).Lives s x t) {P : ℝ × E → Prop}
    (hp : ∀ u ∈ uIcc s t, P (u, (ode D v).flow s x u)) (u : I) :
    P (pathTrack ((s, x, t), (ode D v).flowPath (s, x, t)) u) := by
  rw [pathTrack_apply, h.flowPath_apply hl]
  exact hp _ (pathTime_mem ..)

lemma pathResidual_flowPath (hl : (ode D v).Lives s x t)
    (hv : ∀ u ∈ uIcc s t, ContinuousAt v (u, (ode D v).flow s x u)) :
    pathResidual v ((s, x, t), (ode D v).flowPath (s, x, t)) = 0 :=
  (pathResidual_eq_zero (h.along_pathTrack hl hv)).mpr ⟨h.pathDeriv hl, h.flowPath_zero hl⟩

/-- Dependence on the two times and initial datum, with varying domains and
RHS. Convergence of the RHS is only needed along one trajectory; see
`TendsCAt` for this pointwise test. -/
theorem tendsCAt_flowPath (hl : (ode D v).Lives s x t)
    (hi : ∀ᶠ i in l, (ode (D' i) (w i)).Good) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hd : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (u, (ode D v).flow s x u), z.2 ∈ D' z.1)
    (hv : ∀ u ∈ uIcc s t, TendsCAt k l w v (u, (ode D v).flow s x u)) :
    TendsCAt k l (fun i => (ode (D' i) (w i)).flowPath) (ode D v).flowPath (s, x, t) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (s, x, t), z.2 ∈ (ode (D' z.1) (w z.1)).flowSet) := by
  let p := (s, x, t)
  let γ := (ode D v).flowPath p
  let η := pathTrack (p, γ)
  have heta (u : I) : TendsCAt k l w v (η u) := h.along_pathTrack hl hv u
  have hf := tendsCAt_pathResidual (p := (p, γ)) hk' heta
  obtain ⟨g, g₀, hg, he, hr, hr₀, -⟩ := hf.exists_implicit hk
    (h.pathResidual_flowPath hl (fun u hu => (hv u hu).contDiffAt.continuousAt))
    (isInvertible_pathResidual (fun u => (heta u).contDiffAt.of_le hk))
  -- The implicit roots stay in the domain, hence give the actual flow.
  have ht : TendsCAt k l (fun i y => pathTrack (y, g i y))
      (fun y => pathTrack (y, g₀ y)) p := (tendsCAt_id.prodMk hg).clm pathTrack
  have hi' : ∀ᶠ z in l ×ˢ 𝓝 p, z.2 ∈ (ode (D' z.1) (w z.1)).flowSet ∧
      (ode (D' z.1) (w z.1)).flowPath z.2 = g z.1 z.2 := by
    have hη (u : I) : ∀ᶠ z in l ×ˢ 𝓝 (η u), z.2 ∈ D' z.1 ∧ ContinuousAt (w z.1) z.2 :=
      (h.along_pathTrack hl (P := fun q => ∀ᶠ z in l ×ˢ 𝓝 q, z.2 ∈ D' z.1) hd u).and
        (heta u).eventually_continuousAt
    have ht' := ht.tendsto
    rw [he] at ht'
    filter_upwards [tendsto_fst.eventually hi, hr,
      (tendsto_fst.prodMk ht').eventually (eventually_all_path hη)]
      with z hi hr hm using hi.flowPath_eq_of_residual hr hm
  have h₀ : ∀ᶠ y in 𝓝 p, (ode D v).flowPath y = g₀ y := by
    have hη (u : I) : ∀ᶠ q in 𝓝 (η u), q ∈ D ∧ ContinuousAt v q := by
      have hm : η u ∈ D := by
        rw [show η = _ from rfl, pathTrack_apply]
        exact h.flowPath_mem hl u
      exact inter_mem (h.isOpen_domain.mem_nhds hm) (heta u).eventually_continuousAt₀
    have ht' := ht.contDiffAt.continuousAt.tendsto
    rw [he] at ht'
    filter_upwards [hr₀, ht'.eventually (eventually_all_path₀ hη)] with y hr hm using
      (h.flowPath_eq_of_residual hr hm).2
  exact ⟨hg.congr (hi'.mono fun _ hz => hz.2.symm) (h₀.mono fun _ => Eq.symm),
    hi'.mono fun _ => And.left⟩

theorem tendsCAt_flowMap (hl : (ode D v).Lives s x t)
    (hi : ∀ᶠ i in l, (ode (D' i) (w i)).Good) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hd : ∀ u ∈ uIcc s t, ∀ᶠ z in l ×ˢ 𝓝 (u, (ode D v).flow s x u), z.2 ∈ D' z.1)
    (hv : ∀ u ∈ uIcc s t, TendsCAt k l w v (u, (ode D v).flow s x u)) :
    TendsCAt k l (fun i => (ode (D' i) (w i)).flowMap) (ode D v).flowMap (s, x, t) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (s, x, t), z.2 ∈ (ode (D' z.1) (w z.1)).flowSet) := by
  obtain ⟨hf, hf'⟩ := h.tendsCAt_flowPath hl hi hk hk' hd hv
  refine ⟨(hf.clm (ContinuousMap.evalCLM ℝ 1)).congr ?_ ?_, hf'⟩
  · filter_upwards [tendsto_fst.eventually hi, hf'] with z hi hl using hi.flowPath_one hl
  · filter_upwards [h.isOpen_flowSet.mem_nhds hl] with y hl using h.flowPath_one hl

theorem contDiffAt_flowPath (hl : (ode D v).Lives s x t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ k v (u, (ode D v).flow s x u)) :
    ContDiffAt ℝ k (ode D v).flowPath (s, x, t) :=
  (h.tendsCAt_flowPath (D' := fun _ => D) (l := (⊥ : Filter Unit)) hl
    (by simp) hk hk' (by simp) (fun u hu => (hv u hu).tendsCAt)).1.contDiffAt

theorem contDiffAt_flowMap (hl : (ode D v).Lives s x t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ k v (u, (ode D v).flow s x u)) :
    ContDiffAt ℝ k (ode D v).flowMap (s, x, t) :=
  (h.tendsCAt_flowMap (D' := fun _ => D) (l := (⊥ : Filter Unit)) hl
    (by simp) hk hk' (by simp) (fun u hu => (hv u hu).tendsCAt)).1.contDiffAt

lemma contDiffAt_flow (hl : (ode D v).Lives s x t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ k v (u, (ode D v).flow s x u)) :
    ContDiffAt ℝ k ((ode D v).flow s x) t :=
  (h.contDiffAt_flowMap hl hk hk' hv).comp (f := fun t => (s, x, t)) t
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

lemma contDiffAt_states (hl : (ode D v).Lives s x t) (hk : 1 ≤ k) (hk' : k ≠ ω)
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ k v (u, (ode D v).flow s x u)) :
    ContDiffAt ℝ k (fun y => (ode D v).flow s y t) x :=
  (h.contDiffAt_flowMap hl hk hk' hv).comp (f := fun x => (s, x, t)) x
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))

lemma contDiffOn_flowMap (hk : 1 ≤ k) (hk' : k ≠ ω) (hv : ContDiffOn ℝ k v D) :
    ContDiffOn ℝ k (ode D v).flowMap (ode D v).flowSet :=
  fun _ hl => (h.contDiffAt_flowMap hl hk hk' (fun _ hu =>
    hv.contDiffAt (h.isOpen_domain.mem_nhds (h.finish (h.uIcc_life hl hu))))).contDiffWithinAt

lemma eventually_pathResidual_flowPath (hl : (ode D v).Lives s x t)
    (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ k v (u, (ode D v).flow s x u)) :
    ∀ᶠ p in 𝓝 (s, x, t), pathResidual v (p, (ode D v).flowPath p) = 0 := by
  have ev := h.eventually_segment (A := {p | ContinuousAt v p}) hl (fun u hu =>
    ((hv u hu).tendsCAt (l := pure ())).eventually_continuousAt₀)
  filter_upwards [h.isOpen_flowSet.mem_nhds hl, ev] with p hl hc using
    h.pathResidual_flowPath hl hc

end Evolution.Good

lemma odeC_contDiffAt_flowMap (hl : (odeC v).Lives s x t) :
    ContDiffAt ℝ 1 (odeC v).flowMap (s, x, t) :=
  (odeC_good v).contDiffAt_flowMap hl le_rfl (by simp) (fun _ hu =>
    (odeC_good v).finish ((odeC_good v).uIcc_life hl hu))

/-! ## Variational equation

It is convenient to get the variation in the initial data as a special
case of interchanging mixed derivatives. This needs only C¹ regularity
of the ODE.
-/

open Metric in
omit [CompleteSpace E] in
/-- Interchange a time and a Banach-space derivative. Existence and
continuity of the mixed derivative is needed in only one order. -/
lemma mixed_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × E → F} {A : ℝ × E → (E →L[ℝ] F)} {B : ℝ → (E →L[ℝ] F)}
    (h : ∀ᶠ p in 𝓝 (t, x), HasDerivAt (fun u => f (u, p.2)) (g p) p.1 ∧
      HasFDerivAt (fun y => g (p.1, y)) (A p) p.2)
    (hc : ContinuousAt A (t, x))
    (hB : ∀ᶠ u in 𝓝 t, HasFDerivAt (fun y => f (u, y)) (B u) x) :
    HasDerivAt B (A (t, x)) t := by
  let L := A (t, x)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε' : ∀ᶠ p in 𝓝 (t, x), ‖A p - L‖ ≤ ε := by
    filter_upwards [hc (ball_mem_nhds _ hε)] with p hp
    exact (dist_eq_norm ..).symm.trans_le (mem_ball.mp hp).le
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.mp (h.and hε')
  have hm {s : ℝ} {y : E} (hs : s ∈ ball t r) (hy : y ∈ ball x r) :
      (s, y) ∈ ball (t, x) r := max_lt (mem_ball.mp hs) (mem_ball.mp hy)
  have hx : x ∈ ball x r := mem_ball_self hr
  have ht : t ∈ ball t r := mem_ball_self hr
  let R (s : ℝ) (y : E) := f (s, y) - f (s, x) - (s - t) • (L y - L x)
  filter_upwards [hB, ball_mem_nhds _ hr] with u hB' hu
  have hd : HasFDerivAt (fun y => R u y - R t y) (B u - B t - (u - t) • L) x := by
    rw [sub_right_comm]
    refine ((hB'.sub_const _).sub ((L.hasFDerivAt.sub_const _).const_smul (u - t))).sub ?_
    simpa only [R, sub_self, zero_smul, sub_zero] using
      hB.self_of_nhds.sub_const (f (t, x))
  rw [← hd.fderiv]
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  filter_upwards [ball_mem_nhds _ hr] with y hy
  let R' (s : ℝ) := g (s, y) - g (s, x) - (L y - L x)
  have hd (s : ℝ) (hs : s ∈ ball t r) :
      HasDerivAt (fun s => R s y) (R' s) s := by
    refine ((h _ (hm hs hy)).1.1.sub (h _ (hm hs hx)).1.1).sub ?_
    simpa only [one_smul] using
      (((hasDerivAt_id' s).sub_const t).smul_const (L y - L x))
  have hz (s : ℝ) : R s x = 0 := by simp [R]
  rw [hz, hz, sub_zero, sub_zero, mul_right_comm]
  refine (convex_ball t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hd s hs).hasDerivWithinAt) ?_ ht hu
  intro s hs
  unfold R'
  rw [← map_sub]
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fun y => A (s, y)) (f := fun y => g (s, y))
    (fun y hy => (h _ (hm hs hy)).1.2.hasFDerivWithinAt)
    (fun y hy => (h _ (hm hs hy)).2) hx hy

omit [CompleteSpace E] in
lemma hasFDerivAt_odeDx {p : ℝ × E} (hv : ContDiffAt ℝ 1 v p) :
    HasFDerivAt (fun y => v (p.1, y)) (odeDx v p) p.2 :=
  (hv.differentiableAt_one.comp (f := fun y => (p.1, y)) p.2
    ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt

omit [CompleteSpace E] in
lemma ode_variation {f : ℝ × E → E}
    (hf : ContDiffAt ℝ 1 f (t, x)) (hv : ContDiffAt ℝ 1 v (t, f (t, x)))
    (h : ∀ᶠ p in 𝓝 (t, x), HasDerivAt (fun u => f (u, p.2)) (v (p.1, f p)) p.1) :
    HasDerivAt (fun u => odeDx f (u, x))
      ((odeDx v (t, f (t, x))).comp (odeDx f (t, x))) t := by
  let a (p : ℝ × E) := (p.1, f p)
  have ha : ContinuousAt a (t, x) := continuousAt_fst.prodMk hf.continuousAt
  have hA : ContinuousAt (fun p => (odeDx v (a p)).comp (odeDx f p)) (t, x) :=
    ((continuousAt_odeDx hv).comp_of_eq ha rfl).clm_comp (continuousAt_odeDx hf)
  have hf' := hf.eventually (by simp)
  refine mixed_deriv (f := f) (g := v ∘ a) ?_ hA ?_
  · filter_upwards [h, hf', ha.eventually (hv.eventually (by simp))] with p hp hf hv
    exact ⟨hp, (hasFDerivAt_odeDx hv).comp (f := fun y => f (p.1, y)) p.2 (hasFDerivAt_odeDx hf)⟩
  · exact ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hf').mono
      (fun _ => hasFDerivAt_odeDx)

namespace Evolution

/-- Derivative of the flow w.r.t. initial state. -/
def stateDeriv (P : Evolution E) (s : ℝ) (x : E) (t : ℝ) :=
  fderiv ℝ (fun y => P.flow s y t) x

omit [CompleteSpace E] in
lemma stateDeriv_self (P : Evolution E) (s : ℝ) (x : E) : P.stateDeriv s x s = .id ℝ E := by
  simp only [stateDeriv, flow_self]
  exact fderiv_id

namespace Good

variable (h : (ode D v).Good) (hl : (ode D v).Lives s x t)
  (hv : ∀ u ∈ uIcc s t, ContDiffAt ℝ 1 v (u, (ode D v).flow s x u))
include h hl hv

lemma hasFDerivAt_states :
    HasFDerivAt (fun y => (ode D v).flow s y t) ((ode D v).stateDeriv s x t) x :=
  (h.contDiffAt_states hl le_rfl (by simp) hv).differentiableAt_one.hasFDerivAt

theorem hasDerivAt_stateDeriv :
    HasDerivAt ((ode D v).stateDeriv s x)
      ((fderiv ℝ (fun y => v (t, y)) ((ode D v).flow s x t)).comp
        ((ode D v).stateDeriv s x t)) t := by
  have hc : ContDiffAt ℝ 1 (fun p : ℝ × E => (s, p.2, p.1)) (t, x) :=
    contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_fst)
  have hf : ContDiffAt ℝ 1 (fun p => (ode D v).flow s p.2 p.1) (t, x) :=
    (h.contDiffAt_flowMap hl le_rfl (by simp) hv).comp
      (f := fun p : ℝ × E => (s, p.2, p.1)) (t, x) hc
  refine ode_variation hf (hv t right_mem_uIcc) ?_
  filter_upwards [hc.continuousAt (h.isOpen_flowSet.mem_nhds hl)] with p hp using h.hasDerivAt hp

lemma hasDerivAt_stateDeriv_apply (a : E) :
    HasDerivAt (fun u => (ode D v).stateDeriv s x u a)
      (fderiv ℝ (fun y => v (t, y)) ((ode D v).flow s x t)
        ((ode D v).stateDeriv s x t a)) t :=
  (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp_hasDerivAt t
    (h.hasDerivAt_stateDeriv hl hv)

lemma hasDerivAt_stateDeriv_apply' (a : E) :
    HasDerivAt (fun u => (ode D v).stateDeriv s x u a)
      (fderiv ℝ v (t, (ode D v).flow s x t) (0, (ode D v).stateDeriv s x t a)) t := by
  have hy := h.hasDerivAt_stateDeriv_apply hl hv a
  have he := fderiv_slice2 (hv t right_mem_uIcc).differentiableAt_one
  dsimp only at he
  rw [he] at hy
  exact hy

omit [CompleteSpace E] h hl hv in
lemma along_segment_symm {X : Type*} [TopologicalSpace X] {P : Evolution X}
    (h : P.Good) {x : X} (hl : P.Lives s x t) {p : ℝ × X → Prop}
    (hp : ∀ u ∈ uIcc s t, p (u, P.flow s x u)) :
    ∀ u ∈ uIcc t s, p (u, P.flow t (P.flow s x t) u) := by
  rw [uIcc_comm]
  intro u hu
  rw [h.flow_flow hl (h.uIcc_life hl hu)]
  exact hp u hu

lemma stateDeriv_back :
    ((ode D v).stateDeriv t ((ode D v).flow s x t) s).comp ((ode D v).stateDeriv s x t)
      = .id ℝ E := by
  refine ((h.hasFDerivAt_states hl.symm (h.along_segment_symm hl hv)).comp
    (f := fun y => (ode D v).flow s y t) x (h.hasFDerivAt_states hl hv)).unique ?_
  refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [(h.isOpen_states s t).mem_nhds hl] with y hy using h.flow_back hy

lemma stateDeriv_isInvertible : ((ode D v).stateDeriv s x t).IsInvertible := by
  refine .of_inverse ?_ (h.stateDeriv_back hl hv)
  have e := h.stateDeriv_back hl.symm (h.along_segment_symm hl hv)
  rwa [h.flow_back hl] at e

end Good

end Evolution

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
