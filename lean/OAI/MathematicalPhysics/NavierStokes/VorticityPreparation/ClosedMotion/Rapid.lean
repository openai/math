module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.ClosedMotion.Evolution
import OAI.Analysis.IncompressibleFlow.VolumePreserving.Divergence
import OAI.Analysis.VectorCalculus.IntegrationByParts


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.ClosedMotion

open Wave Set Filter _root_.MeasureTheory
open scoped ContDiff Topology FastVector FastLp FastSob ENNReal

/-! ## Leray pullback -/

@[expose] public section

/-- Motion localized in a compact set. -/
def Local (F : Motion) : Prop := ∃ K, IsCompact K ∧ F.SupportedIn K

variable {F G : Motion} {s t : ℝ} {K : Set R3}

lemma Local.symm (h : Local F) : Local F.symm :=
  let ⟨_, hc, hs⟩ := h
  ⟨_, hc, hs.symm⟩

lemma Local.reverse (h : Local F) : Local F.reverse :=
  let ⟨_, hc, hs⟩ := h
  ⟨_, hc, hs.reverse⟩

/-- A bound on the possible stretching factor. -/
def Stretch (F : Motion) (t C : ℝ) : Prop := ∀ x, ‖F.D t x‖ ≤ C

lemma Stretch.nonneg {C} (h : Stretch F t C) : 0 ≤ C :=
  (norm_nonneg _).trans (h 0)

lemma Local.stretch (h : Local F) :
    ∃ C, ∀ t ∈ Icc (0 : ℝ) 1, Stretch F t C := by
  obtain ⟨K, hc, hs⟩ := h
  obtain ⟨B, hb⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hc)
    |>.exists_bound_of_continuousOn F.smooth_D.continuous.continuousOn
  refine ⟨max B ‖(1 : Mat 3 3)‖, fun t ht x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hb (t, x) ⟨ht, hx⟩).trans (le_max_left ..)
  · rw [hs.D hc.isClosed t hx]
    exact le_max_right ..

private lemma outside_eq (hc : IsCompact K) (hs : F.SupportedIn K) (t)
    (f : X) {x} (hx : x ∉ K) : pullOne (F t) f x = f x := by
  rw [F.pullOne_apply, hs t x hx, hs.D hc.isClosed t hx, transp_one, ofRealMat_one]
  rfl

def transposeC : Mat 3 3 →L[ℝ] Mat 3 3 ℂ :=
  (ofRealMatCLM ℂ).comp (transpCLM ℝ)

lemma transposeC_norm (A) : ‖transposeC A‖ = ‖A‖ :=
  (norm_ofRealMat (𝕜 := ℂ) (transp A)).trans (norm_transp A)

section

private def pullLocal (h : Local F) (t : ℝ) : X →ₗ[ℂ] X where
  toFun f := ofLocal (pullOne (F t) f) (F.contDiff_pullOne t f.smooth) f (by
    obtain ⟨_, hc, hs⟩ := h
    exact .of_support_subset_isCompact hc fun _ hx =>
      by_contra fun hn => hx (sub_eq_zero.mpr (outside_eq hc hs t _ hn)))
  map_add' f g := Wave.ext fun x => by
    change pullOne _ _ _ = pullOne _ _ _ + pullOne _ _ _
    simp [F.pullOne_apply]
  map_smul' z f := Wave.ext fun x => by
    change pullOne _ _ _ = z • pullOne _ _ _
    simp [F.pullOne_apply]

/-- One-form pullback (zero hack outside the localized case). -/
@[no_expose] def pull (F : Motion) (t : ℝ) : X →ₗ[ℂ] X :=
  open Classical in if h : Local F then pullLocal h t else 0

lemma pull_eq (h : Local F) (t) (f : X) :
    (pull F t f : R3 → C3) = pullOne (F t) f := by
  rw [pull, dite_eq_left h]; rfl

lemma pull_out (hc : IsCompact K) (hs : F.SupportedIn K) (t) (f : X)
    {x} (hx : x ∉ K) : pull F t f x = f x := by
  rw [pull_eq ⟨K, hc, hs⟩]
  exact outside_eq hc hs t f hx

/-- Leray pullback. -/
def carry (F : Motion) (t : ℝ) : X →ₗ[ℂ] X := P.comp (pull F t)

lemma carry_eq (F t f) : carry F t f = P (pull F t f) := rfl

lemma pull_apply (h : Local F) (t f x) :
    pull F t f x = transposeC (F.D t x) (f (F t x)) := by
  rw [pull_eq h, F.pullOne_apply]; rfl

lemma carry_congr (h : Local F) (k : Local G) (he : F t = G s) :
    carry F t = carry G s := by
  have hp : pull F t = pull G s := LinearMap.ext fun _ => Wave.ext fun _ => by
    rw [pull_eq h, pull_eq k, he]
  rw [carry, hp]; rfl

lemma carry_id (h : Local F) (he : F t = id) : carry F t = P := by
  refine LinearMap.ext fun f => congrArg P (Wave.ext fun x => ?_)
  rw [pull_eq h, F.pullOne_apply]
  have hd : F.D t x = 1 := by unfold Motion.D; rw [he]; exact fderiv_id
  rw [he, hd, transp_one, ofRealMat_one]
  rfl

/-- Curl-free part disappears even through the pullback. -/
lemma carry_P (h : Local F) (t f) :
    carry F t (P f) = carry F t f := by
  have hz : curl (P f - f : X) = 0 := by
    rw [← kills_iff, map_sub, proj_proj, sub_self]
  rw [← sub_eq_zero, ← map_sub, carry_eq, kills_iff, pull_eq h,
    Motion.curl_pullOne _ _ ((P f - f).smooth.of_le (by simp)), hz]
  funext x
  rw [F.pullVec_apply, Pi.zero_apply, map_zero]; rfl

lemma carry_cancel (h : Local F) (t f) :
    carry F.symm t (carry F t f) = P f := by
  rw [carry_eq F, carry_P h.symm, carry_eq]
  exact congrArg P (Wave.ext fun _ => by rw [pull_eq h.symm, pull_eq h, F.pullOne_symm_pullOne])

variable {C : ℝ}

lemma pull_eLp (h : Local F) (hc : Stretch F t C) (p) (f : X) :
    eLpNorm (pull F t f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  rw [← eLpNorm_comp_measurePreserving f.smooth.continuous.aestronglyMeasurable
    (F.measurePreserving t)]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (pull F t f).smooth.continuous.aestronglyMeasurable (.of_forall fun x => ?_) _
  rw [pull_apply h]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((transposeC_norm _).trans_le (hc x)) (norm_nonneg _))

lemma carry_bound :
    ∃ A, 0 < A ∧ ∀ {F t C}, Local F → Stretch F t C →
      ∀ f : X, ‖carry F t f‖ ≤ A * C * ‖f‖ := by
  obtain ⟨A, ha, ht⟩ := P_bound
  refine ⟨_, ha, fun h hc f => ?_⟩
  rw [mul_assoc]
  exact (ht _).trans (mul_le_mul_of_nonneg_left
    (norm_mul_le hc.nonneg fun p _ => pull_eLp h hc p f) ha.le)

/-- Stability under global C¹ tracking, on any fixed H³ ball. -/
lemma carry_tracking (hc : IsCompact K) (C M : ℝ) :
    ∃ A, 0 < A ∧ ∀ {F G : Motion} {s t ε : ℝ},
      F.SupportedIn K → G.SupportedIn K → Stretch G s C →
      (∀ x, dist (F t x) (G s x) ≤ ε) →
      (∀ x, dist (F.D t x) (G.D s x) ≤ ε) →
      ∀ f : X, ‖lift 3 f‖ ≤ M → ‖carry F t f - carry G s f‖ ≤ A * ε := by
  obtain ⟨L, hL⟩ := lip_bound (E := C3) (max M 0) (le_max_right ..)
  obtain ⟨A, _, hA⟩ := compact_bound (E := C3) hc
  obtain ⟨B, hb, hB⟩ := P_bound
  let D := supFactor (.polynomial 3) C3 * M
  refine ⟨max (B * A * (D + C * L)) 1, one_pos.trans_le (le_max_right ..),
    fun {F G s t ε} hF hG hC hε hd f hf => ?_⟩
  have he := dist_nonneg.trans (hε 0)
  have hp : Function.support (pull F t f - pull G s f : X) ⊆ K := by
    intro x hx
    by_contra hn
    exact hx (by rw [Wave.sub_apply, pull_out hc hF _ _ hn, pull_out hc hG _ _ hn, sub_self])
  rw [carry_eq, carry_eq, ← map_sub]
  refine (hB _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left ..) he))
  simp only [mul_assoc]
  refine mul_le_mul_of_nonneg_left (hA _ hp _ (fun x => ?_)) hb.le
  rw [Wave.sub_apply, pull_apply ⟨_, hc, hF⟩, pull_apply ⟨_, hc, hG⟩,
    add_mul, mul_comm D, mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transposeC (G.D s x) (f (F t x))) _).trans
    (add_le_add ?_ ?_)
  · rw [← _root_.sub_apply, ← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ?_ ?_ (norm_nonneg _) he)
    · rw [transposeC_norm, ← dist_eq_norm]; exact hd x
    · rw [← coe_lift 3 f]
      exact (sup_bound (by decide) _ _).trans (mul_le_mul_of_nonneg_left hf (supFactor_nonneg ..))
  · rw [← map_sub]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ?_ ?_ (norm_nonneg _) hC.nonneg)
    · rw [transposeC_norm]; exact hC _
    · rw [← dist_eq_norm, ← coe_lift 3 f]
      exact ((hL _ (hf.trans (le_max_left ..))).dist_le_mul ..).trans
        (mul_le_mul_of_nonneg_left (hε x) L.coe_nonneg)

end

/-! ## Velocity and localization -/

/-- Velocity as a complex field. -/
abbrev drift (F : Motion) := SobolevSolution.extendDrift ℂ F.velocity

lemma Local.wind_real (h : Local F) : Wind F.velocity where
  smooth := F.smooth_velocity
  support := let ⟨_, hc, hs⟩ := h; ⟨_, hc, fun t _ => hs.velocity t⟩
  div := F.coordDivergence_velocity

lemma Local.wind (h : Local F) : Wind (drift F) :=
  h.wind_real.extend ℂ

lemma Local.slot (h : Local F) (a b) : Local (F.slot a b) :=
  let ⟨_, hc, hs⟩ := h
  ⟨_, hc, hs.slot a b⟩

end

/-! ## Energy: writing the velocity equation -/

open SobolevSolution
open scoped RealInnerProductSpace

def part (i : Fin 3) : C3 →L[ℝ] C3 →L[ℝ] C3 :=
  (ContinuousLinearMap.lsmul ℝ ℂ).comp ((EuclideanSpace.proj i).restrictScalars ℝ)

lemma bil_rep (i : Fin 3) {k} (hk : 2 ≤ k) (f g : X) (x) :
    HartleySpace.bilinear (part i) (lift k f) (lift k g) x = part i (f x) (g x) := by
  rw [HartleySpace.bilinear_apply hk, coe_lift, coe_lift]

def bil (i : Fin 3) (f g : X) : X where
  toFun x := part i (f x) (g x)
  allHigh _ hk := ⟨_, funext (bil_rep i hk f g)⟩

lemma bil_apply (i : Fin 3) (f g : X) (x) :
    bil i f g x = part i (f x) (g x) := rfl

lemma lift_bil {k} (hk : 2 ≤ k) (i) (f g : X) :
    lift k (bil i f g) = HartleySpace.bilinear (part i) (lift k f) (lift k g) :=
  HartleySpace.ext fun x => by rw [coe_lift, bil_rep i hk, bil_apply]

/-- Directional derivative in the advecting field `d`.
We use this decomposition into products for the norm bounds. -/
def transport (d : X) : X →ₗ[ℝ] X where
  toFun u := ∑ i, bil i d (D i u)
  map_add' u v := Wave.ext fun x => by simp [bil_apply, Finset.sum_add_distrib]
  map_smul' c u := Wave.ext fun x => by simp [bil_apply, Finset.smul_sum]

lemma transport_coe (d u : X) :
    (transport d u : R3 → C3) = advect d u := by
  funext x
  change (∑ i, bil i d (D i u)) x = _
  rw [Wave.sum_apply]
  rfl

lemma D_transport (i) (d u : X) :
    D i (transport d u) = transport (D i d) u + transport d (D i u) := by
  refine Wave.ext fun x => ?_
  change partialDeriv i _ x = _
  rw [transport_coe, Wave.add_apply, transport_coe, transport_coe]
  exact partialDeriv_advect i (d.diff x) ((u.smooth.of_le
    (WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))).contDiffAt)

lemma stretch_rep {k} (hk : 2 ≤ k) (d u : X) (x) :
    stretch (w := .polynomial k) (lift (k + 1) d) (lift k u) x =
      transp (jacobian d x) (u x) := by
  erw [stretch_apply hk]
  change transp (jacobian (lift (k + 1) d) x) _ = _
  rw [coe_lift, coe_lift]

/-- The zeroth-order part of transport of a one-form. -/
def tension (d u : X) : X where
  toFun x := transp (jacobian d x) (u x)
  allHigh _ hk := ⟨_, funext (stretch_rep hk d u)⟩

lemma tension_apply (d u : X) (x) : tension d u x = transp (jacobian d x) (u x) := by rfl

lemma lift_tension {k} (hk : 2 ≤ k) (d u : X) :
    lift k (tension d u) = stretch (w := .polynomial k) (lift (k + 1) d) (lift k u) :=
  HartleySpace.ext fun _ => by rw [stretch_rep hk, coe_lift, tension_apply]

lemma div_outer (u d : X) (hd : coordDivergence d = 0) :
    HartleySpace.matrixDivergence (.polynomial 4)
      (HartleySpace.outer (lift 6 u) (lift 6 d)) = lift 4 (transport d u) := by
  have ho : ((HartleySpace.outer (lift 6 u) (lift 6 d)) : R3 → Mat 3 3 ℂ) =
      fun x => outer (u x) (d x) :=
    funext fun x => by rw [HartleySpace.outer_apply (by decide), coe_lift, coe_lift]
  apply HartleySpace.ext; intro x
  have hw := Weight.polynomial_mono (show 5 ≤ 6 by decide)
  rw [HartleySpace.matrixDivergence_apply
    (by exact hw) (HartleySpace.contDiff (k := 1) (by decide) _), ho,
    matrixDivergence_outer (u.diff x) (d.diff x), hd, Pi.zero_apply, zero_smul, add_zero,
    coe_lift, transport_coe]

/-- RHS in physical time (projected velocity equation).
Here and below, writing everything on smooth waves lets us
separate the calculus identities from the estimates. -/
def force (ν : ℝ) (d u : X) : X :=
  ν • laplace u - P (transport u u + transport d u + tension d u)

lemma lift_force {h : ℝ → R3 → C3} (hh : Wind h) (ν t : ℝ) (u : X) (hu : Solenoidal u) :
    lift 4 (force ν (hh.wave t) u) = rhs (.polynomial 4) ν 1 h t (lift 6 u) := by
  rw [force, map_sub, map_smul, lift_laplace, lift_P, rhs]
  congr 2
  dsimp only [flux]
  have huu := (solenoidal_iff_coordDivergence (u.smooth.of_le (by simp))).mp hu
  have hd : coordDivergence (hh.wave t) = 0 := hh.div t
  erw [hh.liftDrift_eq, ← lift_tension (by decide), lower (show 6 ≤ 6 + 1 by decide),
    lower (show 4 ≤ 6 by decide)]
  rw [one_smul, map_add, map_add, map_add, map_add, div_outer u u huu, div_outer u _ hd]

lemma Live.deriv_force {h : ℝ → R3 → C3} {ν T : ℝ} {f : X}
    (hl : Live ν h f T) (hν : 0 < ν) (hh : Wind h) (hf : Solenoidal f)
    {t} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => lift 4 (evolve ν h f s))
      (lift 4 (force ν (hh.wave t) (evolve ν h f t))) (Icc 0 T) t := by
  rw [lift_force _ _ _ _ ((hl.mono ht).solenoidal hν hh hf)]
  exact hl.deriv hν hh 4 ht

/-! ## Bounds on transport -/

lemma transport_eq (d u : X) :
    transport d u = ∑ i, bil i d (D i u) := rfl

/-- `TransportBound k l` says `Hˡ × Hᵏ⁺¹ → Hᵏ` is bounded.
At k ≥ 2 we can use the algebra bound and at k = 0 we
take l = 2 for the sup bound. -/
def TransportBound (k l : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d u : X,
    ‖lift k (transport d u)‖ ≤ C * ‖lift l d‖ * ‖lift (k + 1) u‖

lemma transport_high {k} (hk : 2 ≤ k) : TransportBound k k := by
  let B (i) := HartleySpace.bilinear (w := .polynomial k) (part i)
  refine ⟨∑ i, ‖B i‖, Finset.sum_nonneg fun i _ => norm_nonneg (B i), fun d u => ?_⟩
  rw [transport_eq, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  rw [lift_bil hk]
  exact ((B i).le_opNorm₂ ..).trans
    (mul_le_mul_of_nonneg_left (norm_D ..) (by positivity))

lemma H0_of_pointwise {f g : X} {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) :
    ‖lift 0 f‖ ≤ c * ‖lift 0 g‖ := by
  rw [← HartleySpace.toL2_norm, ← HartleySpace.toL2_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [HartleySpace.toL2_ae (lift 0 f), HartleySpace.toL2_ae (lift 0 g)] with x hf hg
  rw [hf, hg, coe_lift, coe_lift]
  exact h x

lemma transport_low : TransportBound 0 2 := by
  let A := supFactor (.polynomial 2) C3
  have ha : 0 ≤ A := supFactor_nonneg ..
  refine ⟨∑ _i : Fin 3, A, Finset.sum_nonneg fun _ _ => ha, fun d u => ?_⟩
  rw [transport_eq, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  refine (H0_of_pointwise ?_).trans (mul_le_mul_of_nonneg_left (norm_D 0 i u) (by positivity))
  intro x
  change ‖d x i • (D i u) x‖ ≤ _
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ _).trans ?_) (norm_nonneg _)
  rw [← coe_lift 2 d]
  exact sup_bound le_rfl _ _

def bessel (u : X) := u - laplace u

/-- The commutator is a sum of transports, with one or both
of the derivatives landing on the advecting field; so the
requisite estimates are now precisely the `TransportBound`s. -/
lemma comm_bound {k} (ht : TransportBound k 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d u : X,
      ‖lift k (transport d (bessel u) - bessel (transport d u))‖ ≤
        C * ‖lift 4 d‖ * ‖lift (k + 2) u‖ := by
  obtain ⟨A, ha, h⟩ := ht
  refine ⟨∑ _i : Fin 3, (A + A + A), Finset.sum_nonneg fun _ _ => by positivity,
    fun d u => ?_⟩
  have hb (d' u' : X) (hd : ‖lift 2 d'‖ ≤ ‖lift 4 d‖) (hu : ‖lift (k + 1) u'‖ ≤ ‖lift (k + 2) u‖) :=
    (h d' u').trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hd ha) hu (norm_nonneg _) (by positivity))
  rw [bessel, bessel, map_sub (transport d), sub_sub_sub_cancel_left,
    laplace_eq, laplace_eq, map_sum, ← Finset.sum_sub_distrib, map_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  rw [D_transport, map_add, D_transport, D_transport, ← add_assoc, add_sub_cancel_right,
    map_add, map_add]
  simp only [add_mul]
  have h' := hb (D i d) (D i u)
    ((norm_D ..).trans (norm_lower (by decide) _)) (norm_D ..)
  have h'' := hb (D i (D i d)) u
    ((norm_D ..).trans (norm_D ..)) (norm_lower (Nat.le_succ _) _)
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add h'' h')) h')

/-- Skew symmetry uses a real, compactly supported, divergence-free drift. -/
def Skew (d : X) : Prop :=
  ∀ u : X, ⟪lift 0 u, lift 0 (transport d u)⟫ = 0

lemma Wind.skew {h : ℝ → R3 → R3} (hh : Wind h) (t) :
    Skew ((hh.extend ℂ).wave t) := by
  intro u
  rw [HartleySpace.inner_eq_integral, coe_lift, coe_lift, transport_coe]
  let I : C3 →L[ℝ] C3 →L[ℝ] ℝ := innerSL ℝ
  let e (x) := I (u x) (u x)
  have he : ContDiff ℝ ∞ e := (I.contDiff.comp u.smooth).clm_apply u.smooth
  have hz : ∫ x, advect (h t) e x = 0 := by
    have H := integral_coordDivergence_mul ((hh.smoothAt t).of_le (by simp)) (hh.compact t)
      (fun _ _ => (he.of_le (by simp)).contDiffAt)
    simpa [hh.div t, advect_eq_dot] using H.symm
  apply (mul_eq_zero.mp (show 2 * _ = (0 : ℝ) from ?_)).resolve_left (by norm_num)
  rw [← integral_const_mul, ← hz]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change 2 * ⟪u x, advect (fun y => ofRealVec ℂ (h t y)) u x⟫ = advect _ (fun y => I (u y) (u y)) _
  rw [advect_ofRealVec, advect_bil _ I (u.diff x) (u.diff x)]
  exact (two_mul _).trans (congrArg₂ _ (real_inner_comm ..) rfl)

/-! ## Shifting Sobolev order -/

lemma inner_bessel (k) (u v : X) :
    ⟪lift k u, lift k (bessel v)⟫ = ⟪lift (k + 1) u, lift (k + 1) v⟫ := by
  have hk : k ≤ k + 2 := Nat.le_add_right ..
  have hk' : k + 1 ≤ k + 2 := Nat.le_succ _
  rw [bessel, map_sub, lift_laplace, ← lower hk u, ← lower hk v,
    ← lower hk' u, ← lower hk' v]
  exact HartleySpace.inner_shift (by exact le_refl _) _ _

lemma inner_shift (k) (u v : X) :
    ⟪lift (k + 2) u, lift (k + 2) v⟫ = ⟪lift k (bessel u), lift k (bessel v)⟫ :=
  (real_inner_comm ..).trans (by rw [inner_bessel, real_inner_comm _ (lift _ (bessel u)),
    inner_bessel])

lemma norm_bessel (k) (u : X) : ‖lift k (bessel u)‖ = ‖lift (k + 2) u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_shift]

lemma inner_laplace (u : X) :
    ⟪lift 4 u, lift 4 (laplace u)⟫ = ‖lift 4 u‖ ^ 2 - ‖lift 5 u‖ ^ 2 := by
  rw [show laplace u = u - bessel u by simp [bessel], map_sub, inner_sub_right,
    inner_bessel, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- How much skew symmetry can fail at higher order, using the commutator.
`step` lets us iterate 0 → 2 → 4. -/
def SkewBound (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d u : X, Skew d →
    -⟪lift k u, lift k (transport d u)⟫ ≤ C * ‖lift 5 d‖ * ‖lift k u‖ ^ 2

lemma SkewBound.zero : SkewBound 0 :=
  ⟨0, le_rfl, fun _ u hd => by rw [hd u, neg_zero, zero_mul, zero_mul]⟩

lemma SkewBound.step {k} (h : SkewBound k) (ht : TransportBound k 2) :
    SkewBound (k + 2) := by
  obtain ⟨B, hb, hi⟩ := h
  obtain ⟨C, hc, hcomm⟩ := comm_bound ht
  refine ⟨B + C, add_nonneg hb hc, fun d u hd => ?_⟩
  have hb' := hi d (bessel u) hd
  rw [norm_bessel] at hb'
  rw [add_mul, add_mul, inner_shift]
  refine le_trans ?_ (add_le_add hb' le_rfl)
  rw [← sub_le_iff_le_add', neg_sub_neg, ← inner_sub_right, ← map_sub]
  refine (real_inner_le_norm ..).trans ?_
  rw [norm_bessel, sq, ← mul_assoc, mul_comm _ ‖lift (k + 2) u‖]
  exact mul_le_mul_of_nonneg_left ((hcomm d u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_lower (by decide) _) hc) (norm_nonneg _))) (norm_nonneg _)

lemma drift_pair_bound : SkewBound 4 :=
  (SkewBound.zero.step transport_low).step (transport_high le_rfl)

/-! ## Energy inequality

Linear growth (in energy) with coefficients at worst linear
in an H⁵ norm of the drift, plus quadratic growth with uniform
coefficient. Uniform H⁴ bound then follows by elementary
scalar barrier comparison.
-/

lemma tension_pair_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d u : X,
      -⟪lift 4 u, lift 4 (tension d u)⟫ ≤ C * ‖lift 5 d‖ * ‖lift 4 u‖ ^ 2 := by
  let A := stretch (w := .polynomial 4) (𝕜 := ℂ)
  refine ⟨_, norm_nonneg A, fun d u => ?_⟩
  rw [← inner_neg_left, lift_tension (by decide)]
  refine (real_inner_le_norm ..).trans ?_
  rw [norm_neg, sq, ← mul_assoc, mul_comm _ ‖lift 4 u‖]
  exact mul_le_mul_of_nonneg_left (A.le_opNorm₂ ..) (norm_nonneg _)

lemma nonlinear_pair_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X,
      -⟪lift 4 u, lift 4 (transport u u)⟫ ≤
        a * ‖lift 5 u‖ ^ 2 + C * (‖lift 4 u‖ ^ 2) ^ 2 := by
  obtain ⟨B, _, h⟩ := transport_high (show 2 ≤ 4 by decide)
  refine ⟨(B / 2) ^ 2 / a, by positivity, fun u => ?_⟩
  rw [← inner_neg_left]
  refine (real_inner_le_norm ..).trans ?_
  rw [norm_neg]
  refine (mul_le_mul_of_nonneg_left (h u u) (norm_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add, ← mul_assoc a (_ / a), mul_div_cancel₀ _ ha.ne']
  linarith only [sq_nonneg (a * ‖lift 5 u‖ - B / 2 * ‖lift 4 u‖ ^ 2)]

/-- Energy estimate for the right hand side of the equation. -/
lemma force_energy {a : ℝ} (ha : 0 < a) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ ν, a ≤ ν → ∀ d u : X, Skew d → Solenoidal u →
      2 * ⟪lift 4 u, lift 4 (force ν d u)⟫ ≤
        (2 * ν + C * ‖lift 5 d‖ + D * ‖lift 4 u‖ ^ 2) * ‖lift 4 u‖ ^ 2 := by
  obtain ⟨C, hc, h₁⟩ := drift_pair_bound
  obtain ⟨C', hc', h₂⟩ := tension_pair_bound
  obtain ⟨D, _, h₃⟩ := nonlinear_pair_bound ha
  refine ⟨2 * (C + C'), 2 * D, by positivity, by positivity, fun ν hν d u hd hu => ?_⟩
  rw [force, map_sub, map_smul, lift_P, inner_sub_right, real_inner_smul_right,
    inner_laplace, ← HartleySpace.inner_leray_real, ← lift_P, (sol_iff u).mp hu,
    map_add, map_add, inner_add_right, inner_add_right]
  linarith only [h₁ d u hd, h₂ d u, h₃ u, mul_le_mul_of_nonneg_right hν (sq_nonneg ‖lift 5 u‖)]

lemma scalar_bound (B K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ M, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {t}, t ∈ Icc 0 η → ∀ e e' : ℝ → ℝ,
      (∀ s ∈ Icc 0 t, HasDerivWithinAt e (e' s) (Icc 0 t) s) → e 0 ≤ B →
      (∀ s ∈ Icc 0 t, η * e' s ≤ (K + η * D * e s) * e s) →
      e t ≤ M := by
  let A := max B 1
  let M := A * Real.exp (K + 1)
  have ha : 0 < A := one_pos.trans_le (le_max_right ..)
  have hlim : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * D * M < 1 := by
    have h : Continuous (fun η => η * D * M) := by fun_prop
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simp))
  refine ⟨M, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlim] with η hp hε
  change 0 < η at hp
  intro t ht e e' he he₀ he'
  let L := (K + 1) / η
  let b (s) := A * Real.exp (L * s)
  have hb (s) : HasDerivAt b (L * b s) s := by
    refine (((hasDerivAt_id' s).const_mul L).exp.const_mul A).congr_deriv ?_
    dsimp [b]; ring
  have h₀ : e 0 ≤ b 0 := he₀.trans (by simp [b, A])
  have hm s (hs : s ≤ t) : b s ≤ M := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le
    calc
      _ ≤ L * η := mul_le_mul_of_nonneg_left (hs.trans ht.2) (by unfold L; positivity)
      _ = K + 1 := div_mul_cancel₀ _ hp.ne'
  refine (image_le_of_deriv_right_lt_deriv_boundary
    (fun s hs => (he s hs).continuousWithinAt) (f' := e') ?_ h₀ hb ?_ ⟨ht.1, le_rfl⟩).trans
      (hm _ le_rfl)
  · intro s hs
    refine (he s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)
  · intro s hs heq
    have h := he' s (Ico_subset_Icc_self hs)
    rw [heq] at h
    apply lt_of_mul_lt_mul_left _ hp.le
    refine h.trans_lt ?_
    rw [← mul_assoc η L, mul_div_cancel₀ _ hp.ne']
    refine mul_lt_mul_of_pos_right (add_lt_add_right ?_ _) (by unfold b; positivity)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm s hs.2.le) (by positivity)) hε

/-- Existence and an H⁴ bound up through the rapid slot, assuming
a bounded impulse of a real drift. -/
lemma energy_bound {a H : ℝ} (ha : 0 < a) (hH : 0 ≤ H) (b B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ν ∈ Icc a b,
      ∀ {h : ℝ → R3 → C3} (hh : Wind h),
      (∀ t, Skew (hh.wave t)) → (∀ t ∈ Icc 0 η, η * ‖lift 5 (hh.wave t)‖ ≤ H) →
      ∀ f : X, Solenoidal f → ‖lift 4 f‖ ≤ B →
      Live ν h f η ∧ ∀ t ∈ Icc 0 η, ‖lift 4 (evolve ν h f t)‖ ≤ M := by
  obtain ⟨C, D, hc, hd, hforce⟩ := force_energy ha
  have hb : 0 ≤ max b 0 := le_max_right ..
  obtain ⟨M, hm⟩ := scalar_bound (B ^ 2) (2 * max b 0 + C * H) D (by positivity) hd
  refine ⟨Real.sqrt M, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, hm] with η hp hscalar
  intro ν hν h hh skew hH' f hf hB
  have hn := ha.trans_le hν.1
  have hbound t (ht : t ∈ Icc 0 η) (hl : Live ν h f t) :
      ‖lift 4 (evolve ν h f t)‖ ≤ Real.sqrt M := by
    let u := evolve ν h f
    let e s := ‖lift 4 (u s)‖ ^ 2
    let e' s := 2 * ⟪lift 4 (u s), lift 4 (force ν (hh.wave s) (u s))⟫
    refine Real.le_sqrt_of_sq_le (hscalar ht e e'
      (fun s hs => (hl.deriv_force hn hh hf hs).norm_sq) ?_ ?_)
    · dsimp [e, u]
      rw [hh.evolve_zero hn]
      exact pow_le_pow_left₀ (norm_nonneg _) hB _
    · intro s hs
      have he : 0 ≤ e s := sq_nonneg _
      let N := ‖lift 5 (hh.wave s)‖
      have h₁ : η * ν ≤ max b 0 :=
        (mul_le_of_le_one_left hn.le hp.2).trans (hν.2.trans (le_max_left ..))
      have h₂ : η * N ≤ H := hH' _ ⟨hs.1, hs.2.trans ht.2⟩
      calc
        _ ≤ η * ((2 * ν + C * N + D * e s) * e s) := mul_le_mul_of_nonneg_left
          (hforce ν hν.1 _ _ (skew s) ((hl.mono hs).solenoidal hn hh hf)) hp.1.le
        _ = (2 * (η * ν) + C * (η * N) + η * D * e s) * e s := by ring
        _ ≤ _ := by gcongr
  have hl : Live ν h f η := by
    refine ⟨hp.1.le, (hh.lwp hn le_rfl).continue_of_bound (Real.sqrt M) (fun t ht hlt => ?_)⟩
    have hl : Live ν h f t := ⟨ht.1, hlt⟩
    rw [← hl.lift_evolve hn hh le_rfl]
    exact (norm_lower (by decide) _).trans (hbound t ht hl)
  exact ⟨hl, fun t ht => hbound t ht (hl.mono ht)⟩

/-! ## Differentiating the pullback -/

variable {F : Motion}

def act : Mat 3 3 →L[ℝ] C3 →L[ℝ] C3 :=
  (Motion.matrixAction ℂ).comp (transpCLM ℝ)

lemma act_apply (A) (v) : act A v = ofRealMat ℂ (transp A) v := rfl

-- Use a compactly supported correction; no spatial weights or
-- global composition operator theory needed.
lemma smooth_pull (h : Local F) (u : X) (k : ℕ) :
    ContDiff ℝ ∞ (fun t => lift k (pull F t u)) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ × R3 => pull F z.1 u z.2) := by
    simp only [pull_apply h]
    exact (act.contDiff.comp F.smooth_D).clm_apply (u.smooth.comp F.smooth)
  let r (t) := pull F t u - u
  have hr : ContDiff ℝ ∞ (Function.uncurry fun t => (r t : R3 → C3)) :=
    hs.sub (u.smooth.comp contDiff_snd)
  obtain ⟨_, hc, hsupp⟩ := h
  have hi := HartleySpace.contDiff_ofFn hc (fun t x hx => by
    by_contra hn
    exact hx (show pull F t u x - u x = 0 from
      sub_eq_zero.mpr (pull_out hc hsupp t u hn))) hr k
  simp only [ofFn_wave] at hi
  simpa [r] using hi.add (contDiff_const (c := lift k u))

def flowTerm (d u : X) := transport d u + tension d u

lemma deriv_pull_eval (h : Local F) (u : X) (t x) :
    HasDerivAt (fun s => pull F s u x)
      (pull F t (flowTerm (h.wind.wave t) u) x) t := by
  simp only [pull_apply h]
  refine (ContinuousLinearMap.hasDerivAt_of_bilinear (B := act)
    (fun _ => F.hasDerivAt_D t x)
    (fun _ => (u.diff _).hasFDerivAt.comp_hasDerivAt t (F.hasDerivAt t x))).congr_deriv ?_
  have hd : (h.wind.wave t : R3 → C3) = fun y => ofRealVec ℂ (F.velocity t y) := rfl
  rw [act_apply, act_apply, transp_mul, ofRealMat_mul, mul_apply_eq_comp,
    flowTerm, Wave.add_apply, tension_apply, transport_coe,
      hd, jacobian_ofRealVec, jacobian_eq_fderiv,
    ← ofRealMat_transp, advect_ofRealVec, advect_eq_fderiv, map_add]
  rfl

lemma deriv_eval {f : ℝ → Sobolev 2 C3} {g t} (h : HasDerivAt f g t) (x : R3) :
    HasDerivAt (fun s => f s x) (g x) t := by
  let A : Sobolev 2 C3 →L[ℝ] C3 :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp HartleySpace.toBoundedContinuous
  have ha u : A u = u x := HartleySpace.toBoundedContinuous_apply le_rfl _ _
  simpa only [Function.comp_def, ha] using A.hasFDerivAt.comp_hasDerivAt t h

lemma deriv_pull (h : Local F) (u : X) (t) :
    HasDerivAt (fun s => lift 2 (pull F s u))
      (lift 2 (pull F t (flowTerm (h.wind.wave t) u))) t := by
  have hd := ((smooth_pull h u 2).differentiable (by simp) t).hasDerivAt
  refine hd.congr_deriv (HartleySpace.ext fun x => ?_)
  have he := deriv_eval hd x
  simp only [coe_lift] at he ⊢
  exact he.unique (deriv_pull_eval h u t x)

/-- A derivative in H² gives one in X. -/
lemma deriv_of_two {u : ℝ → X} {v : X} {I : Set ℝ} {t}
    (h : HasDerivWithinAt (fun s => lift 2 (u s)) (lift 2 v) I t) :
    HasDerivWithinAt u v I t := by
  obtain ⟨C, _, hC⟩ := norm_le_lift (E := C3)
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun _ => hC _) ?_
  rw [← mul_zero C]
  exact (h.const_mul C).congr fun s => by
    rw [slope_def_module, slope_def_module, map_sub, map_smul, map_sub]

lemma deriv_carry (h : Local F) (u : X) (I : Set ℝ) (t) :
    HasDerivWithinAt (fun s => carry F s u)
      (carry F t (flowTerm (h.wind.wave t) u)) I t := by
  apply deriv_of_two
  simp only [carry_eq, lift_P]
  exact (HartleySpace.leray.hasFDerivAt.comp_hasDerivAt t (deriv_pull h u t)).hasDerivWithinAt

lemma tendsto_carry (h : Local F) {I : Set ℝ} {C : ℝ}
    (hc : ∀ s ∈ I, Stretch F s C)
    {u : ℝ → X} {v : X} {t} (hu : Tendsto u (𝓝[I] t) (𝓝 v)) :
    Tendsto (fun s => carry F s (u s)) (𝓝[I] t) (𝓝 (carry F t v)) := by
  obtain ⟨A, _, hA⟩ := carry_bound
  have h₁ : Tendsto (fun s => carry F s (u s - v)) (𝓝[I] t) (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hA h (hc s hs) _
    · simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hu).const_mul (A * C))
  simpa using h₁.add (deriv_carry h v I t).continuousWithinAt

/-- Differentiate through Leray pullback even on a time-varying wave.
Use linearity, continuity, uniform boundedness, and the result
on a fixed wave — no joint differentiability needed. -/
lemma deriv_carry_time (h : Local F) {I : Set ℝ} {C : ℝ}
    (hc : ∀ s ∈ I, Stretch F s C)
    {u : ℝ → X} {v : X} {t} (hu : HasDerivWithinAt u v I t) :
    HasDerivWithinAt (fun s => carry F s (u s))
      (carry F t (v + flowTerm (h.wind.wave t) (u t))) I t := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hu ⊢
  have hv := tendsto_carry h (fun s hs => hc s hs.1) hu
  rw [map_add]
  refine (hv.add (hasDerivWithinAt_iff_tendsto_slope.mp (deriv_carry h (u t) I t))).congr
    (fun s => ?_)
  simp [slope_def_module, ← smul_add]

def slow (ν : ℝ) (u : X) := ν • laplace u - transport u u

/-- Differentiating the solution after Leray pullback, the two
drift contributions cancel (since Leray pullback ignores the
gradient part), leaving only the slow terms. -/
lemma deriv_carried_solution (h : Local F) {ν T : ℝ} {f : X} (hl : Live ν (drift F) f T)
    (hν : 0 < ν) (hf : Solenoidal f) {C} (hc : ∀ s ∈ Icc 0 T, Stretch F s C)
    {t} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => carry F s (evolve ν (drift F) f s))
      (carry F t (slow ν (evolve ν (drift F) f t))) (Icc 0 T) t := by
  let u := evolve ν (drift F) f
  let d := h.wind.wave t
  have hv : HasDerivWithinAt u (force ν d (u t)) (Icc 0 T) t := by
    apply deriv_of_two
    simpa only [Function.comp_def, lower (show 2 ≤ 4 by decide)] using
      (HartleySpace.toWeight (.polynomial 2)).hasFDerivAt.comp_hasDerivWithinAt t
        (hl.deriv_force hν h.wind hf ht)
  have he : carry F t (force ν d (u t) + flowTerm d (u t)) = carry F t (slow ν (u t)) := by
    rw [force, map_add, map_sub, carry_P h, ← map_sub, ← map_add, flowTerm,
      add_assoc, sub_add, add_sub_cancel_right, slow]
  exact (deriv_carry_time h hc hv).congr_deriv he

/-! ## Convergence -/

lemma slow_bound (b : ℝ) {M} (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ ν ∈ Icc 0 b, ∀ u : X, ‖lift 4 u‖ ≤ M → ‖slow ν u‖ ≤ B := by
  obtain ⟨C, hc, h⟩ := transport_high le_rfl
  obtain ⟨A, ha, hA⟩ := norm_le_lift (E := C3)
  refine ⟨A * (b * M + C * M * M), fun ν hν u hu => ?_⟩
  refine (hA _).trans (mul_le_mul_of_nonneg_left ?_ ha)
  rw [slow, map_sub, map_smul, lift_laplace]
  refine (norm_sub_le ..).trans (add_le_add ?_ ((h u u).trans ?_))
  · rw [norm_smul, Real.norm_of_nonneg hν.1]
    exact mul_le_mul hν.2 ((HartleySpace.norm_coordLaplacian_le (by exact le_refl _) _).trans hu)
      (norm_nonneg _) (hν.1.trans hν.2)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left ((norm_lower (by decide) _).trans hu) hc)
      ((norm_lower (by decide : 3 ≤ 4) _).trans hu) (norm_nonneg _) (mul_nonneg hc hM)

lemma slot_time {t η : ℝ} (hp : 0 < η) (ht : t ∈ Icc 0 η) :
    t / η ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht.1 hp.le, (div_le_one hp).mpr ht.2⟩

lemma impulse_bound (h : Local F) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ η, 0 < η → ∀ t ∈ Icc 0 η,
      η * ‖lift 5 ((h.slot 0 η).wind.wave t)‖ ≤ H := by
  have hc : Continuous (fun t => lift 5 (h.wind.wave t)) := by
    have c := (h.wind.smooth_lift 4).continuous
    rw [funext (h.wind.liftDrift_eq 4)] at c
    exact c
  obtain ⟨H, hH⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨H, (norm_nonneg _).trans (hH 0 ⟨le_rfl, zero_le_one⟩),
    fun η hp t ht => ?_⟩
  have he : η • (h.slot 0 η).wind.wave t = h.wind.wave (t / η) := by
    apply Wave.ext
    intro x
    change η • ofRealVec ℂ ((F.slot 0 η).velocity t x) =
      ofRealVec ℂ (F.velocity (t / η) x)
    rw [F.velocity_slot, map_smul, sub_zero, sub_zero, smul_smul,
      mul_one_div_cancel hp.ne', one_smul]
  have := hH _ (slot_time hp ht)
  rwa [← he, map_smul, norm_smul, Real.norm_of_nonneg hp.le] at this

lemma stretch_slot {C} (hc : ∀ t ∈ Icc 0 1, Stretch F t C)
    {η} (hp : 0 < η) : ∀ t ∈ Icc 0 η, Stretch (F.slot 0 η) t C := by
  intro t ht x
  rw [Motion.D, F.slot_apply, sub_zero, sub_zero]
  exact hc _ (slot_time hp ht) x

/-- Compress a motion into a slot of duration `η`. The velocity at endpoint
is approximated by Leray pullback for the inverse particle map, uniformly
in viscosity on a compact positive interval, on any H⁴ ball.
Cf. Paper I lemma on rapid displacement, here on waves and in X. -/
public theorem rapid (F : Motion) (h : Local F) (hid : F 0 = id)
    (a b B ε : ℝ) (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ν ∈ Icc a b, ∀ f : X, Solenoidal f → ‖lift 4 f‖ ≤ B →
      Live ν (drift (F.slot 0 η)) f η ∧
        ‖evolve ν (drift (F.slot 0 η)) f η - carry F.symm 1 f‖ ≤ ε := by
  obtain ⟨H, hH, himp⟩ := impulse_bound h
  obtain ⟨M, hm, hen⟩ := energy_bound ha hH b B
  obtain ⟨A, hA, hcarr⟩ := carry_bound
  obtain ⟨N, hbnd⟩ := slow_bound b hm
  obtain ⟨C, hc⟩ := h.stretch
  obtain ⟨D, hd⟩ := h.symm.stretch
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), A * D * (A * C * N * η) ≤ ε :=
    (show Continuous (fun η => A * D * (A * C * N * η)) from by
      fun_prop).continuousWithinAt.eventually (ge_mem_nhds (by simpa using he))
  filter_upwards [self_mem_nhdsWithin, hen, hsmall] with η hp hb hs
  change 0 < η at hp
  intro ν hν f hf hy
  have hg := h.slot 0 η
  obtain ⟨hl, he'⟩ := hb ν hν hg.wind hg.wind_real.skew (himp η hp) f hf hy
  have ht : η ∈ Icc (0 : ℝ) η := ⟨hp.le, le_rfl⟩
  have hend : (F.slot 0 η).symm η = F.symm 1 := by simp [hp.ne']
  have hD : Stretch (F.slot 0 η).symm η D := stretch_slot hd hp η ht
  rw [← carry_congr hg.symm h.symm hend]
  refine ⟨hl, le_trans ?_ hs⟩
  have hC := stretch_slot hc hp
  have hn := ha.trans_le hν.1
  -- In moving coordinates the derivative is uniformly bounded:
  -- hence O(η) variation. Apply inverse Leray pullback at endpoint.
  have hv := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => deriv_carried_solution hg hl hn hf hC ht)
    (fun t ht => (hcarr hg (hC t ht) _).trans (mul_le_mul_of_nonneg_left
      (hbnd ν ⟨hn.le, hν.2⟩ _ (he' t ht)) (mul_nonneg hA.le (hC t ht).nonneg)))
    (left_mem_Icc.mpr hp.le) ht
  rw [carry_id hg (t := 0) (by simp [hid]), hg.wind.evolve_zero hn, (sol_iff f).mp hf,
    sub_zero, Real.norm_of_nonneg hp.le] at hv
  have hz := (hcarr hg.symm hD _).trans (mul_le_mul_of_nonneg_left hv
    (mul_nonneg hA.le hD.nonneg))
  rwa [map_sub, carry_cancel hg, (sol_iff _).mp (hl.solenoidal hn hg.wind hf)] at hz

end VorticityPreparation.ClosedMotion

end

end OAI.MathematicalPhysics.NavierStokes
