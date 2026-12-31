module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.ODE.CompleteFlow.DerivativeBounds
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.Analysis.VectorCalculus.DifferentialOperators
import OAI.Analysis.Calculus.JetBounds.Basic
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Incompressible ODEs as motions

Velocity of a motion is automatically complete, and recovers the motion by
integration. Conversely, complete smooth solenoidal velocities give motions.
Quantitative bounds on joint displacement jets under smallness of velocity or linear stability.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section
namespace VolumePreserving

open Set Function
open scoped FastNormed ContDiff

section

variable {d : ℕ} {I : Set ℝ} {v : ℝ → V d → V d} {k : ℕ∞ω} {s t : ℝ}

/-- Liouville formula. -/
theorem CompleteVelocity.flow_det (hv : CompleteVelocity k v I) (hs : s ∈ I) (ht : t ∈ I) (x : V d) :
    (fderiv ℝ (flow v s t) x).det =
      Real.exp (∫ r in s..t, coordDivergence (v r) (flow v s r x)) := by
  let c := fun r => coordDivergence (v r) (flow v s r x)
  have hc : ContinuousOn c I :=
    (mtraceCLM ℝ).continuous.comp_continuousOn
      (hv.lin_cont (hv.solves hs x).continuousOn)
  have H := vc_linear hv.ord (hc.smul (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ)))
  refine H.unique (γ := fun t => (fderiv ℝ (flow v s t) x).det)
    (η := fun t => Real.exp (∫ r in s..t, c r)) ?_ ?_ hs ?_ ht
  · exact fun r hr => hasDerivWithinAt_det_mul (hv.flow_fderiv_deriv hs hr x)
  · intro r hr
    change HasDerivWithinAt _ (c r * Real.exp _) _ _
    rw [mul_comm]
    exact (hasDerivWithinAt_primitive hv.ord hc hs hr).exp
  · rw [intervalIntegral.integral_same, Real.exp_zero, flow_self, fderiv_id]
    exact LinearMap.det_id

theorem CompleteVelocity.flow_det_one (hv : CompleteVelocity k v I)
    (hd : ∀ t ∈ I, ∀ x, coordDivergence (v t) x = 0)
    (hs : s ∈ I) (ht : t ∈ I) (x : V d) :
    (fderiv ℝ (flow v s t) x).det = 1 := by
  have h : EqOn (fun r => coordDivergence (v r) (flow v s r x)) (fun _ => 0) (uIcc s t) :=
    fun _ hr => hd _ (hv.ord.uIcc_subset hs ht hr) _
  rw [CompleteVelocity.flow_det hv hs ht, intervalIntegral.integral_congr h]
  simp

end

namespace Motion
variable {F : Motion} {s : ℝ}

theorem vc (F : Motion) : CompleteVelocity ∞ F.velocity univ := by
  apply CompleteVelocity.of_exists (by simp) le_rfl ordConnected_univ
    (cxOn_of_contDiff F.smooth_velocity)
  intro s _ x
  refine ⟨fun t => F t (F.symm s x), ?_, F.apply_symm_apply s x⟩
  exact fun t _ => (F.hasDerivAt t _).hasDerivWithinAt

theorem flow_velocity_apply (F : Motion) (s t : ℝ) (x : R3) :
    flow F.velocity s t (F s x) = F t x :=
  F.vc.flow_eq (mem_univ s) (mem_univ t)
    (γ := fun t => F t x) (fun t _ => (F.hasDerivAt t x).hasDerivWithinAt)

theorem flow_velocity (F : Motion) (s t : ℝ) (x : R3) :
    flow F.velocity s t x = F t (F.symm s x) := by
  simpa using F.flow_velocity_apply s t (F.symm s x)

theorem eq_flow (hi : F s = id) (t : ℝ) :
    F t = flow F.velocity s t := by
  funext x
  simpa only [hi, id_eq] using (F.flow_velocity_apply s t x).symm

theorem velocity_eq {v : ℝ → R3 → R3}
    (h : ∀ t x, HasDerivAt (fun r => F r x) (v t (F t x)) t) :
    F.velocity = v := by
  funext t y
  obtain ⟨x, rfl⟩ := (F.bijective t).2 y
  exact (F.hasDerivAt t x).unique (h t x)

lemma constant_of_velocity_zero {s t : ℝ}
    (h : ∀ r ∈ uIcc s t, ∀ x, F.velocity r x = 0) :
    F t = F s := by
  funext x
  rw [← F.flow_velocity_apply s t]
  exact F.vc.flow_fixed (mem_univ _) (mem_univ _) (fun r hr => h r hr _)

lemma isMove_of_velocity (hi : F 0 = id)
    (h : ∀ t ∉ Icc (0 : ℝ) 1, ∀ x, F.velocity t x = 0) :
    F.IsMove := by
  have hc (x) : Continuous (fun r => F.velocity r x) :=
    F.smooth_velocity.continuous.comp (continuous_id.prodMk continuous_const)
  constructor
  · intro t ht
    rw [← hi]
    apply constant_of_velocity_zero
    rw [uIcc_of_ge ht]
    intro r hr x
    have hh : EqOn (fun s => F.velocity s x) (fun _ => 0) (Iio 0) :=
      fun s hs => h s (fun g => not_le_of_gt hs g.1) x
    exact hh.closure (hc x) continuous_const (by simpa using hr.2)
  · intro t ht
    apply constant_of_velocity_zero
    rw [uIcc_of_le ht]
    intro r hr x
    have hh : EqOn (fun s => F.velocity s x) (fun _ => 0) (Ioi 1) :=
      fun s hs => h s (fun g => not_le_of_gt hs g.2) x
    exact hh.closure (hc x) continuous_const (by simpa using hr.1)

lemma supportedIn_of_velocity {S : Set R3} {s : ℝ} (hi : F s = id)
    (h : ∀ t, ∀ x ∉ S, F.velocity t x = 0) :
    F.SupportedIn S := by
  intro t x hx
  rw [eq_flow hi]
  exact F.vc.flow_fixed (mem_univ _) (mem_univ _) (fun _ _ => h _ _ hx)

/-- Flow motion starting at time zero. -/
def ofFlow {v : ℝ → R3 → R3} (hv : CompleteVelocity ∞ v univ)
    (hc : ContDiff ℝ ∞ (uncurry v)) (hd : ∀ t x, coordDivergence (v t) x = 0) : Motion where
  toFun := flow v 0
  invFun := fun t => flow v t 0
  left_inv _ := hv.flow_cancel (mem_univ _) (mem_univ _)
  right_inv _ := hv.flow_cancel (mem_univ _) (mem_univ _)
  smooth := (hv.flow_joint_univ hc).comp (contDiff_const.prodMk contDiff_id)
  smooth_inv := (hv.flow_joint_univ hc).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  det _ := CompleteVelocity.flow_det_one hv (fun t _ => hd t) (mem_univ _) (mem_univ _)

section
variable {v : ℝ → R3 → R3} (hv : CompleteVelocity ∞ v univ)
    (hc : ContDiff ℝ ∞ (uncurry v)) (hd : ∀ t x, coordDivergence (v t) x = 0)

@[simp] theorem ofFlow_zero : ofFlow hv hc hd 0 = id :=
  flow_self ..

@[simp] theorem velocity_ofFlow : (ofFlow hv hc hd).velocity = v :=
  velocity_eq (fun _ _ => (hv.flow_deriv (mem_univ _) (mem_univ _) _).hasDerivAt Filter.univ_mem)

theorem exists_velocity (hv : CompleteVelocity ∞ v univ)
    (hc : ContDiff ℝ ∞ (uncurry v)) (hd : ∀ t x, coordDivergence (v t) x = 0) :
    ∃ F : Motion, F 0 = id ∧ F.velocity = v :=
  ⟨_, ofFlow_zero hv hc hd, velocity_ofFlow ..⟩

end
end Motion

theorem Motion.exists_velocity_supported {v : ℝ → R3 → R3} {K : Set R3}
    (hc : ContDiff ℝ ∞ (uncurry v)) (hd : ∀ t x, coordDivergence (v t) x = 0) (hK : IsCompact K)
    (hb : ∀ t, ∀ x ∉ K, v t x = 0) :
    ∃ F : Motion, F 0 = id ∧ F.velocity = v ∧ F.SupportedIn K := by
  obtain ⟨F, hi, hv⟩ := Motion.exists_velocity
    (CompleteVelocity.of_support (by simp) le_rfl ordConnected_univ
    (cxOn_of_contDiff hc) hK (fun t _ => hb t)) hc hd
  exact ⟨F, hi, hv, supportedIn_of_velocity hi (by rw [hv]; exact hb)⟩

theorem Motion.exists_autonomous {v : R3 → R3}
    (hc : ContDiff ℝ ∞ v) (hd : ∀ x, coordDivergence v x = 0) (hK : HasCompactSupport v) :
    ∃ F : Motion, F 0 = id ∧ F.velocity = (fun _ => v) ∧ F.SupportedIn (tsupport v) :=
  Motion.exists_velocity_supported (hc.comp contDiff_snd) (fun _ => hd) hK
    (fun _ _ hx => image_eq_zero_of_notMem_tsupport hx)

end VolumePreserving

/-! ## Quantitative estimates -/

namespace VolumePreserving.Motion

open Function Set Filter
open scoped FastNormed ContDiff Topology

variable {F : Motion} {k : ℕ} {σ r R P M : ℝ}

lemma eq_flow_symm {a} (hi : F a = id) (t : ℝ) : F.symm t = flow F.velocity t a := by
  funext x
  rw [flow_velocity, hi]
  rfl

local notation "I" => Icc (0 : ℝ) 1

lemma IsMove.jetNorm_disp_global (hm : F.IsMove) (hr : 0 ≤ r)
    (h : JetBoundOn k σ r F.disp (I ×ˢ univ) M) (z : ℝ × R3) :
    JetBoundAt k σ r F.disp z M := by
  rcases lt_or_ge z.1 0 with h0 | h0
  · apply (JetBoundAt.zero.weaken
      (h (0, z.2) ⟨left_mem_Icc.mpr zero_le_one, mem_univ z.2⟩).nonneg).congr
    filter_upwards [continuousAt_fst.eventually (ge_mem_nhds h0)] with y hy
    simp [disp, hm.start y.1 hy]
  rcases le_or_gt z.1 1 with h1 | h1
  · exact h z ⟨⟨h0, h1⟩, trivial⟩
  have j := (h (1, z.2) ⟨right_mem_Icc.mpr zero_le_one, trivial⟩).slice_right
  let L := ContinuousLinearMap.snd ℝ ℝ R3
  have hL : ‖L‖ * r ≤ r := mul_le_of_le_one_left hr (ContinuousLinearMap.norm_snd_le ..)
  have J : JetBoundAt k σ r (fun x : ℝ × R3 => F.disp (1, x.2)) z M :=
    JetBoundAt.precomp L (z := z) j hL
  refine J.congr ?_
  filter_upwards [continuousAt_fst.eventually (le_mem_nhds h1)] with y hy
  simp [disp, hm.stop y.1 hy]

local notation "Z" => ℝ × ℝ × R3

lemma IsMove.jetNorm_both (hm : F.IsMove) (hr : 0 ≤ r)
    (h : ∀ a ∈ I, ∀ b ∈ I, ∀ x, JetBoundAt k σ r
      (fun p : Z => flow F.velocity p.1 p.2.1 p.2.2 - p.2.2) (a, b, x) M)
    (z : ℝ × R3) :
    JetBoundAt k σ r F.disp z M ∧ JetBoundAt k σ r F.symm.disp z M := by
  have hi := hm.start 0 le_rfl
  have hs : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  refine ⟨hm.jetNorm_disp_global hr ?_ z, hm.symm.jetNorm_disp_global hr ?_ z⟩
  · intro y hy
    unfold disp
    simp_rw [eq_flow hi]
    exact (h 0 hs _ hy.1 y.2).slice_right
  · intro y hy
    unfold disp
    simp_rw [eq_flow_symm hi]
    let L : ℝ × R3 →L[ℝ] Z := (ContinuousLinearMap.fst ..).prod
      (ContinuousLinearMap.prod 0 (ContinuousLinearMap.snd ..))
    have hn : ‖L‖ ≤ 1 := by simp [L, ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact JetBoundAt.precomp L (z := y) (h _ hy.1 0 hs y.2) (mul_le_of_le_one_left hr hn)

private lemma dist_unit {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : |b - a| ≤ 1 :=
  abs_sub_le_iff.mpr ⟨by linarith [hb.2, ha.1], by linarith [ha.2, hb.1]⟩

theorem IsMove.jetNorm_disp_small (hm : F.IsMove) (hR : 0 < R) (hr : R ≤ 1)
    (h : JetBoundOn k σ R (uncurry F.velocity) (I ×ˢ univ) M)
    (hs : M < R / 6) (z : ℝ × R3) :
    JetBoundAt k σ (R / 2) F.disp z (3 * M) ∧ JetBoundAt k σ (R / 2) F.symm.disp z (3 * M) := by
  apply hm.jetNorm_both (by positivity)
  intro a ha b hb x
  have hM := (h (a, x) ⟨ha, trivial⟩).nonneg
  have he : (|b - a| + 2 * R) * M ≤ 3 * M := by gcongr; linarith [dist_unit ha hb]
  exact (F.vc.jetNorm_disp_joint_short F.smooth_velocity (nat_le_infty _) hR.le
    (fun t ht => h _ ⟨ordConnected_Icc.uIcc_subset ha hb ht, trivial⟩)
    (by linarith)).weaken he

/-- Given a Jacobian bound one can upgrade velocity cost to motion cost. -/
theorem IsMove.bound_of_stable (hm : F.IsMove) (hP : 2 ≤ P)
    (h : ∀ k, JetBoundOn k 2 P⁻¹ (uncurry F.velocity) (I ×ˢ univ) P)
    (hj : ∀ s ∈ I, ∀ t ∈ I, ∀ x, ‖fderiv ℝ (flow F.velocity s t) x‖ ≤ P) :
    F.Bound (P^27) := by
  have hp : 1 ≤ P := by linarith
  suffices ∀ k z, JetBoundAt k 2 (1 / P^27) F.disp z (P^27) ∧
      JetBoundAt k 2 (1 / P^27) F.symm.disp z (P^27) from
    ⟨one_le_pow₀ hp, fun k z => (this k z).1, fun k z => (this k z).2⟩
  intro k z
  rw [one_div]
  apply hm.jetNorm_both (by positivity)
  intro a ha b hb x
  have sub := ordConnected_Icc.uIcc_subset ha hb
  exact (F.vc.jetNorm_disp_joint F.smooth_velocity (nat_le_infty k)
    hP ((dist_unit ha hb).trans hp) (fun _ ht => h k _ ⟨sub ht, trivial⟩)
    (fun _ ht _ hs => hj _ (sub (uIcc_subset_uIcc_left ht hs)) _ (sub ht) _)).weaken
    (pow_le_pow_right₀ hp (by decide))

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
