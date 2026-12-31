module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarFrameAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalRoughAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarTrace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Attaching a frame

Here we work in the far model, with a patch into an ambient manifold.
See `FrameAPI`. Using the trace, transport and roundness calculations, we
construct edge charts with the required bounds and verify the geometric
frame conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter Topology _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ### The Bondi clock -/

section
namespace Sky

open _root_.Set _root_.Filter Topology MeasureTheory

attribute [local irreducible] CdWithinAt

private theorem cd_integral {m : ℕ} {M : Mfd m} (rm : Reg M 2) {a b : M → ℝ} {r : M × ℝ → ℝ} {x : M}
    (ha : CdAt M line 2 a x) (hb : CdAt M line 2 b x)
    (hr : ∀ t ∈ uIcc (a x) (b x), CdAt (M ×ᵐ line) line 2 r (x, t)) :
    CdAt M line 2 (fun y => ∫ t in a y..b y, r (y, t)) x := by
  let e := M.chart x
  have xe : x ∈ e.source := M.mem x
  have aux (f : M → ℝ) :
      CdAt M line 2 f x ↔ ContDiffAt ℝ 2 (f ∘ e.symm) (e x) :=
    (cdAt_iff_source (rm.isChart x) xe).trans (cdAt_iff_contDiffAt (flat m) line)
  refine (aux _).mpr <| ((aux a).mp ha).integral ((aux b).mp hb)
    (r₀ := r ∘ Prod.map e.symm id) ?_ (by simp)
  intro t ht
  apply (cdAt_iff_contDiffAt (flat m ×ᵐ line) line).mp
  refine CdAt.comp _ ?_ (CdAt.prodMap _ ?_ (reg_line _))
  · simp only [Prod.map_apply, Function.comp_apply, id_eq, e.left_inv xe] at ht ⊢
    exact hr t ht
  · exact cdAt_chart_symm (rm x) xe

variable {N : Mfd 4}

/-- Regularity and uniform two-sided bounds for the Bondi lapse. -/
structure LapseOk (F : Sky N) : Prop where
  cd : ∀ p ∈ F.dom, CdAt (line ×ᵐ sph 2) line 2 F.lapse p
  bound : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ F.dom, F.lapse p ∈ Icc C⁻¹ C

namespace LapseOk
variable {F : Sky N}

private theorem base (F : Sky N) : F.top - 1 < F.top := sub_lt_self _ zero_lt_one

theorem pos (h : F.LapseOk) : ∀ p ∈ F.dom, 0 < F.lapse p := by
  obtain ⟨_, hC, h⟩ := h.bound
  exact fun p hp => (inv_pos.mpr hC).trans_le (h p hp).1

theorem cd_bondi (h : F.LapseOk) :
    ∀ p ∈ F.dom, CdAt (line ×ᵐ sph 2) line 2 F.bondi p := by
  intro p hp
  let z : ((line ×ᵐ sph 2) ×ᵐ line) → line ×ᵐ sph 2 := fun p => (p.2, p.1.2)
  refine cd_integral (reg_line.prod (sph.reg 2 2)) (a := fun _ => F.top - 1) (b := Prod.fst)
    (r := F.lapse ∘ z)
    cdAt_const (cd_fst reg_line p) ?_
  intro t ht
  have hz : CdAt ((line ×ᵐ sph 2) ×ᵐ line) (line ×ᵐ sph 2) 2 z (p, t) :=
    (cd_snd reg_line _).prodMk (cd_fst (reg_line.prod (sph.reg 2 2)) _).snd
  have hzt : z (p, t) ∈ F.dom := ht.2.trans_lt (max_lt (base F) hp)
  exact (h.cd _ hzt).comp (f := z) (p, t) hz

private theorem cont (h : F.LapseOk) (θ : sph 2) :
    ContinuousOn (fun t => F.lapse (t, θ)) (Iio F.top) := by
  intro t ht
  exact ((h.cd (t, θ) ht).continuousAt.comp
    (f := fun t => (t, θ)) (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt

private theorem integrable (h : F.LapseOk) (θ : sph 2)
    {a b : ℝ} (ha : a < F.top) (hb : b < F.top) :
    IntervalIntegrable (fun t => F.lapse (t, θ)) volume a b :=
  ((h.cont θ).mono (show uIcc a b ⊆ Iio F.top from
    fun _ ht => ht.2.trans_lt (max_lt ha hb))).intervalIntegrable

theorem deriv_bondi (h : F.LapseOk) :
    ∀ p ∈ F.dom, HasDerivAt (fun u => F.bondi (u, p.2)) (F.lapse p) p.1 :=
  fun p hp => intervalIntegral.integral_hasDerivAt_right
    (h.integrable p.2 (base F) hp)
    ((h.cont p.2).stronglyMeasurableAtFilter isOpen_Iio _ hp)
    ((h.cont p.2).continuousAt (Iio_mem_nhds hp))

theorem bondi_bounds (h : F.LapseOk) : ∃ C, 0 < C ∧ ∀ ⦃u v⦄, u ≤ v → v < F.top → ∀ θ,
    F.bondi (v, θ) - F.bondi (u, θ) ∈ Icc (C⁻¹ * (v - u)) (C * (v - u)) := by
  obtain ⟨C, hC, hf⟩ := h.bound
  refine ⟨C, hC, ?_⟩
  intro u v huv hv θ
  have hu := huv.trans_lt hv
  have eq (c : ℝ) : c * (v - u) = ∫ _ in u..v, c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  unfold bondi
  dsimp only
  rw [eq, eq, intervalIntegral.integral_interval_sub_left
    (h.integrable θ (base F) hv) (h.integrable θ (base F) hu)]
  constructor
  · exact intervalIntegral.integral_mono_on huv intervalIntegrable_const
      (h.integrable θ hu hv) (fun t ht => (hf (t, θ) (ht.2.trans_lt hv)).1)
  · exact intervalIntegral.integral_mono_on huv
      (h.integrable θ hu hv) intervalIntegrable_const
      (fun t ht => (hf (t, θ) (ht.2.trans_lt hv)).2)

theorem bondi_Iio (h : F.LapseOk) {v} (hv : v < F.top) (θ : sph 2) :
    (fun u => F.bondi (u, θ)) '' Iio v = Iio (F.bondi (v, θ)) := by
  let f := fun t => F.bondi (t, θ)
  obtain ⟨C, hC, hb⟩ := h.bondi_bounds
  have est (a) (ha : a ≤ v) : C⁻¹ * (v - a) ≤ f v - f a := (hb ha hv θ).1
  apply Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact sub_pos.mp ((mul_pos (inv_pos.mpr hC) (sub_pos.mpr ha)).trans_le
      (est a (le_of_lt ha)))
  · intro y hy
    change y < f v at hy
    let a := v - C * (f v - y)
    have ha : a ≤ v := sub_le_self _ (mul_pos hC (sub_pos.mpr hy)).le
    have hay := est a ha
    rw [show v - a = C * (f v - y) from sub_sub_cancel _ _,
      inv_mul_cancel_left₀ hC.ne'] at hay
    have cont : ContinuousOn f (Icc a v) := fun t ht =>
      (h.deriv_bondi (t, θ) (ht.2.trans_lt hv)).continuousAt.continuousWithinAt
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Ico ha cont
      (show y ∈ Ico (f a) (f v) from ⟨(sub_le_sub_iff_left _).mp hay, hy⟩)
    exact ⟨u, hu.2, hu'⟩

end LapseOk
end Sky
end

namespace Far

open Sky

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt
open SkyChart

variable {M : Mfd 4}

namespace SkyChart
open scoped _root_.ContDiff

private theorem exists_chart {f : V 4 → M} {x : V 4} {n : ℕ∞ω} (hn : 1 ≤ n) (hn' : n ≠ ∞)
    (hM : Reg M n) (hf : CdAt (flat 4) M n f x)
    (hd : (jac (flat 4) M f x).det ≠ 0)
    {P : V 4 → Prop} (hp : ∀ᶠ z in 𝓝 x, P z) :
    ∃ c : OpenPartialHomeomorph M (V 4), IsChart M n c ∧
      (c.symm : V 4 → M) = f ∧ x ∈ c.target ∧ ∀ z ∈ c.target, P z := by
  obtain ⟨e, hx, rfl, he⟩ := hf.local_inverse' hn hd
  let S := {z | P z ∧ CdAt (flat 4) M n e z ∧ CdAt M (flat 4) n e.symm (e z)}
  have hs : x ∈ interior S :=
    mem_interior_iff_mem_nhds.mpr (hp.and ((hf.eventually reg_flat hM hn').and
      (hf.continuousAt.eventually (he.eventually hM reg_flat hn'))))
  refine ⟨(e.restr S).symm, ⟨?_, ?_⟩, rfl, ⟨hx, hs⟩,
    fun _ hz => (interior_subset hz.2).1⟩
  · intro y hy
    have h : e.symm y ∈ S := interior_subset hy.2
    have h := h.2.2
    rw [e.right_inv hy.1] at h
    exact h.cdWithinAt
  · intro z hz
    have h : z ∈ S := interior_subset hz.2
    exact h.2.1.cdWithinAt

/-- Pointwise identification with the model. -/
structure PatchAt (h : V 4 → Mat 4 4) (hM : Lor M) (j : V 4 → M) (x : V 4) : Prop where
  cd : CdAt (flat 4) M 3 j x
  det : (jac (flat 4) M j x).det ≠ 0
  cone : ((hM.cone (j x)).pull (jac (flat 4) M j x)) = (farLor h).cone x

private theorem model_chart {h : V 4 → Mat 4 4} {hM : Lor M} {j : V 4 → M}
    {z : V 4} {ψ : V 4 → V 4} {n : ℕ∞ω} (hn : 1 ≤ n) (hn' : n ≤ 3)
    (hreg : Reg M 3) (hc : ContDiffAt ℝ n ψ z)
    (hd : (jacmat ψ z).det ≠ 0)
    {P : V 4 → Prop} (hp : ∀ᶠ w in 𝓝 z, PatchAt h hM j (ψ w) ∧ P w) :
    ∃ c : OpenPartialHomeomorph M (V 4), IsChart M n c ∧ j (ψ z) ∈ c.source ∧
      c (j (ψ z)) = z ∧ (c.symm : V 4 → M) = j ∘ ψ ∧ ∀ w ∈ c.target, P w ∧
      (hM.inChart c).cone w = ((farLor h).cone (ψ w)).pull (jacmat ψ w) := by
  have hnFin : n ≠ ∞ := (hn'.trans_lt (by decide)).ne
  have h₁ := hn.trans hn'
  have hf := cdAt_flat_iff.mpr hc
  have hj := hp.self_of_nhds.1
  have hdet : (jac (flat 4) M (j ∘ ψ) z).det ≠ 0 := by
    rw [postJac (hf.of_le hn) (hj.cd.of_le h₁), Matrix.det_mul]
    exact mul_ne_zero hj.det hd
  obtain ⟨c,hc,e,hz,ht⟩ := exists_chart hn hnFin (hreg.of_le hn')
    (postCd hf (hj.cd.of_le hn')) hdet (hp.and (hf.eventually reg_flat reg_flat hnFin))
  have e₀ : c.symm z = j (ψ z) := congrFun e z
  refine ⟨c,hc, e₀ ▸ c.map_target hz, by rw [← e₀, c.right_inv hz], e, fun w hw => ?_⟩
  obtain ⟨⟨hj,hp⟩,hf⟩ := ht w hw
  refine ⟨hp,?_⟩
  change ((hM.cone (c.symm w)).pull (jac (flat 4) M c.symm w)) = _
  rw [e, postJac (hf.of_le hn) (hj.cd.of_le h₁), Function.comp_apply, Cone.pull_mul, hj.cone]
  rfl

end SkyChart

namespace FramePatch
variable {h : V 4 → Mat 4 4} {T c : ℝ} {j : OpenPartialHomeomorph (V 4) M}
  {g hM : Lor M} {Ω : M → ℝ} {P D : Set M}

theorem chart_prop (hj : FramePatch h T c j g hM Ω P D)
    {x : V 4} (hx : x ∈ face T) :
    ∀ᶠ z in 𝓝 x, PatchAt h hM j z ∧ z ∈ j.source ∧ Ω (j z) = y z / c ∧
      (j z ∈ D ↔ 0 ≤ Ω (j z)) ∧ (j z ∈ P ↔ 0 < Ω (j z)) := by
  have hs := hj.source hx
  have hy : j x ∈ D \ P := hj.image ▸ mem_image_of_mem j hx
  filter_upwards [hj.iso x hx, j.open_source.mem_nhds hs,
    (j.continuousAt hs).eventually (hj.local_mem _ hy.1)] with z hz hs hm
  exact ⟨⟨hz.1,hz.2.1,hz.2.2.1⟩,hs,hz.2.2.2,hm⟩

end FramePatch

/-! ### Strong regularity up to Scri -/

namespace BoundaryJet
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x y z : V 4} {r C : ℝ} {F : V 4 → E}

private def halfBall (z : V 4) (r : ℝ) : Set (V 4) :=
  ball z r ∩ {x | 0 < x 0}

private theorem convex_halfBall : Convex ℝ (halfBall z r) :=
  (convex_ball z r).inter (convex_halfSpace_gt (LinearMap.proj 0).isLinear 0)

private theorem open_halfBall : IsOpen (halfBall z r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))

/-- Travel towards a higher comparison point, using a quadratic parameter. -/
private theorem path
    (hF : ∀ x ∈ halfBall z r, DifferentiableAt ℝ F x ∧ √(x 0) * ‖fderiv ℝ F x‖ ≤ C)
    (hx : x ∈ halfBall z r) (hy : y ∈ halfBall z r)
    {d : ℝ} (hd : 0 < d) (hdy : d ≤ y 0) (hxy : ‖y - x‖ ≤ 2 * d) :
    ‖F y - F x‖ ≤ 4 * C * √d := by
  let p (t : ℝ) := x + t^2 • (y-x)
  let v (t : ℝ) := (2 * t) • (y-x)
  have hp (t) (ht : t ∈ Icc 0 1) : p t ∈ halfBall z r ∧ t * √d ≤ √(p t 0) := by
    have ha : 0 ≤ 1 - t^2 := by nlinarith only [ht.1, ht.2]
    have e : p t = (1 - t^2) • x + t^2 • y := by
      rw [sub_smul, one_smul, sub_add]
      unfold p
      rw [smul_sub]; abel
    rw [e]
    refine ⟨convex_halfBall hx hy ha (sq_nonneg _) (by ring), ?_⟩
    apply Real.le_sqrt_of_sq_le
    change _ ≤ (1 - t^2) * x 0 + t^2 * y 0
    rw [mul_pow, Real.sq_sqrt hd.le]
    exact (mul_le_mul_of_nonneg_left hdy (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg ha hx.2.le))
  have hv (t : ℝ) : HasDerivAt p (v t) t := by
    simpa [p,v] using (((hasDerivAt_id' t).pow 2).smul_const (y-x)).const_add x
  have h : ‖(F ∘ p) 1 - (F ∘ p) 0‖ ≤ 4 * C * √d := by
    refine norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => ((hF _ (hp t ht).1).1.hasFDerivAt.comp_hasDerivAt t
        (hv t)).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨hm,hq⟩ := hp t ⟨ht.1,ht.2.le⟩
    have he : t * √d * ‖fderiv ℝ F (p t)‖ ≤ C :=
      (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (hF _ hm).2
    refine ((fderiv ℝ F (p t)).le_opNorm (v t)).trans ?_
    have ht : 0 ≤ 2*t := mul_nonneg (by norm_num) ht.1
    unfold v
    rw [norm_smul, Real.norm_of_nonneg ht]
    calc
      _ ≤ ‖fderiv ℝ F (p t)‖ * (2*t * (2*d)) := by gcongr
      _ = 4 * (t * √d * ‖fderiv ℝ F (p t)‖) * √d := by
        linear_combination -4*t*‖fderiv ℝ F (p t)‖ * Real.sq_sqrt hd.le
      _ ≤ _ := by gcongr
  simpa [p] using h

private theorem pair
    (hF : ∀ x ∈ halfBall z (3*r), DifferentiableAt ℝ F x ∧ √(x 0) * ‖fderiv ℝ F x‖ ≤ C)
    (hx : x ∈ halfBall z r) (hy : y ∈ halfBall z r) :
    ‖F x - F y‖ ≤ 8 * C * √‖x-y‖ := by
  rcases eq_or_ne x y with rfl|hne
  · simp
  let d := ‖x-y‖
  let p := x + tx d 0
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hx' : dist x z < r := hx.1
  have hy' : dist y z < r := hy.1
  have hpx : ‖p-x‖ = d := by
    rw [show p - x = tx d 0 from add_sub_cancel_left _ _, norm_tx,
      norm_zero, Real.norm_of_nonneg hd.le, max_eq_left hd.le]
  have hd' : d < r + r :=
    (dist_eq_norm x y).symm.trans_lt
      ((dist_triangle_right x y z).trans_lt (add_lt_add hx' hy'))
  have hp : d ≤ p 0 := le_add_of_nonneg_left hx.2.le
  have hm : p ∈ halfBall z (3*r) :=
    ⟨(dist_triangle p x z).trans_lt (by
      rw [dist_eq_norm p x, hpx]; linarith only [hd',hx']), hd.trans_le hp⟩
  have hs : halfBall z r ⊆ halfBall z (3*r) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith only [hd,hd']))
  have hpy : ‖p-y‖ ≤ 2*d :=
    (norm_sub_le_norm_sub_add_norm_sub p x y).trans_eq (by rw [hpx,two_mul])
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F p) _).trans ?_
  rw [norm_sub_rev (F x)]
  refine (add_le_add (path hF (hs hx) hm hd hp ?_) (path hF (hs hy) hm hd hp hpy)).trans_eq ?_
  · rw [hpx]; linarith only [hd]
  · change _ = 8 * C * √d; ring

@[expose] public def UpTo (F : V 4 → E) (S : Set (V 4)) : Prop :=
  ∃ A : V 4 → V 4 →L[ℝ] E, (∀ x ∈ S, HasFDerivWithinAt F (A x) S x) ∧
    ∃ C, ∀ x ∈ S, ∀ y ∈ S, ‖A x - A y‖ ≤ C * √‖x-y‖

private theorem UpTo.restrict {S T : Set (V 4)} {G : V 4 → E}
    (h : UpTo F S) (hs : T ⊆ S) (he : EqOn G F T) :
    UpTo G T := by
  obtain ⟨A,hA,C,hC⟩ := h
  exact ⟨A, fun x hx => ((hA x (hs hx)).mono hs).congr he (he hx),
    C, fun x hx y hy => hC x (hs hx) y (hs hy)⟩

variable [CompleteSpace E]

private theorem on_closure {S : Set (V 4)}
    (ho : IsOpen S) (hc : Convex ℝ S)
    (hd : DifferentiableOn ℝ F S) (hcont : ∀ x ∈ closure S, ContinuousAt F x)
    (hb : ∀ x ∈ S, ∀ y ∈ S, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ C * √‖x-y‖) :
    UpTo F (closure S) := by
  let A x := limUnder (𝓝[S] x) (fderiv ℝ F)
  have hn {x} := @mem_closure_iff_nhdsWithin_neBot _ _ x S
  have hp (x y) : ∀ᶠ p in 𝓝[S] x ×ˢ 𝓝[S] y,
      ‖fderiv ℝ F p.1 - fderiv ℝ F p.2‖ ≤ C * √‖p.1-p.2‖ :=
    mem_of_superset (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)
      fun _ hp => hb _ hp.1 _ hp.2
  have ht (x y) : Tendsto (fun p => C * √‖p.1-p.2‖) (𝓝[S] x ×ˢ 𝓝[S] y)
      (𝓝 (C * √‖x-y‖)) :=
    ((tendsto_fst.mono_right nhdsWithin_le_nhds).sub
      (tendsto_snd.mono_right nhdsWithin_le_nhds)).norm.sqrt.const_mul C
  have ha (x) (hx : x ∈ closure S) : Tendsto (fderiv ℝ F) (𝓝[S] x) (𝓝 (A x)) := by
    suffices Cauchy (map (fderiv ℝ F) (𝓝[S] x)) from this.le_nhds_lim
    refine cauchy_map_iff.mpr ⟨hn.mp hx, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩
    have h0 := ht x x
    rw [sub_self, norm_zero, Real.sqrt_zero, mul_zero] at h0
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
      ((hp x x).mono fun _ h => (dist_eq_norm ..).le.trans h) h0
  refine ⟨A, fun x hx => hasFDerivWithinAt_closure_of_tendsto_fderiv hd hc ho
    (fun x hx => (hcont x hx).continuousWithinAt) (ha x hx), C, ?_⟩
  intro x hx y hy
  have h₁ := hn.mp hx
  have h₂ := hn.mp hy
  exact le_of_tendsto_of_tendsto
    (((ha x hx).comp tendsto_fst).sub ((ha y hy).comp tendsto_snd)).norm
    (ht x y) (hp x y)

private theorem of_second
    (h : ∀ᶠ x in 𝓝 z, ContinuousAt F x ∧ (0 < x 0 →
      ContDiffAt ℝ 2 F x ∧ √(x 0) * ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C)) :
    ∃ S, UpTo F S ∧ ∀ᶠ x in 𝓝 z, 0 ≤ x 0 → x ∈ S := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp h
  let r := R / 3
  have hr : 0 < r := by unfold r; positivity
  have hs : closure (halfBall z r) ⊆ ball z R :=
    (closure_mono inter_subset_left).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by unfold r; linarith)))
  refine ⟨closure (halfBall z r), on_closure (C := 8*C) open_halfBall convex_halfBall
    (fun x hx => (((h (hs (subset_closure hx))).2 hx.2).1.differentiableAt
      (by norm_num)).differentiableWithinAt)
    (fun _ hx => (h (hs hx)).1) (fun x hx y hy => pair ?_ hx hy), ?_⟩
  · rw [show 3*r = R by unfold r; ring]
    intro w hw
    have ⟨hd,hb⟩ := (h hw.1).2 hw.2
    exact ⟨(hd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero,hb⟩
  · filter_upwards [ball_mem_nhds z hr] with x hx h₀
    have ht : Tendsto (fun t => x + tx t 0) (𝓝[>] (0:ℝ)) (𝓝 x) := by
      have hc : Continuous (fun t => x + tx t 0) := (continuous_const (y := x)).add
        (continuous_id' (X := ℝ) |>.tx (continuous_const (y := 0)))
      simpa using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    refine isClosed_closure.mem_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (isOpen_ball.mem_nhds hx)]
      with t ht hx
    exact subset_closure ⟨hx, add_pos_of_nonneg_of_pos h₀ ht⟩

end BoundaryJet

namespace SkyEst

variable {G T C c : ℝ} {h : V 4 → Mat 4 4} (H : SkyEst 3 h G T C)

include H

public theorem strong_local (hS : StrongEst h T)
    (b : Bool) {a : V 3} (ha : a 0 < T) (hb : ‖sp a‖ < 2) :
    ∃ S, BoundaryJet.UpTo (localMetric b (hExt h)) S ∧
      ∀ᶠ z in 𝓝 (tx 0 a), 0 ≤ z 0 → z ∈ S := by
  have ha : InPatch T a := ⟨ha,hb⟩
  obtain ⟨K,hK⟩ := hS b (a 0) (sp a) ha.time ha.ang
  rw [tx_sp] at hK
  have hp : InPatch T (sp (tx 0 a)) := by rwa [sp_tx]
  have hy : tx 0 a 0 < G := H.G_pos
  refine BoundaryJet.of_second (C := K) ?_
  filter_upwards [continuous_sp.continuousAt.eventually hp.eventually,
    (continuous_apply _).continuousAt.eventually (gt_mem_nhds hy), hK]
    with z hp hy hK
  have hd := (contDiff_stereo (k := 1) b).contDiffAt (x := z)
  have hj : ContinuousAt (jacmat (stereo b)) z :=
    (hd.jacmat (by simp : (0:WithTop ℕ∞) + 1 ≤ 1)).continuousAt
  constructor
  · have hm : stereo b z ∈ through G T :=
      ⟨sp_stereo_ne_zero _ _, hy, by rw [t_stereo]; exact hp.time⟩
    have hc := (H.cont_ext (k := 2) (by decide) hm).comp hd.continuousAt
    exact hc.tendsto.pull hj.tendsto
  · intro hz
    have e : localMetric b (hExt h) =ᶠ[𝓝 z] localMetric b h := by
      filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds hz)]
        with w hw
      have hw : 0 < stereo b w 0 := hw
      rw [localMetric, Coord.pullback, hExt_pos hw]; rfl
    have hc := H.cd_localMetric b ⟨hz,hy⟩ hp
    rw [tx_sp] at hc
    rw [(e.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact ⟨(hc.congr_of_eventuallyEq e).of_le (by norm_num), hK hz⟩

theorem strong_frame {j : OpenPartialHomeomorph (V 4) M}
    {g hM : Lor M} {Ω : M → ℝ} {P D : Set M}
    (hj : FramePatch h T c j g hM Ω P D)
    (hS : StrongEst h T) : Sky.Strong hM P D := by
  intro x hx
  rw [← hj.image] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨b,a,ha,rfl⟩ := cover_face hx
  obtain ⟨S,hS,hp⟩ := H.strong_local hS b ha.time ha.ang
  have hc := (contDiff_stereo (k := 3) b).contDiffAt (x := tx 0 a)
  have hz : ∀ᶠ z in 𝓝 (tx 0 a), PatchAt h hM j (stereo b z) ∧
      (j (stereo b z) ∈ D → z ∈ S) := by
    filter_upwards [hc.continuousAt.eventually (hj.chart_prop hx), hp] with z h hp
    obtain ⟨hi,-,he,hd,-⟩ := h
    refine ⟨hi,fun hz => hp ?_⟩
    have h := hd.mp hz
    rwa [he,y_stereo,le_div_iff₀ hj.c_pos, zero_mul,
      mul_nonneg_iff_of_pos_left (Real.exp_pos _)] at h
  obtain ⟨e,he,hs,-,ef,ht⟩ :=
    model_chart (by decide) le_rfl hj.reg hc (det_stereo_ne _ _) hz
  refine ⟨e,he,hs,BoundaryJet.UpTo.restrict hS (fun z hz => (ht z hz.1).1 ?_) ?_⟩
  · have h := hz.2
    rw [ef] at h
    exact h
  · exact fun z hz => congrArg Cone.g (ht z hz.1).2

end SkyEst

/-! ### Labels and edge coordinates -/

open Cau

local notation "Σ₂" => sph 2
local notation "σ₂" => sph.stereo (n := 2)
local notation "τ" => logTime

namespace SkyChart

/-- Optical endpoint. -/
def stop (T : ℝ) : ℝ := 1 - Real.exp (-T)

def labels (h : V 4 → Mat 4 4) (x : V 4) : ℝ × Σ₂ :=
  (u x, backAngle h (t x, direction x))

def uRay (h : V 4 → Mat 4 4) (x : V 4) : V 4 :=
  Real.exp (t x) • N (hExt h x) x

variable {v T : ℝ}

theorem time_lt_one (hv : v < stop T) : v < 1 :=
  hv.trans (optical_lt_one _)

theorem logTime_lt (hv : v < stop T) : τ v < T :=
  strictMono_optical.lt_iff_lt.mp ((optical_logTime (time_lt_one hv)).trans_lt hv)

theorem cd_logTime (hv : v < stop T) {k} : ContDiffAt ℝ k logTime v :=
  ((contDiffAt_const.sub contDiffAt_id).log (sub_pos.mpr (time_lt_one hv)).ne').neg

theorem deriv_logTime (hv : v < stop T) :
    HasDerivAt τ (Real.exp (τ v)) v := by
  have hp := sub_pos.mpr (time_lt_one hv)
  rw [logTime, Real.exp_neg, Real.exp_log hp]
  simpa only [neg_div, neg_neg, one_div] using! (((hasDerivAt_id' v).const_sub 1).log hp.ne').neg

theorem bil_uRay {h : V 4 → Mat 4 4} {x : V 4} (hd : DN (hExt h x) x) (v : V 4) :
    bil (hExt h x) (uRay h x) v = lapse (hExt h x) x * (dy x ⬝ᵥ v) := by
  rw [uRay, bil_smul_left, hd.bil_N, dy_dot hd.sp_ne, mul_left_comm]

theorem causal_uRay {h : V 4 → Mat 4 4} {x : V 4} (hd : DN (hExt h x) x) :
    (farLor h).causal x (uRay h x) :=
  hd.causal_N.smul (Real.exp_pos _).le

end SkyChart

namespace SkyEst

variable {G T C : ℝ} {h : V 4 → Mat 4 4} (H : SkyEst 3 h G T C)
    {p : ℝ × Σ₂} {x : V 4}

theorem labels_lt (hx : x ∈ face T) : (labels h x).1 < stop T := by
  change u x < _
  rw [u_eq hx.1]
  exact strictMono_optical hx.2.2

include H

theorem skyCart_labels (hx : x ∈ face T) : skyCart h (labels h x) = x := by
  simp only [skyCart, labels]
  rw [u_eq hx.1, logTime_optical, H.angle_backAngle _ hx.2.2, ← hx.2.1]
  exact cart_direction hx.1

theorem labels_cart (hp : p.1 < stop T) (Y : ℝ) :
    labels h (cart Y (τ p.1) (angle h (τ p.1,p.2))) = p := by
  rw [labels, u_cart, optical_logTime (time_lt_one hp), t_cart, direction_cart,
    H.backAngle_angle _ (logTime_lt hp)]

theorem cd_labels (hx : sp x ≠ 0) (ht : t x < T) :
    CdAt (flat 4) (line ×ᵐ Σ₂) 2 (labels h) x := by
  have ht' := (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_t (k := 2) hx)
  exact ((cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_u hx)).prodMk
    (postCd (ht'.prodMk (cd_direction hx)) (H.cd_backAngle ht))

theorem cd_skyCart (hp : p.1 < stop T) :
    CdAt (line ×ᵐ Σ₂) (flat 4) 2 (skyCart h) p := by
  have ht : CdAt (line ×ᵐ Σ₂) line 2 (τ ∘ Prod.fst) p :=
    postCd (cdAt_fst (reg_line _)) ((cdAt_iff_contDiffAt line line).mpr (cd_logTime hp))
  exact cd_cart cdAt_const ht
    (postCd (ht.prodMk (cdAt_snd (sph.reg ..))) (H.cd_angle (logTime_lt hp)))

theorem deriv_skyCart {v : ℝ} (hv : v < stop T) (θ : Σ₂) :
    HasDerivAt (fun u => skyCart h (u,θ)) (uRay h (skyCart h (v,θ))) v := by
  rw [uRay, skyCart, t_cart]
  exact (H.dt_cut (logTime_lt hv) θ).scomp v (deriv_logTime hv)

end SkyEst

namespace SkyChart
section

variable (h : V 4 → Mat 4 4) (c : ℝ) (b : Bool)

/-- Label angle from last two coordinates. -/
def point (z : V 4) : Σ₂ := (σ₂ b).symm (sp (sp z))

def unit (z : V 4) := c * Real.exp (-τ (z 0))

/-- From edge coordinates (u,v,a¹,a²) to Cartesian coordinates, v=y/c. -/
def edgeMap (z : V 4) : V 4 :=
  cart (unit c z * z 1) (τ (z 0)) (angle h (τ (z 0),point b z))

def X (z : V 4) : V 4 :=
  (jacmat (edgeMap h c b) z)⁻¹ *ᵥ uRay h (edgeMap h c b z)

def edgeMetric := Coord.pullback (edgeMap h c b) (hExt h)

variable (z : V 4)

theorem t_edge : t (edgeMap h c b z) = τ (z 0) := t_cart ..

theorem y_edge : y (edgeMap h c b z) = c * z 1 := by
  rw [y, edgeMap, t_cart, cart_zero, unit, ← mul_assoc, mul_left_comm (Real.exp _) c,
    Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]

theorem sp_edge : sp (edgeMap h c b z) ≠ 0 := sp_cart_ne _ _ _

theorem point_mem : point b z ∈ (σ₂ b).source :=
  (σ₂ b).map_target (by simp [sph.stereo_target])

theorem stereo_point : σ₂ b (point b z) = sp (sp z) :=
  (σ₂ b).right_inv (by simp [sph.stereo_target])

theorem point_eq (w : V 4) : point b z = point b w ↔ z 2 = w 2 ∧ z 3 = w 3 := by
  have e : point b z = point b w ↔ sp (sp z) = sp (sp w) := by
    refine ⟨fun h => ?_, congrArg _⟩
    rw [← stereo_point b z, ← stereo_point b w, h]
  exact e.trans ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩, fun h => by
    funext i
    fin_cases i
    exact h.1
    exact h.2⟩

theorem cd_point {k} : CdAt (flat 4) Σ₂ k (point b) z :=
  postCd (cdAt_flat_iff.mpr contDiffAt_id.sp.sp) (sph.cd_stereo_symm b k _)

theorem unit_pos {c : ℝ} (hc : 0 < c) : 0 < unit c z :=
  mul_pos hc (Real.exp_pos _)

theorem cd_stamp {T : ℝ} (hz : z 0 < stop T) {k} :
    ContDiffAt ℝ k (τ ∘ fun z => z 0) z :=
  (cd_logTime hz).comp z (contDiffAt_apply ℝ ℝ 0 z)

theorem cd_unit {T : ℝ} (hz : z 0 < stop T) {k} :
    ContDiffAt ℝ k (unit c) z :=
  contDiffAt_const.mul (cd_stamp z hz).neg.exp

variable {z}

theorem edge_zero (hz : z 1 = 0) :
    edgeMap h c b z = skyCart h (z 0,point b z) := by
  rw [edgeMap,hz,mul_zero]
  rfl

theorem edge_face {T : ℝ} (hz : z 0 < stop T) (h0 : z 1 = 0) :
    edgeMap h c b z ∈ face T := by
  rw [edge_zero _ _ _ h0]
  exact skyCart_mem hz

end

theorem evt_stop {z : V 4} {T : ℝ} (hz : z 0 < stop T) :
    ∀ᶠ w in 𝓝 z, w 0 < stop T :=
  (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hz)

end SkyChart

namespace SkyEst

variable {G T C : ℝ} {h : V 4 → Mat 4 4}
    (H : SkyEst 3 h G T C) (c : ℝ) (b : Bool) {z : V 4}

include H

local notation "ψ" => edgeMap h c b
local notation "J" => jacmat (edgeMap h c b)

theorem edgeCover {x : V 4} (hx : x ∈ face T) :
    ∃ b z, z 0 < stop T ∧ z 1 = 0 ∧ edgeMap h c b z = x := by
  let p := labels h x
  obtain ⟨b,hb⟩ := exists_nearPatch p.2
  refine ⟨b,tx p.1 (tx 0 (σ₂ b p.2)), labels_lt hx, rfl, ?_⟩
  rw [edge_zero (hz := rfl), tx_zero, point, sp_tx, sp_tx, (σ₂ b).left_inv hb.1]
  exact H.skyCart_labels hx

theorem edgeLabels (hz : z 0 < stop T) : labels h (ψ z) = (z 0,point b z) :=
  H.labels_cart (p := (z 0,point b z)) hz (unit c z * z 1)

theorem cdEdge (hz : z 0 < stop T) : ContDiffAt ℝ 2 ψ z := by
  have ht : CdAt (flat 4) line 2 (fun z => τ (z 0)) z :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr (cd_stamp z hz)
  exact cdAt_flat_iff.mp (cd_cart ((cdAt_iff_contDiffAt (flat 4) line).mpr
    ((cd_unit c z hz).mul (contDiffAt_apply ℝ ℝ 1 z))) ht
    (postCd (ht.prodMk (cd_point b z)) (H.cd_angle (logTime_lt hz))))

theorem diffEdge (hz : z 0 < stop T) : DifferentiableAt ℝ ψ z :=
  (H.cdEdge c b hz).differentiableAt (by decide)

theorem detEdge (hc : 0 < c) (hz : z 0 < stop T) : (J z).det ≠ 0 := by
  let φ (x : V 4) := tx (labels h x).1 (tx (y x / c) (σ₂ b (labels h x).2))
  have e : φ ∘ ψ =ᶠ[𝓝 z] id := by
    filter_upwards [evt_stop hz] with w hw
    simp only [Function.comp_apply, φ, H.edgeLabels c b hw]
    rw [stereo_point, y_edge, mul_div_cancel_left₀ _ hc.ne']
    change tx (w 0) (tx (sp w 0) _) = w
    rw [tx_sp,tx_sp]
  have hs := sp_edge h c b z
  have hl := H.cd_labels hs ((t_edge ..).trans_lt (logTime_lt hz))
  have hb : (labels h (ψ z)).2 ∈ (σ₂ b).source := by
    rw [H.edgeLabels c b hz]; exact point_mem b z
  have hφ : ContDiffAt ℝ 2 φ (ψ z) :=
    ((cdAt_iff_contDiffAt (flat 4) line).mp hl.fst).tx
      (((contDiffAt_y hs).div_const c).tx (cdAt_flat_iff.mp
        (postCd hl.snd ((sph.isChart b _).cdAt hb))))
  have he := congrArg Matrix.det e.jacmat_eq
  intro hd
  rw [jacmat_comp (hφ.differentiableAt (by decide)) (H.diffEdge c b hz),
    Matrix.det_mul, hd, mul_zero, jacmat_id, Matrix.det_one] at he
  exact zero_ne_one he

theorem dt_edge (hz : z 0 < stop T) (v : V 4) :
    dt (ψ z) ⬝ᵥ (J z *ᵥ v) = Real.exp (t (ψ z)) * v 0 := by
  have h := (differentiableAt_t (sp_edge h c b z)).hasFDerivAt.comp z
    (H.diffEdge c b hz).hasFDerivAt
  rw [show t ∘ ψ = τ ∘ fun z => z 0 from funext (t_edge _ c b)] at h
  rw [← fderiv_t, jacmat_mulVec, t_edge]
  exact DFunLike.congr_fun (h.unique ((deriv_logTime hz).comp_hasFDerivAt z
    (hasFDerivAt_apply 0 z))) v

theorem dy_edge (hz : z 0 < stop T) (v : V 4) :
    dy (ψ z) ⬝ᵥ (J z *ᵥ v) = c * v 1 := by
  have h := (differentiableAt_y (sp_edge h c b z)).hasFDerivAt.comp z
    (H.diffEdge c b hz).hasFDerivAt
  rw [show y ∘ ψ = fun z => c * z 1 from funext (y_edge _ c b)] at h
  rw [← fderiv_y, jacmat_mulVec]
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_apply 1 z).const_mul c)) v

theorem col_zero (hz : z 0 < stop T) (h0 : z 1 = 0) :
    J z *ᵥ Edge.U = uRay h (ψ z) := by
  obtain ⟨s,w,rfl⟩ : ∃ s w, z = tx s w := ⟨_,_,(tx_sp z).symm⟩
  have he : (fun r => ψ (tx r w)) =
      fun r => skyCart h (r,(σ₂ b).symm (sp w)) := by
    funext r
    rw [edge_zero _ _ _ (show tx r w 1 = 0 from h0), point, sp_tx, tx_zero]
  have hd := hasDerivAt_tx_left (H.diffEdge c b hz)
  rw [he] at hd
  rw [jacmat_mulVec, show ψ (tx s w) = _ from congrFun he s]
  exact hd.unique (H.deriv_skyCart hz _)

theorem col_one (hz : z 0 < stop T) :
    J z *ᵥ Pi.single 1 1 = unit c z • Pi.single 0 1 := by
  obtain ⟨s,r,a,rfl⟩ : ∃ s r a, z = tx s (tx r a) :=
    ⟨z 0,sp z 0,sp (sp z), by rw [tx_sp, tx_sp]⟩
  let d := unit c (tx s (tx r a))
  have h₁ : HasDerivAt (fun r => tx s (tx r a)) (Pi.single 1 1) r := by
    have h := (hasDerivAt_const r s).tx (hasDerivAt_tx_left' r a)
    rw [tx_single_succ] at h
    exact h
  rw [jacmat_mulVec]
  refine ((H.diffEdge c b hz).hasFDerivAt.comp_hasDerivAt r h₁).unique ?_
  simp only [Function.comp_def, edgeMap, unit, point, tx_zero, sp_tx,
    show ∀ r, tx s (tx r a) 1 = r from fun _ => rfl]
  have hd : HasDerivAt (fun r => d * r) d r := by
    simpa only [mul_one] using (hasDerivAt_id' r).const_mul d
  exact (hasDerivAt_tx_left' (d*r) _).scomp r hd

variable {c b}

local notation "X₀" => X h c b

theorem rules {k : Lor (flat 4)} (hc : 0 < c) (hz : z 0 < stop T)
    (hx : ψ z ∈ through G T)
    (hk : k.cone z = ((farLor h).cone (ψ z)).pull (J z)) :
    Edge.RulesAt X₀ k z := by
  have hd := H.extension_dn_cart (k := 2) hx
  have hj := H.detEdge c b hc hz
  have hm : k.mat z = pull (hExt h (ψ z)) (J z) := congrArg Cone.g hk
  have hX : J z *ᵥ X₀ z = uRay h (ψ z) := mulVec_inv_mulVec₀ hj _
  have hY (v) : bil (k.mat z) (Pi.single 1 1) v =
      c * lapse (hExt h (ψ z)) (ψ z) * v 0 := by
    rw [hm, bil_pull, H.col_one c b hz, bil_smul_left, hd.bil_Y, H.dt_edge c b hz,
      unit, ← t_edge h c b z, Real.exp_neg]
    field_simp
  have hf : k.mat z 1 0 = c * lapse (hExt h (ψ z)) (ψ z) := by
    rw [← bil_single (k.mat z), hY, Pi.single_eq_same, mul_one]
  have hL : Edge.L = -Pi.single 1 1 := Pi.single_neg ..
  constructor
  · apply mul_left_cancel₀ (Real.exp_ne_zero (t (ψ z)))
    rw [← H.dt_edge c b hz, hX, uRay, dotProduct_smul, hd.dt_N, smul_eq_mul]
  · apply mul_left_cancel₀ hc.ne'
    rw [← H.dy_edge c b hz, hX, uRay, dotProduct_smul, hd.dy_N, smul_zero, mul_zero]
  · intro h0
    exact mulVec_injective_iff_det_ne.mpr hj (hX.trans (H.col_zero c b hz h0).symm)
  · exact hf.symm ▸ mul_pos hc hd.lapse_pos
  · intro v
    rw [hL, bil_neg_left, hY, hf, neg_mul]
  · intro v
    rw [hf, hm, bil_pull, hX, bil_uRay hd, H.dy_edge c b hz, mul_left_comm, mul_assoc]
  · rw [Lor.causal, hk, Cone.pull_causal _ hj, hL, Matrix.mulVec_neg,
      H.col_one c b hz, ← smul_neg]
    exact hd.causal_neg_Y.smul (unit_pos z hc).le
  · rw [Lor.causal, hk, Cone.pull_causal _ hj, hX]
    exact causal_uRay hd

/-! ### Derivative bounds for an edge -/

local notation "height" => (ContinuousLinearMap.proj 1 : V 4 →L[ℝ] ℝ)
local notation "K" => edgeMetric h c b

theorem halfEdge (hc : 0 < c) (hz : z 0 < stop T) (h0 : z 1 = 0) :
    HalfAt true height K z ∧ HalfAt false height X₀ z := by
  have he := H.cdEdge c b hz
  have hj : ContDiffAt ℝ 1 J z := he.jacmat le_rfl
  have hf := he.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)
  have hu := cd_unit c z hz (k := 1)
  have hp := (unit_pos z hc).ne'
  have hx := edge_face h c b hz h0
  change height z = 0 at h0
  constructor
  · have hm := (H.half (k := 2) (by decide) hx).pre hf h0 hu hp (.of_forall fun _ => rfl)
    exact (hm.prodMk (.of_cd hj)).post (cd_pull contDiffAt_fst contDiffAt_snd)
  · have hn := H.half_N (k := 2) (by decide) hx
    have hr : HalfAt false (ContinuousLinearMap.proj 0) (uRay h) (ψ z) :=
      ((HalfAt.of_cd (contDiffAt_t hx.1).exp).prodMk hn).post (contDiffAt_fst.smul contDiffAt_snd)
    have hi := hj.matrix_inv (H.detEdge c b hc hz)
    exact ((HalfAt.of_cd hi).prodMk (hr.pre hf h0 hu hp (.of_forall fun _ => rfl))).post
      (contDiffAt_fst.matrix_mulVec contDiffAt_snd)

omit H in
private theorem cost_bound (sing : Bool) (hz : z 1 ≠ 0) (hz' : |z 1| ≤ 1) (v : V 4) :
    scale sing (z 1) * cost sing height z v ≤ 2 * ‖v‖ := by
  change _ * (‖v‖ + |v 1| / scale sing (z 1)) ≤ _
  rw [mul_add, mul_div_cancel₀ _ (HalfAt.scale_pos hz).ne', two_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (HalfAt.scale_le_one hz'))
    (norm_le_pi_norm v 1)

theorem localBounds (hc : 0 < c) (hz : z 0 < stop T) (h0 : z 1 = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ w in 𝓝 z, ContinuousAt K w ∧ ContinuousAt X₀ w ∧
      (w 1 ≠ 0 → Edge.BoundsAt X₀ K w D) := by
  obtain ⟨hm,hx⟩ := H.halfEdge (b := b) hc hz h0
  obtain ⟨A,hA,hm⟩ := hm.bound
  obtain ⟨B,hB,hx⟩ := hx.bound
  obtain ⟨D,hD⟩ := exists_gt (max (A*2) (B*2))
  obtain ⟨had,hbd⟩ := max_lt_iff.mp hD
  have ha : A ≤ D := by linarith only [hA,had]
  have hd := (mul_nonneg hA (by norm_num : (0:ℝ) ≤ 2)).trans_lt had
  refine ⟨D,hd,?_⟩
  have hsmall : |z 1| < 1 := by simp [h0]
  filter_upwards [evt_stop hz, hm, hx, (continuous_apply _).continuousAt.abs.eventually
    (ge_mem_nhds hsmall)] with w hw hm hx hsmall
  rcases eq_or_ne (w 1) 0 with he|he
  · obtain ⟨hm,hx⟩ := H.halfEdge (b := b) hc hw he
    exact ⟨hm.cont, hx.cont, fun hn => (hn he).elim⟩
  obtain ⟨hdm,hm⟩ := hm he
  obtain ⟨hdx,hx⟩ := hx he
  refine ⟨hdm.continuousAt,hdx.continuousAt,fun _ => ⟨hdx,hdm,?_,?_,?_⟩⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hd.le fun v => (hx v).trans ?_
    have hb := cost_bound false he hsmall v
    rw [show scale false _ = 1 from rfl, one_mul] at hb
    exact (mul_le_mul_of_nonneg_left hb hB).trans
      ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right hbd.le (norm_nonneg _)))
  · intro v
    refine (mul_le_mul_of_nonneg_left (hm v) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (cost_bound true he hsmall v) hA).trans
      ((mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right had.le (norm_nonneg _)))
  · intro v hv
    refine (hm v).trans ?_
    rw [cost, show height v = 0 from hv, abs_zero, zero_div, add_zero]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

omit H in
private theorem bounds_congr {X' : V 4 → V 4} {A B : V 4 → Mat 4 4} {D : ℝ}
    (hb : Edge.BoundsAt X' A z D) (e : B =ᶠ[𝓝 z] A) :
    Edge.BoundsAt X' B z D := by
  refine ⟨hb.diff_X, hb.diff.congr_of_eventuallyEq e, hb.dX, ?_, ?_⟩
  · rw [e.fderiv_eq]; exact hb.d
  · rw [e.fderiv_eq]; exact hb.tang

/-! ### Making and using edge charts -/

variable {hM : Lor M} {j : V 4 → M} {U : Set M} {P : V 4 → Prop}

private theorem edgeChart (hc : 0 < c) (hz : z 0 < stop T) (h0 : z 1 = 0)
    (hr : Reg M 3) (hg : hM.GoodOn U)
    (hp : ∀ᶠ x in 𝓝 (ψ z), PatchAt h hM j x ∧ j x ∈ U ∧ P x) :
    ∃ E : Edge hM, j (ψ z) ∈ E.chart.source ∧ E.chart (j (ψ z)) = z ∧
      ∀ q ∈ E.chart.source, j (ψ (E.chart q)) = q ∧ E.chart q 0 < stop T ∧
        P (ψ (E.chart q)) := by
  have hψ := H.cdEdge c b hz
  obtain ⟨D,hD,hb⟩ := H.localBounds (b := b) hc hz h0
  have hm := (isOpen_through G T).eventually_mem
    (face_subset_through H.G_pos (edge_face h c b hz h0))
  obtain ⟨e,hchart,hs,hez,ef,ht⟩ := model_chart (by decide) (by decide) hr hψ
    (H.detEdge c b hc hz)
    ((hψ.continuousAt.eventually hp).and
      (((evt_stop hz).and (hψ.continuousAt.eventually hm)).and hb)
      |>.mono fun w hw => and_assoc.mp hw)
  have he (q) (hq : q ∈ e.source) : j (ψ (e q)) = q :=
    (congrFun ef (e q)).symm.trans (e.left_inv hq)
  have eq : EqOn (hM.inChart e).mat K e.target := fun w hw => congrArg Cone.g (ht w hw).2
  refine ⟨⟨e,X₀,hchart,hg.mono ?_,?_,?_,?_,D,hD,?_⟩,hs,hez,fun q hq => ?_⟩
  · intro q hq
    exact he q hq ▸ (ht _ (e.map_source hq)).1.1.1
  · intro w hw
    obtain ⟨⟨-,⟨hw,hm⟩,-⟩,hk⟩ := ht w hw
    exact H.rules hc hw hm hk
  · exact fun w hw => (ht w hw).1.2.2.2.1.continuousWithinAt
  · exact ContinuousOn.congr (fun w hw => (ht w hw).1.2.2.1.continuousWithinAt) eq
  · intro w hw h0
    exact bounds_congr ((ht w hw).1.2.2.2.2 h0) (eq.eventuallyEq_of_mem
      (e.open_target.mem_nhds hw))
  · have ht := ht _ (e.map_source hq)
    exact ⟨he q hq,ht.1.2.1.1,ht.1.1.2⟩

end SkyEst

namespace SkyEst
open Cone.Extensions

variable {G T C : ℝ} {h : V 4 → Mat 4 4} (H : SkyEst 3 h G T C)
include H

/-- Fitted edge charts in any ambient manifold with a suitable patch. -/
theorem edges {c : ℝ} {j : OpenPartialHomeomorph (V 4) M}
    {g hM : Lor M} {Ω : M → ℝ} {P D : Set M}
    (hj : FramePatch h T c j g hM Ω P D)
    (x : M) (hx : x ∈ D \ P) :
    ∃ E : Edge hM, x ∈ E.chart.source ∧
      E.chart x 1 = 0 ∧ (sky h T c Ω j).Fitted g P D E := by
  let F := sky h T c Ω j
  rw [← hj.image] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨b,z,hz,h0,rfl⟩ := H.edgeCover c hx
  obtain ⟨E,hs,hez,hq⟩ := H.edgeChart hj.c_pos hz h0 hj.reg hj.good
    ((hj.chart_prop hx).mono fun _ hy => ⟨hy.1,mem_univ _,hy.2⟩)
  have hq' (q) (hq₀ : q ∈ E.chart.source) : Ω q = E.chart q 1 ∧
      (q ∈ D ↔ 0 ≤ E.chart q 1) ∧ (q ∈ P ↔ 0 < E.chart q 1) := by
    obtain ⟨he,-,-,hy,hd⟩ := hq q hq₀
    rw [he] at hy hd
    rw [y_edge, mul_div_cancel_left₀ _ hj.c_pos.ne'] at hy
    rw [← hy]
    exact ⟨rfl, hd⟩
  have hl (p) (hp : p ∈ F.dom) (hs : F.e p ∈ E.chart.source) :
      (E.chart (F.e p) 0, point b (E.chart (F.e p))) = p := by
    obtain ⟨he,ht,hm,-⟩ := hq _ hs
    rw [← H.edgeLabels c b ht, j.injOn hm (hj.source (skyCart_mem hp)) he]
    exact H.labels_cart hp 0
  refine ⟨E,hs,by rw [hez,h0],?_,fun q h => (hq' q h).1, fun q h => (hq' q h).2.1,
    fun q h => (hq' q h).2.2, fun p hp hs => congrArg Prod.fst (hl p hp hs), ?_⟩
  · intro q hs hp
    have h₁ := (hq' q hs).2.2.mp hp
    exact ⟨h₁,by rw [hj.conformal q hp, (hq' q hs).1, inv_smul_smul₀ (pow_ne_zero _ h₁.ne')]⟩
  · intro p hp hps q hq hqs
    rw [← congrArg Prod.snd (hl p hp hps), ← congrArg Prod.snd (hl q hq hqs)]
    exact point_eq b _ _

theorem farGood : (farLor h).GoodOn (through G T) := by
  have hd := fun x hx => H.extension_dn_cart (k := 2) (x := x) hx
  refine Lor.goodOn_flat.mpr ⟨fun x hx => (hd x hx).good, fun x hx =>
    ContinuousAt.continuousWithinAt ?_⟩
  exact (H.cont_ext (k := 2) (by decide) hx).tendsto.cone_ofTemporal
    (((contDiffAt_dt (k := 0) hx.1).sub (contDiffAt_dy hx.1)).continuousAt)
    (hd x hx).toLorentz (hd x hx).neg
    (((isOpen_through G T).eventually_mem hx).mono fun y hy => (hd y hy).isSymm)

omit H in
private theorem patchId (x : V 4) : PatchAt h (farLor h) id x := by
  have hj : jac (flat 4) (flat 4) id x = 1 := jacmat_id
  exact ⟨cdAt_flat_iff.mpr contDiffAt_id, by rw [hj, Matrix.det_one]; exact one_ne_zero,
    by rw [hj,id_eq,Cone.pull_one]⟩

theorem farPush [RoughAPI] [Lor.PushAPI] : (farLor h).PushOn (through G T) := by
  have ho := isOpen_through G T
  refine Lor.PushOn.of_locally H.farGood fun x hx => ?_
  rcases eq_or_ne (x 0) 0 with h0|h0
  · obtain ⟨b,z,hz,hz0,rfl⟩ := H.edgeCover 1 (x := x) ⟨hx.1,h0,hx.2.2⟩
    obtain ⟨E,hs,-⟩ := H.edgeChart zero_lt_one hz hz0 reg_flat H.farGood
      (P := fun _ => True) ((ho.eventually_mem hx).mono fun y hy => ⟨patchId y,hy,trivial⟩)
    exact ⟨E.chart.source,E.chart.open_source.mem_nhds hs,E.pushOn⟩
  have ho' : IsOpen (through G T ∩ {y | y 0 ≠ 0}) :=
    ho.inter (isOpen_ne_fun (continuous_apply _) continuous_const)
  exact ⟨_,ho'.mem_nhds ⟨hx,h0⟩,Lor.Regular.pushOn (Lor.regular_flat.mpr
    ⟨H.farGood.mono inter_subset_left, ho', fun y hy =>
      ((H.cd_off (k := 2) hy.1 hy.2).of_le (by decide)).contDiffWithinAt⟩)⟩

end SkyEst

/-! ### Verifying the frame conditions -/

namespace SkyChart

theorem jac_scalar (F : V 4 → ℝ) (x v : V 4) :
    (jac (flat 4) line F x *ᵥ v) 0 = fderiv ℝ F x v :=
  congrFun (jac_mulVec (flat 4) line (f := F) (x := x) v) 0

theorem span_single : vprod 1 2 ((fun _ => 1),0) = Pi.single 0 1 := by
  rw [vprod_eq_append]
  funext i
  fin_cases i <;> simp <;> rfl

theorem span_snd (v : V 3) :
    vprod 1 2 (0,((vprod 1 2).symm v).2) = v - v 0 • Pi.single 0 1 := by
  rw [← span_single, eq_sub_iff_add_eq, ← map_smul, ← map_add]
  apply (vprod 1 2).eq_symm_apply.mp
  apply Prod.ext
  · funext i
    fin_cases i
    simp only [Prod.fst_add, Prod.smul_fst, zero_add, Pi.smul_apply, smul_eq_mul,
      mul_one, vprod_symm_fst]
    rfl
  · simp

end SkyChart

namespace SkyEst

variable {G T C c : ℝ} {h : V 4 → Mat 4 4} (H : SkyEst 3 h G T C)
    {p : ℝ × Σ₂}

include H

local notation "S" => skyCart h
local notation "A" => line ×ᵐ sph 2
local notation "J" => jac (line ×ᵐ sph 2) (flat 4) (skyCart h)

theorem cdS (hp : p.1 < stop T) : CdAt A (flat 4) 1 S p :=
  (H.cd_skyCart hp).of_le (by decide)

theorem jacS_col (hp : p.1 < stop T) :
    J p *ᵥ Pi.single 0 1 = uRay h (S p) := by
  rcases p with ⟨s,θ⟩
  rw [← span_single, ← jac_partial_left (H.cdS hp), jac_mulVec line (flat 4),
    linChart_symm_line, linChart_flat]
  exact (H.deriv_skyCart hp θ).deriv

theorem jacS_ker (hp : p.1 < stop T) (v : V 3) : dy (S p) ⬝ᵥ (J p *ᵥ v) = 0 := by
  have he : y ∘ S = fun _ => 0 := funext fun _ => y_eq_zero.mpr rfl
  have hd : CdAt (flat 4) line 1 y (S p) :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_y (skyCart_mem hp).1)
  rw [← fderiv_y, ← jac_scalar, jac_apply_comp (H.cdS hp) hd, he,
    jac_const, Matrix.zero_mulVec]
  rfl

theorem jacS_inj (hp : p.1 < stop T) : Function.Injective (J p).mulVec := by
  have hx : S p ∈ face T := skyCart_mem hp
  have he : labels h ∘ S =ᶠ[𝓝 p] id := by
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact H.labels_cart (p := q) hq 0
  refine Function.LeftInverse.injective (g := (jac (flat 4) A (labels h) (S p)).mulVec)
    fun v => ?_
  rw [jac_apply_comp (H.cdS hp) ((H.cd_labels hx.1 hx.2.2).of_le (by decide)),
    jac_congr he, jac_id, Matrix.one_mulVec]

theorem face_dn {x : V 4} (hx : x ∈ face T) : DN (hExt h x) x :=
  H.extension_dn_cart (k := 2) (face_subset_through H.G_pos hx)

theorem screenS (hp : p.1 < stop T) (v w : V 3) :
    bil (hExt h (S p)) (J p *ᵥ v) (J p *ᵥ w) =
      bil (sph.round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2 := by
  let i (v : V 3) := vprod 1 2 (0,((vprod 1 2).symm v).2)
  have hd := H.face_dn (x := S p) (skyCart_mem hp)
  have e (v w : V 3) : bil (hExt h (S p)) (J p *ᵥ i v) (J p *ᵥ w) =
      bil (hExt h (S p)) (J p *ᵥ v) (J p *ᵥ w) := by
    unfold i
    rw [span_snd, Matrix.mulVec_sub, Matrix.mulVec_smul, H.jacS_col hp, bil_sub_left,
      bil_smul_left, bil_uRay hd, H.jacS_ker hp, mul_zero, mul_zero, sub_zero]
  rw [← e, hd.toLorentz.bil_comm, ← e w, hd.toLorentz.bil_comm]
  unfold i
  rcases p with ⟨s,θ⟩
  rw [← jac_partial_right (H.cdS hp), ← jac_partial_right (H.cdS hp),
    ← H.round_cut (logTime_lt hp), Mfd.pullback, bil_pull]
  rfl

theorem lapse_face_cd {x : V 4} (hx : x ∈ face T) :
    ∃ L : V 4 → ℝ, ContDiffAt ℝ 2 L x ∧
      ∀ᶠ y in 𝓝 x, y 0 = 0 → lapse (hExt h y) y = L y := by
  obtain ⟨b,a,ha,e⟩ := cover_face hx
  let z := sp ∘ toStereo b
  have e' : z x = a := by rw [← e]; simp [z]
  have hb : x ∈ stereoDom b := e ▸ stereo_mem ..
  have hd : ContDiffAt ℝ 2 z x := (contDiffAt_toStereo hb).sp
  rw [← e'] at ha
  have hl := ((H.boundary_tends (k := 2) b ha).contDiffAt).comp x hd
  refine ⟨_,cd_f.contDiffAt.comp x hl,?_⟩
  filter_upwards [(isOpen_stereoDom b).mem_nhds hb,
    hd.continuousAt.eventually ha.eventually] with y hy hp h0
  have e : stereo b (tx 0 (z y)) = y := by
    unfold z
    rw [Function.comp_apply, ← h0, ← toStereo_zero b y, tx_sp, stereo_toStereo hy]
  exact (congrArg (fun x => lapse (hExt h x) x) e.symm).trans
    (H.lapse_face (k := 2) b hp)

variable {j : OpenPartialHomeomorph (V 4) M} {g hM : Lor M}
    {Ω : M → ℝ} {P D : Set M} (hj : FramePatch h T c j g hM Ω P D)

local notation "F" => sky h T c Ω j

include hj

theorem lapseOK : (F).LapseOk := by
  constructor
  · intro p hp
    have hS := H.cd_skyCart (p := p) hp
    obtain ⟨L,hL,he⟩ := H.lapse_face_cd (x := S p) (skyCart_mem hp)
    refine (postCd hS ((cdAt_iff_contDiffAt (flat 4) line).mpr
      ((contDiffAt_const (c := c)).mul hL))).congr_of_eventuallyEq ?_
    filter_upwards [hS.continuousAt.eventually he] with q hq
    exact congrArg (fun r => c * r) (hq rfl)
  · obtain ⟨D,hD⟩ := exists_gt (max (c*C) (c*C⁻¹)⁻¹)
    obtain ⟨hu,hl⟩ := max_lt_iff.mp hD
    refine ⟨D, (mul_pos hj.c_pos H.C_pos).trans hu, ?_⟩
    intro p hp
    have hx := H.lapse_bounds_cart (k := 2) (x := S p) (skyCart_mem hp)
    have h₁ := mul_pos hj.c_pos (inv_pos.mpr H.C_pos)
    have h₂ : D⁻¹ ≤ c * C⁻¹ := by
      simpa using one_div_le_one_div_of_le (inv_pos.mpr h₁) hl.le
    exact ⟨h₂.trans (mul_le_mul_of_nonneg_left hx.1 hj.c_pos.le),
      (mul_le_mul_of_nonneg_left hx.2 hj.c_pos.le).trans hu.le⟩

theorem image_e : (F).e '' (F).dom = D \ P := by
  rw [← hj.image]
  change (j ∘ S) '' _ = _
  rw [image_comp]
  congr 1
  exact Subset.antisymm (image_subset_iff.mpr fun _ hp => skyCart_mem hp)
    (fun x hx => ⟨_,labels_lt hx,H.skyCart_labels hx⟩)

local notation "B" => jac (flat 4) M j
local notation "E" => jac (line ×ᵐ sph 2) M (Sky.e F)

omit H in
theorem patch_at (hp : p ∈ (F).dom) : PatchAt h hM j (S p) :=
  (hj.chart_prop (skyCart_mem hp)).self_of_nhds.1

public theorem cd_bondi2 (hp : p ∈ (F).dom) : CdAt A line 2 (F).bondi p :=
  (H.lapseOK hj).cd_bondi p hp

public theorem cd_e2 (hp : p ∈ (F).dom) : CdAt A M 2 (F).e p :=
  postCd (H.cd_skyCart hp) ((patch_at hj hp).cd.of_le (by decide))

theorem JE (hp : p ∈ (F).dom) : E p = B (S p) * J p :=
  postJac (H.cdS hp) ((patch_at hj hp).cd.of_le (by decide))

theorem inj_e (hp : p ∈ (F).dom) : Function.Injective (E p).mulVec := by
  intro v w he
  rw [H.JE hj hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at he
  exact H.jacS_inj hp (mulVec_injective_iff_det_ne.mpr (patch_at hj hp).det he)

omit H hj in
theorem embedding_left {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {e : s → Y} {r : Y → X} (hc : Continuous e)
    (hr : ∀ x, ContinuousAt r (e x) ∧ r (e x) = x) : IsEmbedding e := by
  let f : s → range e := fun x => ⟨_,mem_range_self x⟩
  have hf : IsEmbedding f := by
    refine IsEmbedding.of_comp (hc.subtype_mk _) (g := r ∘ Subtype.val) ?_ ?_
    · rw [continuous_iff_continuousAt]
      rintro ⟨y,x,rfl⟩
      exact (hr x).1.comp (f := Subtype.val) (x := f x) continuous_subtype_val.continuousAt
    · rw [show (r ∘ Subtype.val) ∘ f = Subtype.val from funext fun x => (hr x).2]
      exact IsEmbedding.subtypeVal
  exact IsEmbedding.subtypeVal.comp hf

theorem emb_e : IsEmbedding ((F).dom.domRestrict (F).e) := by
  refine embedding_left (r := labels h ∘ j.symm)
    (continuousOn_iff_continuous_domRestrict.mp fun p hp =>
      (H.cd_e2 hj hp).continuousAt.continuousWithinAt) ?_
  rintro ⟨p,hp⟩
  have hx : S p ∈ face T := skyCart_mem hp
  have hs := hj.source hx
  change ContinuousAt _ (j (S p)) ∧ labels h (j.symm (j (S p))) = p
  rw [j.left_inv hs]
  refine ⟨ContinuousAt.comp ?_ (j.symm.continuousAt (j.map_source hs)),
    H.labels_cart hp 0⟩
  rw [j.left_inv hs]
  exact (H.cd_labels hx.1 hx.2.2).continuousAt

variable {x : V 4}

omit H hj in
theorem dot_ext {v w : V 4} (h : ∀ z, v ⬝ᵥ z = w ⬝ᵥ z) : v = w :=
  funext fun i => by simpa only [dotProduct_single_one] using h (Pi.single i 1)

omit H in
theorem j_face (hx : x ∈ face T) : j x ∈ D \ P :=
  hj.image ▸ mem_image_of_mem j hx

theorem pull_y (hx : x ∈ face T) :
    ∀ᶠ z in 𝓝 x, PatchAt h hM j z ∧ DN (hExt h z) z ∧
      (B z)ᵀ *ᵥ (F).dΩ (j z) = c⁻¹ • dy z := by
  have hc := (hj.cd _ (j_face hj hx).1).eventually (hj.reg.of_le (by decide)) reg_line (by decide)
  have hm := (isOpen_through G T).mem_nhds (face_subset_through H.G_pos hx)
  have he : Ω ∘ j =ᶠ[𝓝 x] c⁻¹ • y :=
    (hj.chart_prop hx).mono fun _ h => h.2.2.1.trans (div_eq_inv_mul ..)
  filter_upwards [hj.chart_prop hx, hm, (j.continuousAt (hj.source hx)).eventually hc,
    he.eventuallyEq_nhds] with z hz hm hc he
  refine ⟨hz.1, H.extension_dn_cart (k := 2) hm, dot_ext fun v => ?_⟩
  rw [transpose_mulVec_dot, smul_dotProduct]
  change (jac M line Ω (j z) *ᵥ B z *ᵥ v) 0 = _
  rw [jac_apply_comp (hz.1.cd.of_le (by decide)) (hc.of_le (by decide)), jac_congr he,
    jac_scalar, fderiv_const_smul (differentiableAt_y hm.1), ← fderiv_y]
  rfl

omit H hj in
theorem patch_mat (hx : PatchAt h hM j x) : pull (hM.mat (j x)) (B x) = hExt h x :=
  congrArg Cone.g hx.cone

theorem dΩ_ne (x : M) (hx : x ∈ D \ P) : (F).dΩ x ≠ 0 := by
  rw [← hj.image] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨-,hd,he⟩ := (H.pull_y hj hx).self_of_nhds
  intro h0
  rw [h0,Matrix.mulVec_zero] at he
  exact smul_ne_zero (inv_pos.mpr hj.c_pos).ne' hd.dy_ne_zero he.symm

theorem optical (x : M) (hx : x ∈ D \ P) :
    ∀ᶠ y in 𝓝[D] x, bil (hM.mat y)⁻¹ ((F).dΩ y) ((F).dΩ y) = 0 := by
  rw [← hj.image] at hx
  obtain ⟨x,hx,rfl⟩ := hx
  apply Eventually.filter_mono nhdsWithin_le_nhds
  rw [← j.map_nhds_eq (hj.source hx), eventually_map]
  filter_upwards [H.pull_y hj hx] with y hy
  rw [← bil_inv_pull _ hy.1.det, patch_mat hy.1, hy.2.2, bil_smul_left,
    bil_smul_right, hy.2.1.null_y, mul_zero, mul_zero]

theorem generator (hp : p ∈ (F).dom) :
    (F).generator p = B (S p) *ᵥ uRay h (S p) := by
  rw [Sky.generator, ← Matrix.mulVec_single_one, H.JE hj hp, ← Matrix.mulVec_mulVec,
    H.jacS_col hp]

theorem future (hp : p ∈ (F).dom) : hM.causal ((F).e p) ((F).generator p) := by
  have hx := patch_at hj hp
  rw [H.generator hj hp]
  change (hM.cone (j (S p))).causal _
  rw [← Cone.pull_causal _ hx.det, hx.cone]
  exact causal_uRay (H.face_dn (skyCart_mem hp))

theorem normalization (hp : p ∈ (F).dom) :
    hM.mat ((F).e p) *ᵥ (F).generator p = (F).lapse p • (F).dΩ ((F).e p) := by
  obtain ⟨hx,hd,he⟩ := (H.pull_y hj (x := S p) (skyCart_mem hp)).self_of_nhds
  refine dot_ext fun w => ?_
  obtain ⟨v,rfl⟩ := mulVec_surjective_iff_det_ne.mpr hx.det w
  rw [H.generator hj hp, dotProduct_comm, smul_dotProduct]
  change bil (hM.mat (j (S p))) _ _ =
    c * lapse (hExt h (S p)) (S p) * ((F).dΩ (j (S p)) ⬝ᵥ _)
  rw [← bil_pull, patch_mat hx, hd.toLorentz.bil_comm, bil_uRay hd,
    ← transpose_mulVec_dot, he, smul_dotProduct, smul_eq_mul, mul_comm c,
    mul_assoc, mul_inv_cancel_left₀ hj.c_pos.ne']

omit H in
theorem open_P : IsOpen P := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hm := hj.local_mem x (hj.sub hx)
  have hp := hm.self_of_nhds.2.mp hx
  filter_upwards [hm, (hj.cd x (hj.sub hx)).continuousAt.eventually (lt_mem_nhds hp)]
    with y hm hp using hm.2.mpr hp

omit H in
theorem dense_P : D ⊆ closure P := by
  intro x hd
  by_cases hp : x ∈ P
  · exact subset_closure hp
  obtain ⟨x,hx,rfl⟩ := hj.image.symm ▸ (show x ∈ D \ P from ⟨hd,hp⟩)
  have ht : Tendsto (fun r => tx r (sp x)) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have hc := (continuous_id' (X := ℝ)).tx (continuous_const (y := sp x))
    have e : tx 0 (sp x) = x := by rw [← hx.2.1, tx_sp]
    simpa only [e] using hc.continuousAt (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
  refine isClosed_closure.mem_of_tendsto ((j.continuousAt (hj.source hx)).tendsto.comp ht) ?_
  filter_upwards [self_mem_nhdsWithin,ht.eventually (hj.chart_prop hx)] with r hr hq
  refine subset_closure (hq.2.2.2.2.mpr ?_)
  rw [hq.2.2.1]
  exact div_pos (y_pos.mpr hr) hj.c_pos

theorem ok [RoughAPI] : (F).Ok g hM P D where
  isOpen := open_P hj
  sub := hj.sub
  dense := dense_P hj
  local_mem := hj.local_mem
  cd_Ω := hj.cd
  nonzero := H.dΩ_ne hj
  good := hj.good.mono (subset_univ D)
  holder x hx := by
    obtain ⟨e,hs,-⟩ := H.edges hj x hx
    exact e.holder hs
  conformal := hj.conformal
  same := hj.same
  optical := H.optical hj
  image := H.image_e hj
  emb := H.emb_e hj
  cd_e _ h := (H.cd_e2 hj h).of_le (by decide)
  inj_jac_e _ := H.inj_e hj
  round p hp v w := by
    change bil (hM.mat (j (S p))) (E p *ᵥ v) (E p *ᵥ w) = _
    rw [H.JE hj hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← bil_pull, patch_mat (patch_at hj hp)]
    exact H.screenS hp v w
  future _ := H.future hj
  lapse_pos := (H.lapseOK hj).pos
  normalization _ := H.normalization hj
  deriv_bondi := (H.lapseOK hj).deriv_bondi
  cd_bondi _ h := (H.cd_bondi2 hj h).of_le (by decide)
  bondi_bounds := (H.lapseOK hj).bondi_bounds
  bondi_Iio := fun {_} => (H.lapseOK hj).bondi_Iio
  edge := H.edges hj

end SkyEst

public theorem makeFrameAPI [RoughAPI] [Lor.PushAPI] : FrameAPI where
  dn_ext H _ := H.extension_dn_cart (k := 2)
  good := SkyEst.farGood
  push H := H.farPush
  frame H hj := H.ok hj
  strong H := H.strong_frame

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.makeFrameAPI

end Far

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
