module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Inverse function theorem

For the all-chart-pairs regularity `CdAt`, a non-singular map has a regular local
inverse, *without* any assumption on regularity of either atlas. The point is that
in **each** chart pair the Jacobian matrix is nonsingular, by compatibility (only C¹
used); thus one can apply the inverse function theorem with full regularity in all
chart pairs separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter
open scoped Matrix Topology ContDiff

variable {m : ℕ} {M N : Mfd m} {k : ℕ∞ω} {x : M} {f : M → N}

-- Euclidean step: provide derivative in form expected by Mathlib's IFT.

lemma hasDerivCLE {F : V m → V m} {a : V m}
    (h : ContDiffAt ℝ k F a) (hk : k ≠ 0)
    (hd : ((matCL m m).symm (fderiv ℝ F a)).det ≠ 0) :
    ∃ A : V m ≃L[ℝ] V m, HasFDerivAt F (A : V m →L[ℝ] V m) a := by
  have hd' : (fderiv ℝ F a).det ≠ 0 := by
    have he : (fderiv ℝ F a).det = _ :=
      (LinearMap.det_toMatrix' (fderiv ℝ F a).toLinearMap).symm
    exact he ▸ hd
  exact ⟨(fderiv ℝ F a).toContinuousLinearEquivOfDetNeZero hd',
    (h.differentiableAt hk).hasFDerivAt⟩

lemma isLocalHomeomorph (h : CdAt M N k f x) (hk : k ≠ 0)
    (hd : (jac M N f x).det ≠ 0) : IsLocalHomeomorphOn f {x} := by
  let u := M.chart x
  let v := N.chart (f x)
  let a := u x
  have hu := M.mem x
  have hv := N.mem (f x)
  have hu' : IsLocalHomeomorphOn u.symm {a} := by
    rintro _ rfl
    exact ⟨u.symm, u.map_source hu, rfl⟩
  have hv' : IsLocalHomeomorphOn v (f '' {x}) := by
    rintro _ ⟨_, rfl, rfl⟩
    exact ⟨v, hv, rfl⟩
  have hc := h.contDiffAt hu hv
  obtain ⟨A, hA⟩ := hasDerivCLE hc hk hd
  have he : IsLocalHomeomorphOn ((v ∘ f) ∘ u.symm) {a} := by
    rintro _ rfl
    exact ⟨_, hc.mem_toOpenPartialHomeomorph_source hA hk, rfl⟩
  have h' := he.of_comp_right hu'
  rw [image_singleton, show u.symm a = x from u.left_inv hu] at h'
  exact h'.of_comp_left hv' (by rintro _ rfl; exact h.continuousAt)

lemma jacDet_inCharts {p : M} {q : N} (h : CdAt M N 1 f x) (hp : x ∈ (M.chart p).source)
    (hq : f x ∈ (N.chart q).source) (hd : (jac M N f x).det ≠ 0) :
    ((matCL m m).symm (fderiv ℝ (inCharts M N f p q) (M.chart p x))).det ≠ 0 := by
  let u := M.chart p
  let v := N.chart q
  have hu : IsChart M 1 u := M.isChart p
  have hv : IsChart N 1 v := N.isChart q
  have hc : CdAt M (flat m) 1 (v ∘ f) (u.symm (u x)) := by
    rw [u.left_inv hp]
    exact (hv.cdAt hq).comp _ h
  change (jac (flat m) (flat m) ((v ∘ f) ∘ u.symm) (u x)).det ≠ 0
  rw [jac_comp _ hc (hu.symm_cdAt (u.map_source hp)), u.left_inv hp,
    jac_comp _ (hv.cdAt hq) h, hu.jac_symm hp, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (mul_ne_zero (hv.det_jac_ne hq) hd) (inv_ne_zero (hu.det_jac_ne hp))

public section

/-- Smoothness of inverse at a point. No further regularity of the atlases required. -/
lemma CdAt.symm {e : OpenPartialHomeomorph M N} (h : CdAt M N k e x) (hk : 1 ≤ k)
    (hx : x ∈ e.source) (hd : (jac M N e x).det ≠ 0) :
    CdAt N M k e.symm (e x) := by
  refine ⟨(e.continuousAt_symm (e.map_source hx)).continuousWithinAt, ?_⟩
  intro q p hq hp
  rw [e.left_inv hx] at hp
  let u := M.chart p
  let v := N.chart q
  let E := u.symm.trans (e.trans v)
  have hc : ContDiffAt ℝ k E (u x) := h.contDiffAt hp hq
  have hdet := jacDet_inCharts (h.of_le hk) hp hq hd
  obtain ⟨A, hA⟩ := hasDerivCLE hc (ne_of_gt (lt_of_lt_of_le zero_lt_one hk)) hdet
  have hu := u.left_inv hp
  have hs : u x ∈ E.source := by
    refine ⟨u.map_source hp, ?_⟩
    change u.symm (u x) ∈ (e.trans v).source
    rw [hu]
    exact ⟨hx, hq⟩
  have he : E (u x) = v (e x) := congrArg (v ∘ e) hu
  change ContDiffWithinAt ℝ k E.symm _ (v (e x))
  rw [← he]
  refine (E.contDiffAt_symm (f₀' := A) (E.map_source hs) ?_ ?_).contDiffWithinAt <;>
    rwa [E.left_inv hs]

lemma cdAt_symm (e : OpenPartialHomeomorph M N) (hk : 1 ≤ k) {y : N}
    (hy : y ∈ e.target) (h : CdAt M N k e (e.symm y))
    (hd : (jac M N e (e.symm y)).det ≠ 0) : CdAt N M k e.symm y :=
  e.right_inv hy ▸ h.symm hk (e.map_target hy) hd

/-- Inverse function theorem. -/
lemma CdAt.local_inverse' (h : CdAt M N k f x) (hk : 1 ≤ k)
    (hd : (jac M N f x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ f = e ∧ CdAt N M k e.symm (f x) := by
  obtain ⟨e, he, rfl⟩ := isLocalHomeomorph h (ne_of_gt (lt_of_lt_of_le zero_lt_one hk)) hd x rfl
  exact ⟨e, he, rfl, h.symm hk he hd⟩

lemma CdAt.local_inverse (h : CdAt M N k f x) (hk : 1 ≤ k)
    (hd : (jac M N f x).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph M N,
      x ∈ e.source ∧ EqOn f e e.source ∧ CdAt N M k e.symm (f x) := by
  obtain ⟨e, he, rfl, he'⟩ := h.local_inverse' hk hd
  exact ⟨e, he, eqOn_refl _ _, he'⟩

lemma CdAt.map_nhds_eq (h : CdAt M N k f x) (hk : 1 ≤ k)
    (hd : (jac M N f x).det ≠ 0) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨_, he, rfl, _⟩ := h.local_inverse' hk hd
  exact OpenPartialHomeomorph.map_nhds_eq _ he

variable {p : ℕ} {P : Mfd p}

lemma CdAt.cdAt_left_inverse {g : N → M} (h : CdAt M N k f x) (hk : 1 ≤ k)
    (hd : (jac M N f x).det ≠ 0) (hg : ∀ᶠ z in 𝓝 x, g (f z) = z) :
    CdAt N M k g (f x) := by
  obtain ⟨e, he, rfl, he'⟩ := h.local_inverse' hk hd
  refine he'.congr_of_eventuallyEq ?_
  rw [← e.map_nhds_eq he, EventuallyEq, eventually_map]
  exact (hg.and (e.eventually_left_inverse he)).mono fun z hz => hz.1.trans hz.2.symm

lemma CdAt.cdAt_of_comp_right {g : N → P} (h : CdAt M N k f x) (hk : 1 ≤ k)
    (hd : (jac M N f x).det ≠ 0) (hc : CdAt M P k (g ∘ f) x) :
    CdAt N P k g (f x) := by
  obtain ⟨e, he, rfl, he'⟩ := h.local_inverse' hk hd
  rw [← e.left_inv he] at hc
  refine (hc.comp _ he').congr_of_eventuallyEq ?_
  exact (e.symm.eventually_left_inverse (e.map_source he)).mono fun z hz => congrArg g hz.symm

lemma CdAt.cdAt_of_comp_left {g : P → M} {a : P} (h : CdAt M N k f (g a)) (hk : 1 ≤ k)
    (hd : (jac M N f (g a)).det ≠ 0) (hg : ContinuousAt g a)
    (hc : CdAt P N k (f ∘ g) a) :
    CdAt P M k g a := by
  obtain ⟨e, he, rfl, he'⟩ := h.local_inverse' hk hd
  refine (CdAt.comp (f := e ∘ g) _ he' hc).congr_of_eventuallyEq ?_
  exact (hg.eventually (e.eventually_left_inverse he)).mono fun _ hz => hz.symm

variable {s : Set M}

lemma CdOn.isOpen_image (h : CdOn M N k f s) (hk : 1 ≤ k) (hs : IsOpen s)
    (hd : ∀ x ∈ s, (jac M N f x).det ≠ 0) :
    IsOpen (f '' s) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hs.mem_nhds hx
  rw [← (h.cdAt hx').map_nhds_eq hk (hd x hx)]
  exact image_mem_map hx'

lemma CdOn.cdOn_left_inverse {g : N → M}
    (h : CdOn M N k f s) (hk : 1 ≤ k) (hs : IsOpen s)
    (hd : ∀ x ∈ s, (jac M N f x).det ≠ 0) (hg : LeftInvOn g f s) :
    CdOn N M k g (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := hs.mem_nhds hx
  exact ((h.cdAt hx').cdAt_left_inverse hk (hd x hx)
    (eventually_mem_set.mpr hx' |>.mono fun _ hz => hg hz)).cdWithinAt

lemma CdOn.symm {e : OpenPartialHomeomorph M N}
    (h : CdOn M N k e e.source) (hk : 1 ≤ k)
    (hd : ∀ x ∈ e.source, (jac M N e x).det ≠ 0) :
    CdOn N M k e.symm e.target := by
  rw [← e.image_source_eq_target]
  exact h.cdOn_left_inverse hk e.open_source hd (fun _ => e.left_inv)

/-- Inverse function theorem on an open set with injectivity (and `Nonempty M`
for a total inverse function). -/
lemma CdOn.inverse [Nonempty M]
    (h : CdOn M N k f s) (hk : 1 ≤ k) (hs : IsOpen s)
    (hd : ∀ x ∈ s, (jac M N f x).det ≠ 0) (hi : InjOn f s) :
    ∃ e : OpenPartialHomeomorph M N,
      f = e ∧ s = e.source ∧ CdOn N M k e.symm e.target := by
  have hc := h.cdOn_left_inverse hk hs hd hi.leftInvOn_invFunOn
  exact ⟨{
    toPartialEquiv := hi.toPartialEquiv f s
    open_source := hs
    open_target := h.isOpen_image hk hs hd
    continuousOn_toFun := h.continuousOn
    continuousOn_invFun := hc.continuousOn
  }, rfl, rfl, hc⟩

lemma CdAt.eventually_det_ne (h : CdAt M N k f x) (hk : 1 ≤ k)
    (hd : (jac M N f x).det ≠ 0) :
    ∀ᶠ z in 𝓝 x, (jac M N f z).det ≠ 0 := by
  obtain ⟨e, he, rfl, he'⟩ := h.local_inverse' hk hd
  have hk' : (1 : ℕ∞ω) ≠ ∞ := by decide
  filter_upwards [e.open_source.mem_nhds he,
    (h.of_le hk).eventually M.reg_one N.reg_one hk',
    h.continuousAt.eventually ((he'.of_le hk).eventually N.reg_one M.reg_one hk')]
    with z hz h₁ h₂
  have hi := jac_left_inv h₁ h₂ (e.eventually_left_inverse hz)
  intro h0
  have heq := congrArg Matrix.det hi
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at heq
  exact zero_ne_one heq

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
