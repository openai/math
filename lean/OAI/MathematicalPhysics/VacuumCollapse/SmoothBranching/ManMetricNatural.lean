module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Curvature on manifolds

Lift coordinate identities of `CurvatureAPI` to manifolds, in particular
naturality under (local) diffeomorphisms and transformation to any fixed
chart of sufficient regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
public section

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

variable {n : ℕ}

namespace Mfd

section

variable (g h : V n → Mat n n)

lemma nabla_flat : (flat n).nabla g h = Coord.nabla g h := by
  funext x
  rw [nabla, inChart_flat _ x, inChart_flat _ x]
  rfl

lemma div_flat : (flat n).div g h = Coord.div g h := by
  funext x
  rw [div, inChart_flat _ x, inChart_flat _ x]
  rfl

lemma riemann_flat : (flat n).riemann g = Coord.riemann g := by
  funext x
  rw [riemann, inChart_flat _ x]
  rfl

lemma riemannApply_flat : (flat n).riemannApply g = Coord.riemannApply g := by
  funext x
  unfold riemannApply
  rw [riemann_flat]
  rfl

lemma riemannOp_flat : (flat n).riemannOp g = Coord.riemannOp g := by
  funext x
  unfold riemannOp
  rw [inChart_flat _ x]
  rfl

lemma ricci_flat : (flat n).ricci g = Coord.ricci g := by
  funext x
  rw [ricci, inChart_flat _ x]
  rfl

lemma scalar_flat : (flat n).scalar g = Coord.scalar g := by
  funext x
  rw [scalar, inChart_flat _ x]
  rfl

lemma einstein_flat : (flat n).einstein g = Coord.einstein g := by
  funext x
  rw [einstein, inChart_flat _ x]
  rfl

end

/-! ## Algebra -/

section

variable {M : Mfd n} {g : M → Mat n n} {x : M} {a b c d : V n}

lemma riemannApply_linear1 :
    IsLinearMap ℝ (fun a => M.riemannApply g x a b c d) :=
  eval4_linear1

lemma riemannApply_linear2 :
    IsLinearMap ℝ (fun b => M.riemannApply g x a b c d) :=
  eval4_linear2

lemma riemannApply_linear3 :
    IsLinearMap ℝ (fun c => M.riemannApply g x a b c d) :=
  eval4_linear3

lemma riemannApply_linear4 :
    IsLinearMap ℝ (fun d => M.riemannApply g x a b c d) :=
  eval4_linear4

lemma riemannOp_linear1 :
    IsLinearMap ℝ (fun b => M.riemannOp g x b c d) :=
  Coord.riemannOp_linear1

lemma riemannOp_linear2 :
    IsLinearMap ℝ (fun c => M.riemannOp g x b c d) :=
  Coord.riemannOp_linear2

lemma riemannOp_linear3 :
    IsLinearMap ℝ (fun d => M.riemannOp g x b c d) :=
  Coord.riemannOp_linear3

variable (M g x)

lemma riemannApply_single (i j k l : Fin n) :
    M.riemannApply g x (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1) =
      M.riemann g x i j k l :=
  eval4_single ..

lemma bil_riemannOp (a b c d : V n) :
    bil (g x) a (M.riemannOp g x b c d) = M.riemannApply g x a b c d := by
  rw [← M.inChart_center g x, riemannOp, Coord.bil_riemannOp]
  rfl

lemma bil_ricci (a b : V n) :
    bil (M.ricci g x) a b = ∑ i, M.riemannOp g x a (Pi.single i 1) b i :=
  Coord.bil_ricci ..

lemma einstein_eq :
    M.einstein g x = M.ricci g x - (2⁻¹ * M.scalar g x) • g x := by
  rw [einstein, Coord.einstein, inChart_center]; rfl

lemma scalar_eq :
    M.scalar g x = ∑ i, ∑ j, (g x)⁻¹ i j * M.ricci g x i j := by
  rw [scalar, Coord.scalar, inChart_center]; rfl

end

variable {M N : Mfd n} {x : M}

lemma ricci_eq {g : M → Mat n n} (hg : (g x).det ≠ 0) (j l : Fin n) :
    M.ricci g x j l = ∑ k, ∑ i, (g x)⁻¹ k i * M.riemann g x i j k l := by
  rw [← M.inChart_center g x] at hg ⊢
  exact Coord.ricci_eq hg j l

namespace IsMetricAt

section

variable [CurvatureAPI] {g : M → Mat n n}

lemma nabla_metric (hg : M.IsMetricAt 1 g x) : M.nabla g g x = 0 :=
  hg.coord.nabla_metric

lemma isSymm_ricci (hg : M.IsMetricAt 2 g x) : (M.ricci g x).IsSymm :=
  hg.coord.isSymm_ricci

lemma bianchi (hg : M.IsMetricAt 2 g x) (i j k l : Fin n) :
    M.riemann g x i j k l + M.riemann g x i k l j + M.riemann g x i l j k = 0 :=
  hg.coord.bianchi i j k l

lemma riemann_skew_left (hg : M.IsMetricAt 2 g x) (i j k l : Fin n) :
    M.riemann g x i j k l = -M.riemann g x j i k l :=
  hg.coord.riemann_skew_left i j k l

lemma riemann_skew_right (hg : M.IsMetricAt 2 g x) (i j k l : Fin n) :
    M.riemann g x i j k l = -M.riemann g x i j l k :=
  hg.coord.riemann_skew_right i j k l

lemma riemann_swap (hg : M.IsMetricAt 2 g x) (i j k l : Fin n) :
    M.riemann g x i j k l = M.riemann g x k l i j :=
  hg.coord.riemann_swap i j k l

lemma riemannApply_skew_left (hg : M.IsMetricAt 2 g x) (a b c d : V n) :
    M.riemannApply g x a b c d = -M.riemannApply g x b a c d :=
  hg.coord.riemannApply_skew_left a b c d

lemma riemannApply_skew_right (hg : M.IsMetricAt 2 g x) (a b c d : V n) :
    M.riemannApply g x a b c d = -M.riemannApply g x a b d c :=
  hg.coord.riemannApply_skew_right a b c d

lemma riemannApply_swap (hg : M.IsMetricAt 2 g x) (a b c d : V n) :
    M.riemannApply g x a b c d = M.riemannApply g x c d a b :=
  hg.coord.riemannApply_swap a b c d

end

/-! ## Naturality -/

section

variable {g h : N → Mat n n} {f : M → N}

/-- Work in coordinates centered at `x` and `f x`. -/
private lemma coordinates {r : ℕ∞ω} (hf : CdAt M N r f x) (hr : 1 ≤ r) :
    ∃ F : V n → V n, ContDiffAt ℝ r F (M.chart x x) ∧
      F (M.chart x x) = N.chart (f x) (f x) ∧ jacmat F (M.chart x x) = jac M N f x ∧
      ∀ g, M.inChart (M.pullback N f g) (M.chart x) =ᶠ[𝓝 (M.chart x x)]
        Coord.pullback F (N.inChart g (N.chart (f x))) := by
  refine ⟨inCharts M N f x (f x), hf.contDiffAt (M.mem x) (N.mem _), ?_, ?_,
    inChart_pullback (hf.of_le hr) (M.mem x) (N.mem _)⟩
  · simp only [inCharts, Function.comp_apply, (M.chart x).left_inv (M.mem x)]
  · rw [jacmat_eq_jac, jac_flat]; rfl

variable [CurvatureAPI]

lemma nabla_pullback (hg : N.IsMetricAt 1 g (f x)) (hf : CdAt M N 2 f x)
    (hn : (jac M N f x).det ≠ 0) (hh : N.TensorAt 1 h (f x)) :
    M.nabla (M.pullback N f g) (M.pullback N f h) x =
      pull3 (N.nabla g h (f x)) (jac M N f x) := by
  obtain ⟨F, hF, hFx, hJ, hp⟩ := coordinates hf (by decide)
  have hg' := hFx.symm ▸ hg.coord
  rw [← hJ] at hn
  rw [Mfd.nabla, Coord.nabla_congr (hp _) (hp _), hg'.nabla_pullback hF hn, hFx, hJ]
  · rfl
  · rw [hFx]; exact hh _ (N.mem _)

lemma div_pullback (hg : N.IsMetricAt 1 g (f x)) (hf : CdAt M N 2 f x)
    (hn : (jac M N f x).det ≠ 0) (hh : N.TensorAt 1 h (f x)) :
    M.div (M.pullback N f g) (M.pullback N f h) x =
      (jac M N f x)ᵀ *ᵥ N.div g h (f x) := by
  obtain ⟨F, hF, hFx, hJ, hp⟩ := coordinates hf (by decide)
  have hg' := hFx.symm ▸ hg.coord
  rw [← hJ] at hn
  rw [Mfd.div, Coord.div_congr (hp _) (hp _), hg'.div_pullback hF hn, hFx, hJ]
  · rfl
  · rw [hFx]; exact hh _ (N.mem _)

lemma riemann_pullback (hg : N.IsMetricAt 2 g (f x)) (hf : CdAt M N 3 f x)
    (hn : (jac M N f x).det ≠ 0) :
    M.riemann (M.pullback N f g) x =
      pull4 (N.riemann g (f x)) (jac M N f x) := by
  obtain ⟨F, hF, hFx, hJ, hp⟩ := coordinates hf (by decide)
  have hg' := hFx.symm ▸ hg.coord
  rw [← hJ] at hn
  rw [Mfd.riemann, Coord.riemann_congr (hp _), hg'.riemann_pullback hF hn, hFx, hJ]
  rfl

lemma ricci_pullback (hg : N.IsMetricAt 2 g (f x)) (hf : CdAt M N 3 f x)
    (hn : (jac M N f x).det ≠ 0) :
    M.ricci (M.pullback N f g) x =
      M.pullback N f (N.ricci g) x := by
  obtain ⟨F, hF, hFx, hJ, hp⟩ := coordinates hf (by decide)
  have hg' := hFx.symm ▸ hg.coord
  rw [← hJ] at hn
  rw [Mfd.ricci, Coord.ricci_congr (hp _), hg'.ricci_pullback hF hn, Coord.pullback, hFx, hJ]
  rfl

lemma scalar_pullback (hg : N.IsMetricAt 2 g (f x)) (hf : CdAt M N 3 f x)
    (hn : (jac M N f x).det ≠ 0) :
    M.scalar (M.pullback N f g) x =
      N.scalar g (f x) := by
  obtain ⟨F, hF, hFx, hJ, hp⟩ := coordinates hf (by decide)
  have hg' := hFx.symm ▸ hg.coord
  rw [← hJ] at hn
  rw [Mfd.scalar, Coord.scalar_congr (hp _), hg'.scalar_pullback hF hn, hFx]
  rfl

lemma einstein_pullback (hg : N.IsMetricAt 2 g (f x)) (hf : CdAt M N 3 f x)
    (hn : (jac M N f x).det ≠ 0) :
    M.einstein (M.pullback N f g) x = M.pullback N f (N.einstein g) x := by
  rw [einstein_eq, hg.ricci_pullback hf hn, hg.scalar_pullback hf hn]
  unfold Mfd.pullback
  rw [einstein_eq, sub_pull, smul_pull]

lemma riemannApply_pullback (hg : N.IsMetricAt 2 g (f x)) (hf : CdAt M N 3 f x)
    (hn : (jac M N f x).det ≠ 0) (a b c d : V n) :
    M.riemannApply (M.pullback N f g) x a b c d = N.riemannApply g (f x)
      (jac M N f x *ᵥ a) (jac M N f x *ᵥ b) (jac M N f x *ᵥ c) (jac M N f x *ᵥ d) := by
  rw [riemannApply, hg.riemann_pullback hf hn, eval4_pull4]
  rfl

lemma riemannOp_pullback (hg : N.IsMetricAt 2 g (f x)) (hf : CdAt M N 3 f x)
    (hn : (jac M N f x).det ≠ 0) (b c d : V n) :
    jac M N f x *ᵥ M.riemannOp (M.pullback N f g) x b c d =
      N.riemannOp g (f x) (jac M N f x *ᵥ b) (jac M N f x *ᵥ c) (jac M N f x *ᵥ d) := by
  refine ext_bil_right hg.det_ne fun u => ?_
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_det_ne.mpr hn u
  rw [← bil_pullback, bil_riemannOp, bil_riemannOp, hg.riemannApply_pullback hf hn]

end

/-! ## Fixed chart formulas

Use `he.of_le ...` and `he.symm_cdAt (e.map_source hx)` for a global `IsChart`, or
`M.isChart p` and `cdAt_chart_symm hM hx` for preferred charts.
-/

variable {g h : M → Mat n n} {e : OpenPartialHomeomorph M (V n)}

private lemma det_symm_ne (he : IsChart M 1 e) (hx : x ∈ e.source) :
    (jac (flat n) M e.symm (e x)).det ≠ 0 := by
  intro hn
  have h := congrArg Matrix.det (he.jac_left_inv hx)
  rw [Matrix.det_mul, hn, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

private lemma at_symm {r : ℕ∞ω} (hg : M.IsMetricAt r g x) (hx : x ∈ e.source) :
    M.IsMetricAt r g (e.symm (e x)) := by rwa [e.left_inv hx]

variable [CurvatureAPI]

lemma riemann_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 3 e.symm (e x)) :
    Coord.riemann (M.inChart g e) (e x) =
      pull4 (M.riemann g x) (jac (flat n) M e.symm (e x)) := by
  rw [← riemann_flat, Mfd.inChart,
    (hg.at_symm hx).riemann_pullback hd (det_symm_ne he hx), e.left_inv hx]

lemma nabla_inChart (hg : M.IsMetricAt 1 g x) (hh : M.TensorAt 1 h x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 2 e.symm (e x)) :
    Coord.nabla (M.inChart g e) (M.inChart h e) (e x) =
      pull3 (M.nabla g h x) (jac (flat n) M e.symm (e x)) := by
  rw [← nabla_flat]
  unfold Mfd.inChart
  rw [(hg.at_symm hx).nabla_pullback hd (det_symm_ne he hx), e.left_inv hx]
  rwa [e.left_inv hx]

lemma div_inChart (hg : M.IsMetricAt 1 g x) (hh : M.TensorAt 1 h x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 2 e.symm (e x)) :
    Coord.div (M.inChart g e) (M.inChart h e) (e x) =
      (jac (flat n) M e.symm (e x))ᵀ *ᵥ M.div g h x := by
  rw [← div_flat]
  unfold Mfd.inChart
  rw [(hg.at_symm hx).div_pullback hd (det_symm_ne he hx), e.left_inv hx]
  rwa [e.left_inv hx]

lemma ricci_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 3 e.symm (e x)) :
    Coord.ricci (M.inChart g e) (e x) = M.inChart (M.ricci g) e (e x) := by
  rw [← ricci_flat]
  unfold Mfd.inChart
  exact (hg.at_symm hx).ricci_pullback hd (det_symm_ne he hx)

lemma scalar_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 3 e.symm (e x)) :
    Coord.scalar (M.inChart g e) (e x) = M.scalar g x := by
  rw [← scalar_flat]
  unfold Mfd.inChart
  rw [(hg.at_symm hx).scalar_pullback hd (det_symm_ne he hx), e.left_inv hx]

lemma einstein_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 3 e.symm (e x)) :
    Coord.einstein (M.inChart g e) (e x) = M.inChart (M.einstein g) e (e x) := by
  rw [← einstein_flat]
  unfold Mfd.inChart
  exact (hg.at_symm hx).einstein_pullback hd (det_symm_ne he hx)

lemma riemannApply_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 3 e.symm (e x))
    (a b c d : V n) :
    Coord.riemannApply (M.inChart g e) (e x)
      (jac M (flat n) e x *ᵥ a) (jac M (flat n) e x *ᵥ b)
      (jac M (flat n) e x *ᵥ c) (jac M (flat n) e x *ᵥ d) =
    M.riemannApply g x a b c d := by
  rw [Coord.riemannApply, hg.riemann_inChart he hx hd, eval4_pull4, riemannApply]
  simp only [Matrix.mulVec_mulVec, he.jac_left_inv hx, Matrix.one_mulVec]

lemma riemannOp_inChart (hg : M.IsMetricAt 2 g x)
    (he : IsChart M 1 e) (hx : x ∈ e.source) (hd : CdAt (flat n) M 3 e.symm (e x))
    (b c d : V n) :
    Coord.riemannOp (M.inChart g e) (e x)
      (jac M (flat n) e x *ᵥ b) (jac M (flat n) e x *ᵥ c) (jac M (flat n) e x *ᵥ d) =
    jac M (flat n) e x *ᵥ M.riemannOp g x b c d := by
  apply mulVec_injective_iff_det_ne.mpr (det_symm_ne he hx)
  rw [← riemannOp_flat, Mfd.inChart,
    (hg.at_symm hx).riemannOp_pullback hd (det_symm_ne he hx), e.left_inv hx]
  simp only [Matrix.mulVec_mulVec, he.jac_left_inv hx, Matrix.one_mulVec]

/-! ## Regularity and Bianchi -/

variable {p : M} {r s : ℕ∞ω}

private lemma eventually_chart (hg : M.IsMetricAt 2 g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) (hp : x ∈ (M.chart p).source) :
    ∀ᶠ z in 𝓝 (M.chart p x),
      M.inChart (M.ricci g) (M.chart p) z = Coord.ricci (M.inChart g (M.chart p)) z ∧
      M.scalar g ((M.chart p).symm z) = Coord.scalar (M.inChart g (M.chart p)) z ∧
      M.inChart (M.einstein g) (M.chart p) z = Coord.einstein (M.inChart g (M.chart p)) z := by
  let e := M.chart p
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e.left_inv hp] using (e.symm.continuousAt (e.map_source hp)).tendsto
  filter_upwards [e.open_target.mem_nhds (e.map_source hp), ht.eventually hM,
    ht.eventually (hg.eventually_of_eventually hM (by decide))] with z hz hr h
  have hx := e.map_target hz
  have he := M.isChart p
  have hd := cdAt_chart_symm hr hx
  have h1 := h.ricci_inChart he hx hd
  have h2 := h.scalar_inChart he hx hd
  have h3 := h.einstein_inChart he hx hd
  rw [e.right_inv hz] at h1 h2 h3
  exact ⟨h1.symm, h2.symm, h3.symm⟩

lemma ricci_chart (hg : M.IsMetricAt 2 g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) (hp : x ∈ (M.chart p).source) :
    M.inChart (M.ricci g) (M.chart p) =ᶠ[𝓝 (M.chart p x)]
      Coord.ricci (M.inChart g (M.chart p)) :=
  (hg.eventually_chart hM hp).mono fun _ h => h.1

lemma ricci_tensorAt (hg : M.IsMetricAt r g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) (hs : s + 2 ≤ r) :
    M.TensorAt s (M.ricci g) x := by
  intro p hp
  have hg' := hg.of_le ((self_le_add_left 2 s).trans hs)
  exact ((hg.chart hp).ricci_contDiffAt hs).congr_of_eventuallyEq (hg'.ricci_chart hM hp)

lemma scalar_chart (hg : M.IsMetricAt 2 g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) (hp : x ∈ (M.chart p).source) :
    M.scalar g ∘ (M.chart p).symm =ᶠ[𝓝 (M.chart p x)]
      Coord.scalar (M.inChart g (M.chart p)) :=
  (hg.eventually_chart hM hp).mono fun _ h => h.2.1

lemma scalar_contDiffAt (hg : M.IsMetricAt r g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) (hs : s + 2 ≤ r) (hp : x ∈ (M.chart p).source) :
    ContDiffAt ℝ s (M.scalar g ∘ (M.chart p).symm) (M.chart p x) := by
  have hg' := hg.of_le ((self_le_add_left 2 s).trans hs)
  exact ((hg.chart hp).scalar_contDiffAt hs).congr_of_eventuallyEq (hg'.scalar_chart hM hp)

lemma einstein_chart (hg : M.IsMetricAt 2 g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) (hp : x ∈ (M.chart p).source) :
    M.inChart (M.einstein g) (M.chart p) =ᶠ[𝓝 (M.chart p x)]
      Coord.einstein (M.inChart g (M.chart p)) :=
  (hg.eventually_chart hM hp).mono fun _ h => h.2.2

lemma einstein_tensorAt (hg : M.IsMetricAt r g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) (hs : s + 2 ≤ r) :
    M.TensorAt s (M.einstein g) x := by
  intro p hp
  have hg' := hg.of_le ((self_le_add_left 2 s).trans hs)
  exact ((hg.chart hp).einstein_contDiffAt hs).congr_of_eventuallyEq (hg'.einstein_chart hM hp)

lemma div_einstein (hg : M.IsMetricAt 3 g x)
    (hM : ∀ᶠ y in 𝓝 x, CdAt M M 3 id y) :
    M.div g (M.einstein g) x = 0 := by
  have hg' := hg.of_le (show 2 ≤ (3 : ℕ∞ω) by decide)
  rw [Mfd.div, Coord.div_congr (EventuallyEq.refl _ _) (hg'.einstein_chart hM (M.mem x))]
  exact hg.coord.div_einstein

end IsMetricAt
end Mfd

namespace Coord.IsMetricAt

variable [CurvatureAPI] {g : V n → Mat n n} {x : V n} {f : V n → V n}

lemma riemannApply_pullback (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x)
    (hn : (jacmat f x).det ≠ 0) (a b c d : V n) :
    riemannApply (Coord.pullback f g) x a b c d = riemannApply g (f x)
      (jacmat f x *ᵥ a) (jacmat f x *ᵥ b) (jacmat f x *ᵥ c) (jacmat f x *ᵥ d) := by
  rw [riemannApply, hg.riemann_pullback hf hn, eval4_pull4]
  rfl

lemma riemannOp_pullback (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 3 f x)
    (hn : (jacmat f x).det ≠ 0) (b c d : V n) :
    jacmat f x *ᵥ riemannOp (Coord.pullback f g) x b c d =
      riemannOp g (f x) (jacmat f x *ᵥ b) (jacmat f x *ᵥ c) (jacmat f x *ᵥ d) := by
  rw [jacmat_eq_jac] at hn ⊢
  rw [← Mfd.pullback_flat, ← Mfd.riemannOp_flat, ← Mfd.riemannOp_flat g]
  exact (Mfd.isMetricAt_flat_iff.mpr hg).riemannOp_pullback (cdAt_flat_iff.mpr hf) hn b c d

end Coord.IsMetricAt

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
