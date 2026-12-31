module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Implicit function theorem and transverse intersections

As for the inverse function theorem, the all-chart-pairs formulation permits
statements not requiring regularity assumptions on the atlases.

A small convenience API (`PullAt`) for such situations is included.

Strategy: with regular parameter manifold use the inverse function theorem.
In general this solves at least with C¹ regularity. For any continuous solution
test in each parameter chart; pulling back the equation preserves its regularity,
so we can use the regular case again.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Set Filter
open scoped Matrix Topology ContDiff

/-! ### Admissible precompositions -/

public section
variable {m n p : ℕ} {M : Mfd m} {N : Mfd n} {P : Mfd p} {k : ℕ∞ω}
  {f : M → N} {g : N → P} {x : M}

/-- A sufficient condition for preserving regularity by precomposition.
Like `CdAt`, except that for every source chart it suffices to have **some** good
target chart. This includes projections and chart inverses without requiring
regularity of the atlases. -/
structure PullAt (M : Mfd m) (N : Mfd n) (k : ℕ∞ω) (f : M → N) (x : M) : Prop where
  continuousAt : ContinuousAt f x
  exists_chart {a : M} : x ∈ (M.chart a).source →
    ∃ b : N, f x ∈ (N.chart b).source ∧
      ContDiffAt ℝ k (inCharts M N f a b) (M.chart a x)

lemma CdAt.pullAt (h : CdAt M N k f x) : PullAt M N k f x :=
  ⟨h.continuousAt, fun ha => ⟨_, N.mem _, h.contDiffAt ha (N.mem _)⟩⟩

lemma contDiffAt_inCharts_comp {a : M} {b : N} {c : P} (hc : ContinuousAt f x)
    (ha : x ∈ (M.chart a).source) (hb : f x ∈ (N.chart b).source)
    (hf : ContDiffAt ℝ k (inCharts M N f a b) (M.chart a x))
    (hg : ContDiffAt ℝ k (inCharts N P g b c) (N.chart b (f x))) :
    ContDiffAt ℝ k (inCharts M P (g ∘ f) a c) (M.chart a x) := by
  have he : inCharts M N f a b (M.chart a x) = N.chart b (f x) :=
    congrArg (N.chart b ∘ f) ((M.chart a).left_inv ha)
  rw [← he] at hg
  refine (hg.comp _ hf).congr_of_eventuallyEq ?_
  refine ((hc.tendsto.comp ((M.chart a).tendsto_symm ha)).eventually
    ((N.chart b).eventually_left_inverse hb)).mono ?_
  exact fun _ hz => congrArg (P.chart c ∘ g) hz.symm

lemma PullAt.comp (x : M) (hg : PullAt N P k g (f x)) (hf : PullAt M N k f x) :
    PullAt M P k (g ∘ f) x := by
  refine ⟨hg.continuousAt.comp hf.continuousAt, fun ha => ?_⟩
  obtain ⟨b, hb, hf'⟩ := hf.exists_chart ha
  obtain ⟨c, hc, hg'⟩ := hg.exists_chart hb
  exact ⟨c, hc, contDiffAt_inCharts_comp hf.continuousAt ha hb hf' hg'⟩

lemma CdAt.comp_pullAt (x : M) (hg : CdAt N P k g (f x)) (hf : PullAt M N k f x) :
    CdAt M P k (g ∘ f) x := by
  refine ⟨(hg.continuousAt.comp hf.continuousAt).continuousWithinAt, fun a c ha hc => ?_⟩
  obtain ⟨b, hb, hf'⟩ := hf.exists_chart ha
  exact (contDiffAt_inCharts_comp hf.continuousAt ha hb hf'
    (hg.contDiffAt hb hc)).contDiffWithinAt

lemma pullAt_chart_symm {a : M} {z : V m} (hz : z ∈ (M.chart a).target) :
    PullAt (flat m) M k (M.chart a).symm z :=
  ⟨(M.chart a).continuousAt_symm hz, fun _ => ⟨a, (M.chart a).map_target hz,
    contDiffAt_id.congr_of_eventuallyEq ((M.chart a).symm.eventually_left_inverse hz)⟩⟩

lemma pullAt_id : PullAt M M k id x :=
  ⟨continuousAt_id, fun {a} ha => ⟨a, ha, contDiffAt_id.congr_of_eventuallyEq
    ((M.chart a).symm.eventually_left_inverse ((M.chart a).map_source ha))⟩⟩

lemma PullAt.prodMk {h : M → P} (hf : PullAt M N k f x) (hh : PullAt M P k h x) :
    PullAt M (N ×ᵐ P) k (fun z => (f z, h z)) x := by
  refine ⟨hf.continuousAt.prodMk_nhds hh.continuousAt, fun ha => ?_⟩
  obtain ⟨b, hb, hf'⟩ := hf.exists_chart ha
  obtain ⟨c, hc, hh'⟩ := hh.exists_chart ha
  exact ⟨(b, c), ⟨⟨hb, hc⟩, trivial⟩,
    (vprod n p).contDiff.contDiffAt.comp _ (hf'.prodMk hh')⟩

variable {u : M → N × P}

lemma PullAt.fst (h : PullAt M (N ×ᵐ P) k u x) :
    PullAt M N k (fun z => (u z).1) x := by
  refine ⟨h.continuousAt.fst, fun ha => ?_⟩
  obtain ⟨b, hb, h'⟩ := h.exists_chart ha
  rw [inCharts_prod, ContinuousLinearEquiv.comp_contDiffAt_iff] at h'
  exact ⟨b.1, hb.1.1, h'.fst⟩

lemma PullAt.snd (h : PullAt M (N ×ᵐ P) k u x) :
    PullAt M P k (fun z => (u z).2) x := by
  refine ⟨h.continuousAt.snd, fun ha => ?_⟩
  obtain ⟨b, hb, h'⟩ := h.exists_chart ha
  rw [inCharts_prod, ContinuousLinearEquiv.comp_contDiffAt_iff] at h'
  exact ⟨b.2, hb.1.2, h'.snd⟩

lemma pullAt_fst {z : M × N} : PullAt (M ×ᵐ N) M k Prod.fst z :=
  (pullAt_id (M := M ×ᵐ N)).fst

lemma pullAt_snd {z : M × N} : PullAt (M ×ᵐ N) N k Prod.snd z :=
  (pullAt_id (M := M ×ᵐ N)).snd

lemma cdAt_of_forall_chart_symm (hc : ContinuousAt f x)
    (h : ∀ a, x ∈ (M.chart a).source →
      CdAt (flat m) N k (f ∘ (M.chart a).symm) (M.chart a x)) :
    CdAt M N k f x := by
  refine ⟨hc.continuousWithinAt, fun a b ha hb => (h a ha).2 (M.chart a x) b trivial ?_⟩
  rwa [Function.comp_apply, (M.chart a).left_inv ha]

end

attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ### Implicit function theorem -/

variable {m n : ℕ} {k : ℕ∞ω} {X : Mfd m} {x : X} {T : Mfd n} {t : T}

section
variable {N : Mfd n} {f : X × T → N}

public lemma det_jac_fst_prod_ne (h : CdAt (X ×ᵐ T) N 1 f (x, t))
    (hd : (jac T N (fun s => f (x, s)) t).det ≠ 0) :
    (jac (X ×ᵐ T) (X ×ᵐ N) (fun z => (z.1, f z)) (x, t)).det ≠ 0 := by
  rw [jac_prodMk (cd_fst X.reg_one _) h, jac_fst]
  intro h0
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  obtain ⟨⟨a, b⟩, rfl⟩ := (vprod m n).surjective w
  rw [vstack_mulVec, fstMat_mulVec_vprod, ← map_zero (vprod m n),
    (vprod m n).injective.eq_iff] at he
  obtain rfl : a = 0 := congrArg Prod.fst he
  refine hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨b, ?_, ?_⟩)
  · rintro rfl; exact hw (map_zero (vprod m n))
  · rw [jac_partial_right h]; exact congrArg Prod.snd he

lemma CdAt.implicit_reg (h : CdAt (X ×ᵐ T) N k f (x, t)) (hk : 1 ≤ k)
    (hd : (jac T N (fun s => f (x, s)) t).det ≠ 0) (hr : Reg X k) :
    ∃ u : X → T, CdAt X T k u x ∧ u x = t ∧
      ∀ᶠ z in 𝓝 (x, t), f z = f (x, t) ↔ u z.1 = z.2 := by
  obtain ⟨e, hx, he, he'⟩ := ((cd_fst hr _).prodMk h).local_inverse' hk
    (det_jac_fst_prod_ne (h.of_le hk) hd)
  let i (y : X) := (y, f (x, t))
  have hi : CdAt X (X ×ᵐ N) k i x := (hr x).prodMk cdAt_const
  have hix : i x = e (x, t) := congrFun he (x, t)
  refine ⟨fun y => (e.symm (i y)).2, (CdAt.comp x he' hi).snd, ?_, ?_⟩
  · dsimp only
    rw [hix, e.left_inv hx]
  have hi' : i x ∈ e.target := hix ▸ e.map_source hx
  filter_upwards [e.eventually_left_inverse hx,
    continuousAt_fst.eventually (hi.continuousAt.eventually
      (e.symm.eventually_left_inverse hi'))] with z hz hez
  constructor
  · intro hf
    have hzi : i z.1 = e z := (congrArg (Prod.mk z.1) hf.symm).trans (congrFun he z)
    rw [hzi, hz]
  · intro hu
    have hez' := (congrFun he _).trans hez
    have hx' := congrArg Prod.fst hez'
    have hg : e.symm (i z.1) = z := Prod.ext hx' hu
    rw [hg] at hez'
    exact congrArg Prod.snd hez'

lemma CdAt.of_implicit_reg {u : X → T}
    (h : CdAt (X ×ᵐ T) N k f (x, u x)) (hk : 1 ≤ k)
    (hd : (jac T N (fun s => f (x, s)) (u x)).det ≠ 0) (hr : Reg X k)
    (hu : ContinuousAt u x) (he : ∀ᶠ y in 𝓝 x, f (y, u y) = f (x, u x)) :
    CdAt X T k u x := by
  obtain ⟨v, hv, -, he'⟩ := h.implicit_reg hk hd hr
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [he, (tendsto_id.prodMk_nhds hu).eventually he'] with y hy hy'
  exact (hy'.mp hy).symm

public lemma CdAt.of_implicit {u : X → T}
    (h : CdAt (X ×ᵐ T) N k f (x, u x)) (hk : 1 ≤ k)
    (hd : (jac T N (fun s => f (x, s)) (u x)).det ≠ 0)
    (hu : ContinuousAt u x) (he : ∀ᶠ y in 𝓝 x, f (y, u y) = f (x, u x)) :
    CdAt X T k u x := by
  refine cdAt_of_forall_chart_symm hu fun a ha => ?_
  let e := X.chart a
  let b := e x
  have hb : e.symm b = x := e.left_inv ha
  rw [← hb] at h hu hd he
  let F (z : V m × T) := f (e.symm z.1, z.2)
  have hl : PullAt (flat m ×ᵐ T) X k (e.symm ∘ Prod.fst) (b, u (e.symm b)) :=
    PullAt.comp _ (pullAt_chart_symm (e.map_source ha)) pullAt_fst
  have hF : CdAt (flat m ×ᵐ T) N k F (b, u (e.symm b)) :=
    CdAt.comp_pullAt _ (by exact h) (hl.prodMk pullAt_snd)
  have hc := e.continuousAt_symm (e.map_source ha)
  exact CdAt.of_implicit_reg hF hk hd reg_flat (hu.comp hc) (hc.eventually he)

/-- Implicit function theorem solving for the second variable. -/
public lemma CdAt.implicit (h : CdAt (X ×ᵐ T) N k f (x, t)) (hk : 1 ≤ k)
    (hd : (jac T N (fun s => f (x, s)) t).det ≠ 0) :
    ∃ u : X → T, CdAt X T k u x ∧ u x = t ∧
      ∀ᶠ z in 𝓝 (x, t), f z = f (x, t) ↔ u z.1 = z.2 := by
  obtain ⟨u, hu, rfl, he⟩ := (h.of_le hk).implicit_reg le_rfl hd X.reg_one
  refine ⟨u, h.of_implicit hk hd hu.continuousAt ?_, rfl, he⟩
  exact ((tendsto_id.prodMk_nhds hu.continuousAt).eventually he).mono fun y hy => hy.mpr rfl

end

public section
variable {p : ℕ}

lemma CdAt.section_right {N : Mfd p} {f : X × T → N}
    (h : CdAt (X ×ᵐ T) N k f (x, t)) :
    CdAt T N k (fun s => f (x, s)) t :=
  h.comp_pullAt t (cdAt_const.pullAt.prodMk pullAt_id)

lemma CdAt.section_left {N : Mfd p} {f : X × T → N}
    (h : CdAt (X ×ᵐ T) N k f (x, t)) :
    CdAt X N k (fun y => f (y, t)) x :=
  CdAt.comp_pullAt x (by exact h) (pullAt_id.prodMk cdAt_const.pullAt)

lemma CdAt.implicit_eq {N : Mfd n} {f g : X × T → N}
    (hf : CdAt (X ×ᵐ T) N k f (x, t)) (hg : CdAt (X ×ᵐ T) N k g (x, t)) (hk : 1 ≤ k)
    (he : f (x, t) = g (x, t))
    (hd : (jac T N (fun s => f (x, s)) t - jac T N (fun s => g (x, s)) t).det ≠ 0) :
    ∃ u : X → T, CdAt X T k u x ∧ u x = t ∧
      ∀ᶠ z in 𝓝 (x, t), f z = g z ↔ u z.1 = z.2 := by
  let e := N.chart (f (x, t))
  let F (z : X × T) := e (f z) - e (g z)
  have h₁ := N.mem (f (x, t))
  have h₂ : g (x, t) ∈ e.source := by rw [← he]; exact h₁
  have hF : CdAt (X ×ᵐ T) (flat n) k F (x, t) := (hf.chart h₁).sub (hg.chart h₂)
  have hJ₁ : HasJacAt T (flat n) (fun s => e (f (x, s))) (jac T N (fun s => f (x, s)) t) t :=
    (hf.chart h₁).section_right.hasJacAt hk
  have hJ₂ : HasJacAt T (flat n) (fun s => e (g (x, s))) (jac T N (fun s => g (x, s)) t) t := by
    dsimp only [e]
    rw [he]
    exact (hg.chart (N.mem _)).section_right.hasJacAt hk
  have hJ : jac T (flat n) (fun s => F (x, s)) t = _ := (hJ₁.sub hJ₂).jac
  obtain ⟨u, hu, hu', hu''⟩ := hF.implicit hk (by rwa [hJ])
  refine ⟨u, hu, hu', ?_⟩
  filter_upwards [hu'', hf.continuousAt (e.open_source.mem_nhds h₁),
    hg.continuousAt (e.open_source.mem_nhds h₂)] with z hz hf' hg'
  have h0 : F (x, t) = 0 := sub_eq_zero.mpr (congrArg e he)
  rw [← hz, h0]
  exact (e.injOn.eq_iff hf' hg').symm.trans sub_eq_zero.symm

variable {Y : Mfd p} {y : Y} {N : Mfd (n + p)} {f : X × T → N}

attribute [local irreducible] jac

/-- A transverse intersection of complementary dimensional parametrized surfaces
persists and is locally unique as both surfaces vary. -/
lemma CdAt.transverse' {g : X × Y → N}
    (hf : CdAt (X ×ᵐ T) N k f (x, t)) (hg : CdAt (X ×ᵐ Y) N k g (x, y)) (hk : 1 ≤ k)
    (he : f (x, t) = g (x, y))
    (hd : ∀ a b, jac T N (fun s => f (x, s)) t *ᵥ a =
      jac Y N (fun z => g (x, z)) y *ᵥ b → a = 0 ∧ b = 0) :
    ∃ u : X → T × Y, CdAt X (T ×ᵐ Y) k u x ∧ u x = (t, y) ∧
      ∀ᶠ z in 𝓝 (x, t, y), f (z.1, z.2.1) = g (z.1, z.2.2) ↔ u z.1 = z.2 := by
  let F := fun z : X × T × Y => f (z.1, z.2.1)
  let G := fun z : X × T × Y => g (z.1, z.2.2)
  have hF : CdAt (X ×ᵐ T ×ᵐ Y) N k F (x, t, y) :=
    CdAt.comp_pullAt _ (by exact hf) (pullAt_fst.prodMk pullAt_snd.fst)
  have hG : CdAt (X ×ᵐ T ×ᵐ Y) N k G (x, t, y) :=
    CdAt.comp_pullAt _ (by exact hg) (pullAt_fst.prodMk pullAt_snd.snd)
  refine hF.implicit_eq hG hk he ?_
  have hJ : jac (T ×ᵐ Y) N (fun z => F (x, z)) (t, y) =
      jac T N (fun s => f (x, s)) t * fstMat n p :=
    ((hf.section_right.hasJacAt hk).comp (t, y) hasJacAt_fst).jac
  have hK : jac (T ×ᵐ Y) N (fun z => G (x, z)) (t, y) =
      jac Y N (fun s => g (x, s)) y * sndMat n p :=
    ((hg.section_right.hasJacAt hk).comp (t, y) hasJacAt_snd).jac
  intro h
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨⟨a, b⟩, rfl⟩ := (vprod n p).surjective v
  rw [hJ, hK, Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, fstMat_mulVec_vprod, sndMat_mulVec_vprod] at h0
  obtain ⟨rfl, rfl⟩ := hd a b h0
  exact hv (map_zero (vprod n p))

lemma CdAt.transverse {σ : Y → N}
    (hf : CdAt (X ×ᵐ T) N k f (x, t)) (hσ : CdAt Y N k σ y) (hk : 1 ≤ k)
    (he : f (x, t) = σ y)
    (hd : ∀ a b, jac T N (fun s => f (x, s)) t *ᵥ a =
      jac Y N σ y *ᵥ b → a = 0 ∧ b = 0) :
    ∃ u : X → T × Y, CdAt X (T ×ᵐ Y) k u x ∧ u x = (t, y) ∧
      ∀ᶠ z in 𝓝 (x, t, y), f (z.1, z.2.1) = σ z.2.2 ↔ u z.1 = z.2 :=
  hf.transverse' (hσ.comp_snd (x, y)) hk he hd

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
