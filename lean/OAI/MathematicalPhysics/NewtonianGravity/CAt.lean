module

public import OAI.MathematicalPhysics.NewtonianGravity.Primitive

/-!
# Local smoothness and secants (Hadamard lemma)

* `OAI.MathematicalPhysics.NewtonianGravity.CAt n f x`: `ContDiffAt ℝ n f` on a neighborhood (distinction only when `n = ∞`).
* `CAt.exists_implicit`, `CAt.of_implicit`: implicit function theorem and
  regularity criterion (also for plain `ContDiffAt`).
* `OAI.MathematicalPhysics.NewtonianGravity.secantL f x y`: a continuous linear map with `secantL f x y (y-x) = f y - f x` if
  smooth along the segment; itself smooth losing one derivative.
* `OAI.MathematicalPhysics.NewtonianGravity.hdmd`: divide by last vector variable y in f(x, y) - f(x, 0).
* `OAI.MathematicalPhysics.NewtonianGravity.divLast`: divide by last scalar variable.

The distinction plain `ContDiffAt` vs `CAt` is useful e.g. when obtaining sections
smooth in a neighborhood by implicit functions.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity

@[expose] public section

noncomputable section

section
open Set Filter
open scoped Topology ContDiff

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m : ℕ∞ω}

section
variable {x : E} {f : E → F}

/-- Locally `C^n`; when `n = ∞`, requires *one* neighborhood for all derivatives. -/
def CAt (n : ℕ∞ω) (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y

theorem CAt.ev (hf : CAt n f x) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y := hf

theorem CAt.eventually (hf : CAt n f x) : ∀ᶠ y in 𝓝 x, CAt n f y :=
  eventually_eventually_nhds.mpr hf.ev

theorem CAt.contDiffAt (hf : CAt n f x) : ContDiffAt ℝ n f x :=
  hf.ev.self_of_nhds

theorem CAt.continuousAt (hf : CAt n f x) : ContinuousAt f x :=
  hf.contDiffAt.continuousAt

theorem CAt.differentiableAt (hf : CAt n f x) (hn : n ≠ 0) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt hn

theorem CAt.of_le (hf : CAt n f x) (hm : m ≤ n) : CAt m f x :=
  hf.ev.mono fun _ hy => hy.of_le hm

theorem CAt.congr_of_eventuallyEq (hf : CAt n f x) {g : E → F} (h : g =ᶠ[𝓝 x] f) :
    CAt n g x :=
  hf.ev.mp ((eventually_eventually_nhds.mpr h).mono fun _ he hy => hy.congr_of_eventuallyEq he)

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.cAt (hf : ContDiffAt ℝ n f x) (hn :
    n ≠ ∞) : CAt n f x :=
  hf.eventually hn

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiff.cAt (hf : ContDiff ℝ n f) : CAt n f x :=
  .of_forall fun _ => hf.contDiffAt

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.AnalyticAt.cAt [CompleteSpace F] (hf :
    AnalyticAt ℝ f x) : CAt n f x :=
  (ContDiffAt.cAt (hf.contDiffAt (n := ω)) (by decide)).of_le le_top

namespace CAt

theorem comp (x : E) {g : F → G} (hg : CAt n g (f x)) (hf : CAt n f x) :
    CAt n (g ∘ f) x :=
  ((hf.continuousAt.eventually hg.ev).and hf.ev).mono fun y h => h.1.comp y h.2

theorem fun_comp (x : E) {g : F → G} (hg : CAt n g (f x)) (hf : CAt n f x) :
    CAt n (fun y => g (f y)) x :=
  hg.comp x hf

theorem const {c : F} : CAt n (fun _ => c) x := ContDiff.cAt contDiff_const

theorem id : CAt n (fun y => y) x := ContDiff.cAt contDiff_id

theorem fderiv_right (hf : CAt n f x) (hm : m + 1 ≤ n) : CAt m (fderiv ℝ f) x :=
  hf.ev.mono fun _ hy => hy.fderiv_right hm

end CAt

theorem cAt_fst {p : E × F} : CAt n Prod.fst p := ContDiff.cAt contDiff_fst

theorem cAt_snd {p : E × F} : CAt n Prod.snd p := ContDiff.cAt contDiff_snd

namespace CAt

theorem fst {f : E → F × G} (hf : CAt n f x) : CAt n (fun y => (f y).1) x :=
  cAt_fst.comp x hf

theorem snd {f : E → F × G} (hf : CAt n f x) : CAt n (fun y => (f y).2) x :=
  cAt_snd.comp x hf

theorem neg (hf : CAt n f x) : CAt n (fun y => -(f y)) x :=
  hf.ev.mono fun _ hy => hy.neg

theorem prodMk {g : E → G} (hf : CAt n f x) (hg : CAt n g x) :
    CAt n (fun y => (f y, g y)) x :=
  (hf.ev.and hg.ev).mono fun _ h => h.1.prodMk h.2

theorem add {g : E → F} (hf : CAt n f x) (hg : CAt n g x) :
    CAt n (fun y => f y + g y) x :=
  (hf.ev.and hg.ev).mono fun _ h => h.1.add h.2

theorem sub {g : E → F} (hf : CAt n f x) (hg : CAt n g x) :
    CAt n (fun y => f y - g y) x :=
  (hf.ev.and hg.ev).mono fun _ h => h.1.sub h.2

theorem smul {f : E → ℝ} {g : E → F} (hf : CAt n f x) (hg : CAt n g x) :
    CAt n (fun y => f y • g y) x :=
  (hf.ev.and hg.ev).mono fun _ h => h.1.smul h.2

theorem clm_apply {f : E → F →L[ℝ] G} {g : E → F} (hf : CAt n f x) (hg : CAt n g x) :
    CAt n (fun y => f y (g y)) x :=
  (hf.ev.and hg.ev).mono fun _ h => h.1.clm_apply h.2

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem mul {f : E → 𝔸} {g : E → 𝔸} (hf : CAt n f x) (hg : CAt n g x) :
    CAt n (fun y => f y * g y) x :=
  (hf.ev.and hg.ev).mono fun _ h => h.1.mul h.2

theorem pow {f : E → 𝔸} (hf : CAt n f x) (k : ℕ) : CAt n (fun y => f y ^ k) x :=
  hf.ev.mono fun _ h => h.pow k

theorem inv {f : E → ℝ} (hf : CAt n f x) (hne : f x ≠ 0) :
    CAt n (fun y => (f y)⁻¹) x :=
  (hf.ev.and (hf.continuousAt.eventually_ne hne)).mono fun _ h => h.1.inv h.2

theorem div {f g : E → ℝ} (hf : CAt n f x) (hg : CAt n g x) (hne : g x ≠ 0) :
    CAt n (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hne)

end CAt

end

section Implicit
variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
  {x : E} {y : F} {f : E × F → G}

/-- Regularity of a solution of an implicit equation. -/
theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.of_implicit {g : E → F}
    (hf : ContDiffAt ℝ n f (x, g x)) (hn : n ≠ 0)
    (hc : ContinuousAt g x) (hs : ∀ᶠ a in 𝓝 x, f (a, g a) = 0)
    (hi : (fderiv ℝ (fun b => f (x, b)) (g x)).IsInvertible) :
    ContDiffAt ℝ n g x := by
  obtain ⟨g', _, hg', _, h⟩ := exists_implicit hf hn hs.self_of_nhds hi
  exact hg'.congr_of_eventuallyEq
    ((((continuousAt_id.prodMk_nhds hc).eventually h).and hs).mono fun _ e => (e.1.mp e.2).symm)

/-- Regularity of a solution of an implicit equation. -/
theorem CAt.of_implicit {g : E → F}
    (hf : CAt n f (x, g x)) (hn : n ≠ 0)
    (hc : ContinuousAt g x) (hs : ∀ᶠ a in 𝓝 x, f (a, g a) = 0)
    (hi : (fderiv ℝ (fun b => f (x, b)) (g x)).IsInvertible) :
    CAt n g x := by
  have hg := ContDiffAt.of_implicit hf.contDiffAt hn hc hs hi
  have h0 : 0 ≤ n := bot_le
  have hd := hf.contDiffAt.fderiv (f := fun a b => f (a, b)) (hg.of_le h0)
    (by rw [zero_add]; exact ENat.one_le_iff_ne_zero_withTop.mpr hn)
  have hdi : ∀ᶠ a in 𝓝 x, (fderiv ℝ (fun b => f (a, b)) (g a)).IsInvertible :=
    hd.continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds hi)
  unfold CAt
  filter_upwards [(continuousAt_id.prodMk_nhds hc).eventually hf.ev,
    (hg.of_le h0).eventually (by decide), eventually_eventually_nhds.mpr hs, hdi] with
    _ hf' hc' hs' hi' using (ContDiffAt.of_implicit hf') hn hc'.continuousAt hs' hi'

/-- Implicit function theorem on neighborhoods. -/
theorem CAt.exists_implicit (hf : CAt n f (x, y)) (hn : n ≠ 0)
    (h0 : f (x, y) = 0) (hi : (fderiv ℝ (fun b => f (x, b)) y).IsInvertible) :
    ∃ g : E → F, g x = y ∧ CAt n g x ∧ (∀ᶠ a in 𝓝 x, f (a, g a) = 0) ∧
      ∀ᶠ p in 𝓝 (x, y), f p = 0 ↔ g p.1 = p.2 := by
  obtain ⟨g, rfl, hg, hs, hu⟩ := OAI.MathematicalPhysics.NewtonianGravity.exists_implicit
    hf.contDiffAt hn h0 hi
  exact ⟨g, rfl, hf.of_implicit hn hg.continuousAt hs hi, hs, hu⟩

/-- Local inversion. -/
theorem CAt.exists_inverse {f : E → F} (hf : CAt n f x) (hn : n ≠ 0)
    (hi : (fderiv ℝ f x).IsInvertible) :
    ∃ g : F → E, g (f x) = x ∧ CAt n g (f x) ∧
      (∀ᶠ b in 𝓝 (f x), f (g b) = b) ∧ (∀ᶠ a in 𝓝 x, g (f a) = a) := by
  obtain ⟨g, gx, hg, h₁, h₂⟩ := ((hf.comp (f x, x) cAt_snd).sub cAt_fst).exists_implicit hn
    (sub_self _) (by simpa only [Function.comp_apply, fderiv_sub_const])
  exact ⟨g, gx, hg, h₁.mono fun _ h => sub_eq_zero.mp h,
    ((hf.continuousAt.prodMk_nhds continuousAt_id).eventually h₂).mono fun _ h =>
      h.mp (sub_self _)⟩

end Implicit

theorem isInvertible_real {A : ℝ →L[ℝ] ℝ} (h : A 1 ≠ 0) : A.IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h), ContinuousLinearMap.ext_ring (one_mul _)⟩

theorem fderiv_isInvertible_real {f : ℝ → ℝ} {x : ℝ} (h : deriv f x ≠ 0) :
    (fderiv ℝ f x).IsInvertible := isInvertible_real h

section Secant
open AffineMap

/-- Averaged derivative on the segment from x to y. -/
def secantL (f : E → F) (x y : E) : E →L[ℝ] F :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (lineMap x y t)

variable {x y : E}

private theorem line_cd {q : (E × E) × ℝ} :
    ContDiffAt ℝ n (fun p => lineMap p.1.1 p.1.2 p.2) q := by
  simp only [lineMap_apply_module']
  exact (contDiffAt_snd.smul
    (contDiffAt_fst.snd.sub contDiffAt_fst.fst)).add contDiffAt_fst.fst

private theorem line_mem {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    lineMap x y t ∈ segment ℝ x y := by
  rw [segment_eq_image_lineMap]
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨_, ht, rfl⟩

theorem eventually_segment {P : E → Prop} (h : ∀ z ∈ segment ℝ x y, ∀ᶠ u in 𝓝 z, P u) :
    ∀ᶠ p in 𝓝 (x, y), ∀ z ∈ segment ℝ p.1 p.2, P z := by
  rw [segment_eq_image_lineMap, forall_mem_image] at h
  simp only [segment_eq_image_lineMap, forall_mem_image]
  exact isCompact_Icc.eventually_forall_of_forall_eventually fun _ ht =>
    (line_cd (n := 0)).continuousAt.eventually (h ht)

private theorem diag {P : E → Prop} (h : P x) : ∀ z ∈ segment ℝ x x, P z := by
  simpa only [segment_same, mem_singleton_iff, forall_eq] using h

variable [CompleteSpace F] {f : E → F}

theorem secantL_self : secantL f x x = fderiv ℝ f x := by
  simp only [secantL, lineMap_same_apply, intervalIntegral.integral_const, sub_zero, one_smul]

theorem secantL_apply (hf : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ n f z) (hn : n ≠ 0) :
    secantL f x y (y - x) = f y - f x := by
  have hc : ContinuousOn (fun t => fderiv ℝ f (lineMap x y t)) (uIcc (0 : ℝ) 1) :=
    fun _ ht => (((hf _ (line_mem ht)).continuousAt_fderiv hn).comp
      hasDerivAt_lineMap.continuousAt).continuousWithinAt
  rw [secantL, ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (lineMap x y t))
      _ ((hc.clm_apply continuousOn_const).intervalIntegrable),
    lineMap_apply_zero, lineMap_apply_one]
  exact fun t ht =>
    ((hf _ (line_mem ht)).differentiableAt hn).hasFDerivAt.comp_hasDerivAt t hasDerivAt_lineMap

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.eventually_secantL_apply (hf :
    ContDiffAt ℝ n f x) (hn : n ≠ 0) :
    ∀ᶠ p in 𝓝 (x, x), secantL f p.1 p.2 (p.2 - p.1) = f p.2 - f p.1 :=
  let hf' := hf.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  (eventually_segment (diag (hf'.eventually (by decide)))).mono
    fun _ hz => secantL_apply hz one_ne_zero

theorem contDiffAt_secantL (hf : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ n f z)
    (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : E × E => secantL f p.1 p.2) (x, y) :=
  contDiffAt_intervalIntegral fun t ht =>
    ((hf _ (line_mem ht)).fderiv_right hm).comp ((x, y), t) line_cd

theorem cAt_secantL (hf : ∀ z ∈ segment ℝ x y, CAt n f z) (hm : m + 1 ≤ n) :
    CAt m (fun p : E × E => secantL f p.1 p.2) (x, y) :=
  (eventually_segment hf).mono fun _ hz => contDiffAt_secantL hz hm

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.secantL (hf : ContDiffAt ℝ n f x)
    (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun p : E × E => OAI.MathematicalPhysics.NewtonianGravity.secantL f p.1 p.2) (x, x) :=
  contDiffAt_secantL (diag hf) hm

theorem CAt.secantL (hf : CAt n f x) (hm : m + 1 ≤ n) :
    CAt m (fun p : E × E => OAI.MathematicalPhysics.NewtonianGravity.secantL f p.1 p.2) (x, x) :=
  cAt_secantL (diag hf) hm

end Secant

section Hadamard

/-- Hadamard divided difference in the last vector variable y from y = 0. -/
def hdmd (f : E × F → G) (p : E × F) : F →L[ℝ] G :=
  secantL f (p.1, 0) p ∘L .inr ℝ E F

/-- Divide `f(x, t)-f(x, 0)` by scalar t. -/
def divLast (f : E × ℝ → G) (p : E × ℝ) : G :=
  hdmd f p 1

variable {x : E} {y : F}

private theorem prod_cd :
    ContDiffAt ℝ n (fun p : E × F => ((p.1, (0 : F)), p)) (x, y) :=
  (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_id

private theorem eventually_prod_segment {P : E × F → Prop}
    (hf : ∀ z ∈ segment ℝ (x, 0) (x, y), ∀ᶠ u in 𝓝 z, P u) :
    ∀ᶠ p in 𝓝 (x, y), ∀ z ∈ segment ℝ (p.1, 0) p, P z :=
  (prod_cd (n := 0)).continuousAt.eventually (eventually_segment hf)

variable [CompleteSpace G] {f : E × F → G}

theorem hdmd_zero : hdmd f (x, 0) = fderiv ℝ f (x, 0) ∘L .inr ℝ E F := by
  rw [hdmd, secantL_self]

theorem hdmd_apply (hf : ∀ z ∈ segment ℝ (x, 0) (x, y), ContDiffAt ℝ n f z)
    (hn : n ≠ 0) :
    hdmd f (x, y) y = f (x, y) - f (x, 0) := by
  change secantL f (x, 0) (x, y) (0, y) = _
  simpa only [Prod.mk_sub_mk, sub_self, sub_zero] using secantL_apply hf hn

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.eventually_hdmd_apply (hf :
    ContDiffAt ℝ n f (x, 0)) (hn : n ≠ 0) :
    ∀ᶠ p in 𝓝 (x, 0), hdmd f p p.2 = f p - f (p.1, 0) :=
  let hf' := hf.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  (eventually_prod_segment (P := ContDiffAt ℝ 1 f)
    (x := x) (y := 0) (diag (hf'.eventually (by decide)))).mono fun _ hz =>
    hdmd_apply hz one_ne_zero

theorem contDiffAt_hdmd (hf : ∀ z ∈ segment ℝ (x, 0) (x, y), ContDiffAt ℝ n f z)
    (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (hdmd f) (x, y) :=
  ((contDiffAt_secantL hf hm).comp
    (f := fun p : E × F => ((p.1, (0 : F)), p)) (x, y) prod_cd).clm_comp
      (contDiffAt_const (c := ContinuousLinearMap.inr ℝ E F))

theorem cAt_hdmd (hf : ∀ z ∈ segment ℝ (x, 0) (x, y), CAt n f z)
    (hm : m + 1 ≤ n) :
    CAt m (hdmd f) (x, y) :=
  (eventually_prod_segment hf).mono fun _ hz => contDiffAt_hdmd hz hm

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.hdmd (hf : ContDiffAt ℝ n f (x, 0))
    (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (OAI.MathematicalPhysics.NewtonianGravity.hdmd f) (x, 0) :=
  contDiffAt_hdmd (diag hf) hm

theorem CAt.hdmd (hf : CAt n f (x, 0)) (hm : m + 1 ≤ n) :
    CAt m (OAI.MathematicalPhysics.NewtonianGravity.hdmd f) (x, 0) :=
  cAt_hdmd (diag hf) hm

end Hadamard

section
variable [CompleteSpace G] {f : E × ℝ → G} {x : E} {y : ℝ}

theorem divLast_zero : divLast f (x, 0) = fderiv ℝ f (x, 0) (0, 1) := by
  rw [divLast, hdmd_zero]
  rfl

theorem smul_divLast (hf : ∀ z ∈ segment ℝ (x, 0) (x, y), ContDiffAt ℝ n f z)
    (hn : n ≠ 0) :
    y • divLast f (x, y) = f (x, y) - f (x, 0) := by
  rw [divLast, ← map_smul, smul_eq_mul, mul_one, hdmd_apply hf hn]

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.eventually_smul_divLast (hf :
    ContDiffAt ℝ n f (x, 0)) (hn : n ≠ 0) :
    ∀ᶠ p in 𝓝 (x, 0), p.2 • divLast f p = f p - f (p.1, 0) :=
  let hf' := hf.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)
  (eventually_prod_segment (P := ContDiffAt ℝ 1 f)
    (x := x) (y := 0) (diag (hf'.eventually (by decide)))).mono fun _ hz =>
    smul_divLast hz one_ne_zero

theorem contDiffAt_divLast (hf : ∀ z ∈ segment ℝ (x, 0) (x, y), ContDiffAt ℝ n f z)
    (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (divLast f) (x, y) :=
  (contDiffAt_hdmd hf hm).clm_apply contDiffAt_const

theorem cAt_divLast (hf : ∀ z ∈ segment ℝ (x, 0) (x, y), CAt n f z)
    (hm : m + 1 ≤ n) :
    CAt m (divLast f) (x, y) :=
  (eventually_prod_segment hf).mono fun _ hz => contDiffAt_divLast hz hm

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.ContDiffAt.divLast (hf :
    ContDiffAt ℝ n f (x, 0)) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (OAI.MathematicalPhysics.NewtonianGravity.divLast f) (x, 0) :=
  contDiffAt_divLast (diag hf) hm

theorem CAt.divLast (hf : CAt n f (x, 0)) (hm : m + 1 ≤ n) :
    CAt m (OAI.MathematicalPhysics.NewtonianGravity.divLast f) (x, 0) :=
  cAt_divLast (diag hf) hm

end

end

end

end

end OAI.MathematicalPhysics.NewtonianGravity
