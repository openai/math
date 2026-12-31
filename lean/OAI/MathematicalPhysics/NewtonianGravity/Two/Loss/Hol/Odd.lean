module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Mat
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PortDefs
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Transverse variations on a collinear passage

* `oddD F p`: for a reduced passage (or section change) on JSect,
  including spin as a coordinate. `odd f p` for `f : JSect → Sect`
  means we keep spin.
* Under collinearity preservation, these compose; in fact the derivative preserves
  longitudinal tangents at collinear points, so gives a map on the quotient.
* With spin kept: if the derivative is symplectic at fixed spin, the transverse action
  is then special affine.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator

open ContinuousLinearMap Symp

lemma onCol_apply (p : Plane) : onCol p = (0, 0, p) := rfl

lemma projOdd_apply (x : JSect) : projOdd x = (x.1, x.2.1) := rfl

lemma inclOdd_apply (v : Tri) : inclOdd v = (v.1, v.2, 0) := rfl

lemma odd_add_col (x : JSect) :
    inclOdd (projOdd x) + onCol x.2.2 = x :=
  Prod.ext (add_zero _) (Prod.ext (add_zero _) (zero_add _))

/-- A linear map preserving the longitudinal subspace. -/
def Triangular (L : JSect →L[ℝ] JSect) : Prop :=
  ∀ v, projOdd (L (onCol v)) = 0

lemma act_oddBlock (L : JSect →L[ℝ] JSect) (v : Tri) :
    act (oddBlock L) v = projOdd (L (inclOdd v)) :=
  congrArg (fun A : Tri →L[ℝ] Tri => A v)
    (act.apply_symm_apply (projOdd ∘L L ∘L inclOdd))

lemma Triangular.proj {L : JSect →L[ℝ] JSect} (h : Triangular L) (v : JSect) :
    projOdd (L v) = act (oddBlock L) (projOdd v) := by
  calc
    _ = projOdd (L (inclOdd (projOdd v) + onCol v.2.2)) := by rw [odd_add_col]
    _ = _ := by rw [map_add, map_add, h, add_zero, act_oddBlock]

lemma oddBlock_comp {L : JSect →L[ℝ] JSect} (h : Triangular L) (A : JSect →L[ℝ] JSect) :
    oddBlock (L ∘L A) = oddBlock L * oddBlock A := by
  apply act_ext
  intro v
  rw [act_mul, act_oddBlock, comp_apply, h.proj, act_oddBlock A]

variable {p q : Plane} {F G : JSect → JSect} {f g : JSect → Sect}

lemma act_oddD (F : JSect → JSect) (p : Plane) (v : Tri) :
    act (oddD F p) v = projOdd ((fderiv ℝ F (onCol p)) (inclOdd v)) :=
  act_oddBlock ..

lemma oddD_congr (h : F =ᶠ[𝓝 (onCol p)] G) : oddD F p = oddD G p :=
  congrArg oddBlock h.fderiv_eq

lemma odd_congr (h : f =ᶠ[𝓝 (onCol p)] g) : odd f p = odd g p :=
  oddD_congr (h.mono fun _ h => Prod.ext rfl h)

lemma triangular_oddD (h : DifferentiableAt ℝ F (onCol p))
    (hcol : ∀ᶠ u in 𝓝 p, projOdd (F (onCol u)) = 0) :
    Triangular (fderiv ℝ F (onCol p)) := by
  have hd := projOdd.hasFDerivAt.comp p (h.hasFDerivAt.comp p onCol.hasFDerivAt)
  have he := hd.unique ((hasFDerivAt_const (0 : Tri) p).congr_of_eventuallyEq hcol)
  exact fun v => DFunLike.congr_fun he v

lemma oddD_comp_of_triangular (hF : DifferentiableAt ℝ F (onCol p))
    (he : F (onCol p) = onCol q) (hG : DifferentiableAt ℝ G (onCol q))
    (h : Triangular (fderiv ℝ G (onCol q))) :
    oddD (G ∘ F) p = oddD G q * oddD F p := by
  rw [oddD, fderiv_comp _ (he.symm ▸ hG) hF, he]
  exact oddBlock_comp h _

lemma oddD_comp (hF : DifferentiableAt ℝ F (onCol p))
    (he : F (onCol p) = onCol q) (hG : DifferentiableAt ℝ G (onCol q))
    (hcol : ∀ᶠ u in 𝓝 q, projOdd (G (onCol u)) = 0) :
    oddD (G ∘ F) p = oddD G q * oddD F p :=
  oddD_comp_of_triangular hF he hG (triangular_oddD hG hcol)

lemma contDiff_keepSpin {x : JSect} {n : ℕ∞ω} (h : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (keepSpin f) x :=
  contDiffAt_fst.prodMk h

lemma diff_keepSpin {x : JSect} (h : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (keepSpin f) x :=
  differentiableAt_fst.prodMk h

lemma fderiv_keepSpin {x : JSect} (h : DifferentiableAt ℝ f x) (v : JSect) :
    (fderiv ℝ (keepSpin f) x) v = (v.1, (fderiv ℝ f x) v) :=
  DFunLike.congr_fun ((fst ..).hasFDerivAt.prodMk h.hasFDerivAt).fderiv v

lemma act_odd (h : DifferentiableAt ℝ f (onCol p)) (v : Tri) :
    act (odd f p) v = (v.1, ((fderiv ℝ f (onCol p)) (inclOdd v)).1) := by
  rw [odd, act_oddD, fderiv_keepSpin h]
  rfl

lemma odd_spin (h : DifferentiableAt ℝ f (onCol p)) : HasSpin (odd f p) 1 := by
  intro v
  rw [act_odd h, one_mul]

lemma lin_odd (h : DifferentiableAt ℝ f (onCol p)) (x : Plane) :
    lin (odd f p) x = ((fderiv ℝ f (onCol p)) (0, x, 0)).1 := by
  rw [lin_apply, act_odd h]
  rfl

/-- Derivative preserves collinearity. -/
def ColTangent (f : JSect → Sect) (p : Plane) : Prop :=
  ∀ v, ((fderiv ℝ f (onCol p)) (onCol v)).1 = 0

lemma triangular_iff (h : DifferentiableAt ℝ f (onCol p)) :
    Triangular (fderiv ℝ (keepSpin f) (onCol p)) ↔ ColTangent f p := by
  constructor
  · intro ht v
    have := ht v
    rw [fderiv_keepSpin h] at this
    exact congrArg Prod.snd this
  · intro ht v
    rw [fderiv_keepSpin h]
    exact Prod.ext rfl (ht v)

lemma colTangent (h : DifferentiableAt ℝ f (onCol p))
    (hcol : ∀ᶠ u in 𝓝 p, (f (onCol u)).1 = 0) :
    ColTangent f p :=
  (triangular_iff h).mp (triangular_oddD (diff_keepSpin h)
    (hcol.mono fun _ h => Prod.ext rfl h))

lemma ColTangent.center (ht : ColTangent f p) (h : DifferentiableAt ℝ f (onCol p))
    (v : JSect) :
    ((fderiv ℝ f (onCol p)) v).1 =
      lin (odd f p) v.2.1 + v.1 • shift (odd f p) := by
  have := ((triangular_iff h).mpr ht).proj v
  rw [fderiv_keepSpin h] at this
  exact (congrArg Prod.snd this).trans (act_snd (odd f p) _ _)

lemma odd_comp_of_colTangent (hf : DifferentiableAt ℝ f (onCol p))
    (he : f (onCol p) = (0, q)) (hg : DifferentiableAt ℝ g (onCol q))
    (ht : ColTangent g q) :
    odd (g ∘ keepSpin f) p = odd g q * odd f p := by
  have : keepSpin (g ∘ keepSpin f) = keepSpin g ∘ keepSpin f := rfl
  unfold odd
  rw [this]
  exact oddD_comp_of_triangular (diff_keepSpin hf) (Prod.ext rfl he)
    (diff_keepSpin hg) ((triangular_iff hg).mpr ht)

lemma odd_comp (hf : DifferentiableAt ℝ f (onCol p))
    (he : f (onCol p) = (0, q)) (hg : DifferentiableAt ℝ g (onCol q))
    (hcol : ∀ᶠ u in 𝓝 q, (g (onCol u)).1 = 0) :
    odd (g ∘ keepSpin f) p = odd g q * odd f p :=
  odd_comp_of_colTangent hf he hg (colTangent hg hcol)

lemma odd_eq_one (hf : DifferentiableAt ℝ f (onCol p))
    (h : ∀ᶠ x in 𝓝 (onCol p), (f x).1 = x.2.1) :
    odd f p = 1 := by
  have hd := hf.hasFDerivAt.fst.unique
    ((snd ℝ ℝ Sect).hasFDerivAt.fst.congr_of_eventuallyEq h)
  apply act_ext
  intro v
  rw [act_odd hf, act_one]
  exact Prod.ext rfl (DFunLike.congr_fun hd (inclOdd v))

/-! ## Symplecticity -/

lemma det_of_preserves {L : Plane →L[ℝ] Plane}
    (h : Preserves (canon ℝ) (canon ℝ) L) : L.det = 1 := by
  rw [det_plane, ← canon_real_apply, h, canon_real_apply]
  simp only [mul_one, mul_zero, sub_zero]

section
variable {A : Sect →L[ℝ] Sect}
  (hs : Preserves (portForm 2) (portForm 2) A)
  (ht : ∀ v, (A (0, v)).1 = 0)

include hs in
private lemma sum_form (v w : Sect) :
    canon ℝ (A v).1 (A w).1 + canon ℝ (A v).2 (A w).2 =
    canon ℝ v.1 w.1 + canon ℝ v.2 w.2 := by
  rw [← prodForm_apply, ← prodForm_apply]
  exact hs v w

include hs ht

private lemma cross_zero (v w : Plane) :
    canon ℝ (A (v, 0)).2 w = 0 := by
  -- Since A preserves the longitudinal subspace and is injective,
  -- w is in the range of the longitudinal block.
  let L : Plane →L[ℝ] Plane := snd .. ∘L A ∘L inr ..
  have hi : Function.Injective L := fun x y he =>
    congrArg Prod.snd (hs.injective (isSymp_portForm 2)
      (Prod.ext ((ht x).trans (ht y).symm) he))
  obtain ⟨u, rfl⟩ := LinearMap.surjective_of_injective
    (f := L.toLinearMap) hi w
  have h := sum_form hs (v, 0) (0, u)
  rw [ht] at h
  simp only [map_zero, zero_apply, zero_add] at h
  exact h

lemma preserves_front (v w : Plane) :
    canon ℝ (A (v, 0)).1 (A (w, 0)).1 = canon ℝ v w := by
  have h := sum_form hs (v, 0) (w, 0)
  rw [cross_zero hs ht] at h
  simpa only [map_zero, zero_apply, add_zero] using h

end

/-- Fixed-spin derivative of a reduced passage. -/
def leafD (f : JSect → Sect) (x : JSect) : Sect →L[ℝ] Sect :=
  fderiv ℝ (fun v => f (x.1, v)) x.2

lemma leafD_apply {x : JSect} (hf : DifferentiableAt ℝ f x) (v : Sect) :
    leafD f x v = (fderiv ℝ f x) (0, v) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp (f := fun v => (x.1, v)) x.2
    ((hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id _))).fderiv v

lemma ColTangent.front_zero (ht : ColTangent f p) (hf : DifferentiableAt ℝ f (onCol p))
    (v : Plane) :
    (leafD f (onCol p) (0, v)).1 = 0 := by
  rw [leafD_apply hf]
  exact ht v

lemma ColTangent.special (ht : ColTangent f p)
    (hf : DifferentiableAt ℝ f (onCol p))
    (hs : Preserves (portForm 2) (portForm 2) (leafD f (onCol p))) :
    Special (odd f p) := by
  refine special_iff.mpr ⟨odd_spin hf, det_of_preserves (fun v w => ?_)⟩
  rw [lin_odd hf, lin_odd hf, ← leafD_apply hf, ← leafD_apply hf]
  exact preserves_front hs (ht.front_zero hf) v w

lemma special_odd (hf : DifferentiableAt ℝ f (onCol p))
    (hcol : ∀ᶠ u in 𝓝 p, (f (onCol u)).1 = 0)
    (hs : Preserves (portForm 2) (portForm 2) (leafD f (onCol p))) :
    Special (odd f p) :=
  (colTangent hf hcol).special hf hs

/-! ## Regularity -/

variable {m n : ℕ∞ω}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {a : E → Plane}

lemma contDiff_oddD_param {F : E → JSect → JSect}
    (h : ContDiffAt ℝ n (Function.uncurry F) (z, onCol (a z)))
    (ha : ContDiffAt ℝ m a z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun x => oddD (F x) (a x)) z := by
  have hc : ContDiffAt ℝ m (fun x => onCol (a x)) z :=
    onCol.contDiff.contDiffAt.comp z ha
  unfold oddD
  exact oddBlock.contDiff.contDiffAt.comp z
    (h.fderiv (g := fun x => onCol (a x)) hc hmn)

lemma contDiff_odd_param {f : E → JSect → Sect}
    (h : ContDiffAt ℝ n (Function.uncurry f) (z, onCol (a z)))
    (ha : ContDiffAt ℝ m a z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun x => odd (f x) (a x)) z := by
  unfold odd
  exact contDiff_oddD_param (F := fun x => keepSpin (f x))
    (contDiffAt_snd.fst.prodMk h) ha hmn

lemma analytic_odd_param {f : E → JSect → Sect}
    (h : AnalyticAt ℝ (Function.uncurry f) (z, onCol (a z)))
    (ha : AnalyticAt ℝ a z) :
    AnalyticAt ℝ (fun x => odd (f x) (a x)) z :=
  (contDiff_odd_param h.contDiffAt ha.contDiffAt le_top).analyticAt

lemma contDiff_oddD (h : ContDiffAt ℝ n F (onCol p)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (oddD F) p :=
  contDiff_oddD_param (F := fun _ => F) (a := id) (z := p)
    (h.comp (f := Prod.snd) _ contDiffAt_snd) contDiffAt_id hmn

lemma contDiff_odd (h : ContDiffAt ℝ n f (onCol p)) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (odd f) p :=
  contDiff_oddD (contDiff_keepSpin h) hmn

lemma analytic_oddD (h : AnalyticAt ℝ F (onCol p)) : AnalyticAt ℝ (oddD F) p :=
  (contDiff_oddD h.contDiffAt le_top).analyticAt

lemma analytic_odd (h : AnalyticAt ℝ f (onCol p)) : AnalyticAt ℝ (odd f) p :=
  (contDiff_odd h.contDiffAt le_top).analyticAt

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
