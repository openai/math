module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RestrictedInverse

/-!
# Local limit decomposition of a twisted product
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QGrp

open scoped Matrix.Norms.Operator RealApproximation

variable {G : QGrp}

abbrev LiePair (G : QGrp) := G.lie × G.lie
abbrev Lever (G : QGrp) := Module.End ℂ G.lie

variable (A : G.Lever)

/-- A product of exponentials. The two main applications are
`A = id` and `A = id - Ad g`. -/
def stitch (p : G.LiePair) := G.ex p.1 * G.ex p.2 * G.ex (A p.1 - p.1)

lemma stitch_zero : stitch A 0 = 1 := by simp [stitch]

lemma stitch_one (p : G.LiePair) : stitch 1 p = G.ex p.1 * G.ex p.2 := by simp [stitch]

lemma stitch_swing (g : G) (p : G.LiePair) :
    stitch (1 - G.ad g) p = G.ex p.1 * (G.ex p.2 * g) * (G.ex p.1)⁻¹ * g⁻¹ := by
  rw [stitch,LinearMap.sub_apply,Module.End.one_apply,sub_sub_cancel_left,ex_neg,ex_ad]
  group

lemma continuous_stitch : Continuous (stitch A) :=
  ((G.continuous_ex.comp continuous_fst).mul (G.continuous_ex.comp continuous_snd)).mul
    (G.continuous_ex.comp ((A.continuous_of_finiteDimensional.comp continuous_fst).sub continuous_fst))

lemma tendsto_stitch : Tendsto (stitch A) (𝓝 0) (𝓝 1) :=
  stitch_zero A ▸ (continuous_stitch A).tendsto 0

def slope : G.LiePair →L[ℂ] G.lie :=
  (A.coprod LinearMap.id).toContinuousLinearMap

lemma slope_apply (p) : slope A p = A p.1 + p.2 := rfl

lemma analytic_stitch : AnalyticAt ℂ (G.ln ∘ stitch A) 0 := by
  have f : AnalyticAt ℂ (G.mat ∘ stitch A) 0 :=
    (((G.analytic_ex _).comp analyticAt_fst).mul
      ((G.analytic_ex _).comp analyticAt_snd)).mul
      ((G.analytic_ex _).comp
        ((((LinearMap.toContinuousLinearMap A).analyticAt _).comp analyticAt_fst).sub analyticAt_fst))
  have g : AnalyticAt ℂ G.lnM ((G.mat ∘ stitch A) 0) := by
    rw [Function.comp_apply,stitch_zero]; exact G.analytic_lnM
  exact g.comp f

private lemma deriv_prod {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → G} {df dg : E →L[ℂ] G.Mat} (zf : f 0 = 1) (zg : g 0 = 1)
    (hf : HasFDerivAt (G.mat ∘ f) df 0) (hg : HasFDerivAt (G.mat ∘ g) dg 0) :
    HasFDerivAt (G.mat ∘ fun x => f x * g x) (df + dg) 0 := by
  refine (hf.mul' hg).congr_fderiv ?_
  ext x : 1
  simp only [Function.comp_apply, zf, zg, G.mat_one]
  change (1 : G.Mat) * dg x + df x * 1 = df x + dg x
  simp only [one_mul, mul_one, add_comm]

lemma deriv_stitch_mat :
    HasFDerivAt (G.mat ∘ stitch A) (G.incL.comp (slope A)) 0 := by
  let F : G.LiePair →L[ℂ] G.lie := .fst ..
  let S : G.LiePair →L[ℂ] G.lie := .snd ..
  let T := (LinearMap.toContinuousLinearMap A).comp F - F
  have z (L : G.LiePair →L[ℂ] G.lie) : (G.ex ∘ L) 0 = 1 := by simp
  have d (L : G.LiePair →L[ℂ] G.lie) :
      HasFDerivAt (G.mat ∘ (G.ex ∘ L)) (G.incL.comp L) 0 :=
    (show HasFDerivAt (G.mat ∘ G.ex) G.incL (L 0) from
      (map_zero L).symm ▸ G.deriv_ex).comp _ L.hasFDerivAt
  refine (deriv_prod ?_ (z T) (deriv_prod (z F) (z S) (d F) (d S)) (d T)).congr_fderiv ?_
  · simp
  · refine ContinuousLinearMap.ext fun p => ?_
    change G.incL p.1 + G.incL p.2 + G.incL (A p.1 - p.1) = G.incL (A p.1 + p.2)
    rw [← map_add, ← map_add]
    exact congrArg _ (by abel)

lemma deriv_stitch : HasFDerivAt (G.ln ∘ stitch A) (slope A) 0 := by
  have h {x} (e : x = 1) : HasFDerivAt G.lnM (fderiv ℂ G.lnM 1) x := by
    rw [e]
    exact G.analytic_lnM.differentiableAt.hasFDerivAt
  have d := ((h (by simp [G.mat_one])).comp _ G.deriv_ex).unique
    ((hasFDerivAt_id 0).congr_of_eventuallyEq G.ln_ex)
  refine ((h (by simp [stitch_zero,G.mat_one])).comp _ (deriv_stitch_mat A)).congr_fderiv ?_
  exact ContinuousLinearMap.ext fun p => DFunLike.congr_fun d (slope A p)
