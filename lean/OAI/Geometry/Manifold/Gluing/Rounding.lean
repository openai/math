import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import OAI.Geometry.Manifold.Gluing.CornerGluing

/-!
The standard corner map takes a quadrant to a half-plane, preserves radius in unbounded coordinates,
and is a diffeomorphism on the interiors.
-/

/-! Data for rounding a corner of dimension at most two. -/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Function Filter Set _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section

abbrev Square := ↥Half × ↥Half

abbrev Rect := ↥Gluing.Band × ↥Half

abbrev OpenSquare := ↥OpenUnit × ↥OpenUnit

abbrev OpenRect := ↥Gluing.Band × ↥OpenUnit

abbrev squareAtlas : SmoothStructure OpenSquare 2 := unitIntervalAtlas.prod unitIntervalAtlas

abbrev rectAtlas : SmoothStructure OpenRect 2 := bandAtlas.prod unitIntervalAtlas

abbrev includeSquare : OpenSquare → Square := Prod.map toHalf toHalf

abbrev includeRect : OpenRect → Rect := Prod.map id toHalf

/-- Compatibility data for this *particular collar shape*. -/
structure CornerMap where
  map : Square ≃ₜ Rect
  map_red : ∀ x : Half, map (x, 0) = (Band.neg x, 0)
  map_blue : ∀ x : Half, map (0, x) = (Band.pos x, 0)
  inner : squareAtlas.Diffeo rectAtlas
  map_inner : ∀ p, includeRect (inner p) = map (includeSquare p)
  flatRed : ∀ u : Half, ∃ a : Half, ∀ᶠ y in 𝓝 u, ∀ x : Half, a ≤ x → map (x, y) = (Band.neg x, y)
  flatBlue : ∀ u : Half, ∃ a : Half, ∀ᶠ y in 𝓝 u, ∀ x : Half, a ≤ x → map (y, x) = (Band.pos x, y)

lemma Band.flip_pos (x : Half) : Band.reflect (Band.pos x) = Band.neg x := rfl

lemma Band.flip_neg (x : Half) : Band.reflect (Band.neg x) = Band.pos x := Subtype.ext <| neg_neg _

namespace CornerMap
variable (S : CornerMap)

def flipInner : squareAtlas.Diffeo rectAtlas := by
    let E :=
      (Diffeomorph.prodComm unitIntervalAtlas.I unitIntervalAtlas.I (OpenUnit : Type)
          (OpenUnit : Type) ∞).trans
      (show Diffeomorph (unitIntervalAtlas.I.prod unitIntervalAtlas.I) (bandAtlas.I.prod unitIntervalAtlas.I) OpenSquare OpenRect ∞ from S.inner)
    exact E.trans ((show Diffeomorph bandAtlas.I bandAtlas.I (Gluing.Band : Type)
          (Gluing.Band : Type) ∞ from reflection).prodCongr (Diffeomorph.refl unitIntervalAtlas.I
          (OpenUnit : Type) ∞))

def flip : CornerMap where
  map := ((Homeomorph.prodComm _ _).trans S.map).trans (Homeomorph.prodCongr Band.reflect (Homeomorph.refl _))
  map_red x := by change (Band.reflect (S.map (0,x)).1, (S.map (0,x)).2) = _; rw [S.map_blue]; rfl
  map_blue x := by
    change (Band.reflect (S.map (x, 0)).1, (S.map (x, 0)).2) = _; rw [S.map_red]; exact Prod.ext (Band.flip_neg _) rfl
  inner := S.flipInner
  map_inner x := congrArg (Prod.map Band.reflect id) (S.map_inner x.swap)
  flatRed u := by
    obtain ⟨a, A⟩ := S.flatBlue u; refine ⟨a, A.mono (fun y h x hx => ?_)⟩
    exact congrArg (Prod.map Band.reflect id) (h x hx)
  flatBlue u := by
    obtain ⟨a, A⟩ := S.flatRed u; refine ⟨a, A.mono (fun y h x hx => ?_)⟩
    exact (congrArg (Prod.map Band.reflect id) (h x hx)).trans (Prod.ext (Band.flip_neg _) rfl)

lemma flip_apply (x : Square) : S.flip.map x = (Prod.map Band.reflect id) (S.map x.swap) := rfl

lemma map_inner_symm (x : OpenRect) :
    includeSquare (S.inner.symm x) = S.map.symm (includeRect x) := by
  apply S.map.injective; rw [← S.map_inner, Homeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]

end CornerMap
end

end OAI.Geometry.Manifold.Gluing.Rounding

/-! On the log(y/x) coordinate of a slope, choose a smooth diffeomorphism to make the new
horizontal-slope parameter for the half plane. -/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Set Real Filter _root_.Topology
open scoped ContDiff
noncomputable section

def step (s : ℝ) := smoothTransition ((s+1)/2)

lemma step_low {s : ℝ} (h : s ≤ -1) : step s = 0 := smoothTransition.zero_of_nonpos (by linarith)

lemma step_high {s : ℝ} (h : 1 ≤ s) : step s = 1 := smoothTransition.one_of_one_le (by linarith)

@[fun_prop] lemma step_smooth : ContDiff ℝ ∞ step := smoothTransition.contDiff.comp
  (show ContDiff ℝ ∞ (fun s : ℝ => (s+1)/2) from by fun_prop)

lemma step_mono : Monotone step := fun x y h => smoothTransition.monotone (by linarith)

def slope (s : ℝ) := step s * exp s - (1-step s)* exp (-s)

@[fun_prop] lemma slope_smooth : ContDiff ℝ ∞ slope := step_smooth.mul Real.contDiff_exp |>.sub
  ((contDiff_const.sub step_smooth).mul (Real.contDiff_exp.comp contDiff_neg))

lemma slope_low {s : ℝ} (h : s ≤ -1) : slope s = - exp (-s) := by simp [slope, step_low h]

lemma slope_high {s : ℝ} (h : 1 ≤ s) : slope s = exp s := by simp [slope, step_high h]

def slopeDeriv (s : ℝ) : ℝ := deriv step s * (exp s + exp (-s)) + step s*exp s + (1-step s)*exp (-s)

lemma hasDerivAt_slope (s : ℝ) : HasDerivAt slope (slopeDeriv s) s := by
  have H := (step_smooth.differentiable (by norm_num) s).hasDerivAt
  have K := (H.mul (Real.hasDerivAt_exp s)).sub (((hasDerivAt_const s (1 : ℝ)).sub H).mul
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)))
  convert! K using 1
  unfold slopeDeriv; dsimp; ring

lemma slopeDeriv_pos (s : ℝ) : 0 < slopeDeriv s := by
  have l : 0 ≤ step s := smoothTransition.nonneg _
  have h : 0 ≤ 1 - step s := sub_nonneg.mpr (smoothTransition.le_one _)
  have A : 0 ≤ deriv step s * (exp s + exp (-s)) :=
    mul_nonneg step_mono.deriv_nonneg (by positivity)
  unfold slopeDeriv
  by_cases k : 0 < step s
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos A (by positivity)) (by positivity)
  have k' : step s = 0 := le_antisymm (not_lt.1 k) l
  rw [k']; simpa using add_pos_of_nonneg_of_pos A (exp_pos (-s))

lemma strictMono_slope : StrictMono slope :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_slope x).deriv]; exact slopeDeriv_pos x

theorem slope_surjective : Function.Surjective slope := by
  apply slope_smooth.continuous.surjective
  · exact Real.tendsto_exp_atTop.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun s
        h => (slope_high h).symm)
  refine ((tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop).comp tendsto_neg_atBot_atTop).congr'
    ?_
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
  exact (slope_low hs).symm

def changeSlope : ℝ ≃ₜ ℝ := (strictMono_slope.orderIsoOfSurjective _ slope_surjective).toHomeomorph

def inverseSlope : ℝ → ℝ := changeSlope.symm

@[simp] lemma inverseSlope_slope (s : ℝ) : inverseSlope (slope s) = s :=
  changeSlope.symm_apply_apply _

@[simp] lemma slope_inverseSlope (s : ℝ) : slope (inverseSlope s) = s :=
  changeSlope.apply_symm_apply _

@[fun_prop] lemma inverseSlope_smooth : ContDiff ℝ ∞ inverseSlope :=
  changeSlope.contDiff_symm_deriv (fun x => (slopeDeriv_pos x).ne') hasDerivAt_slope slope_smooth

end

end OAI.Geometry.Manifold.Gluing.Rounding

/-! Re-angle the actual half-collars, using the unbounded log slope. -/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Function Real NNReal Filter _root_.Topology Set
open scoped NNReal ContDiff
noncomputable section

def radiusSq (x y : ℝ) := x^2 + y^2

private def positiveScale (x y h : ℝ) := Real.sqrt (radiusSq x y / (1+h^2))

private lemma positiveScale_nonneg (x y h : ℝ) : 0 ≤ positiveScale x y h := Real.sqrt_nonneg _

private lemma radiusSq_scale (x y h : ℝ) :
    radiusSq (h * positiveScale x y h) (positiveScale x y h) = radiusSq x y := by
  let A := positiveScale x y h
  calc
    _ = A ^ 2 * (1+h^2) := by simp only [radiusSq,A]; ring
    _ = _ := by
      dsimp only [A, positiveScale]; rw [Real.sq_sqrt (show 0 ≤ _ by unfold radiusSq; positivity)]
      field_simp

private lemma positiveScale_pos {x y : ℝ} (h : 0 < radiusSq x y) (d : ℝ) :
    0 < positiveScale x y d :=
  Real.sqrt_pos.2 (div_pos h (by positivity))

private lemma positiveScale_unique {u v t r : ℝ} (U : 0 < u) (V : 0 < v) (T : t/u = r/v)
    (R : radiusSq t u = radiusSq r v) : t = r ∧ u = v := by
  let A := t/u
  have ht : t = A * u := ((div_eq_iff U.ne').mp rfl)
  have hr : r = A * v := ((div_eq_iff V.ne').mp T.symm)
  have e : u ^ 2 * (1+A^2) = v ^ 2 * (1+A^2) := by
    calc
      _ = radiusSq (A*u) u := by unfold radiusSq; ring
      _ = radiusSq (A*v) v := by rw [← ht,← hr,R]
      _ = _ := by unfold radiusSq; ring
  have h : u = v := by
    have h : u^2 = v^2 := mul_right_cancel₀ (show 1+A^2 ≠ 0 by positivity) e
    nlinarith
  exact ⟨by rw [ht, hr, h], h⟩

/-- Interior graph relation. -/
structure PolarRelation (x y u v : ℝ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  vpos : 0 < v
  radial : radiusSq u v = radiusSq x y
  slope_eq : u/v = slope (log (y/x))

variable {x y u v a b : ℝ}
namespace PolarRelation
variable (D : PolarRelation x y u v)
include D
lemma out_unique (Q : PolarRelation x y a b) : u = a ∧ v = b :=
  positiveScale_unique D.vpos Q.vpos (D.slope_eq.trans Q.slope_eq.symm)
    (D.radial.trans Q.radial.symm)

lemma ratio : y/x = exp (inverseSlope (u/v)) := by
  rw [D.slope_eq, inverseSlope_slope, exp_log (div_pos D.ypos D.xpos)]

lemma in_unique (Q : PolarRelation a b u v) : x = a ∧ y = b :=
  (positiveScale_unique D.xpos Q.xpos (D.ratio.trans Q.ratio.symm) (by
    rw [show radiusSq y x = radiusSq x y from add_comm .., show radiusSq b a =
        radiusSq a b from add_comm ..,
       ← D.radial, ← Q.radial])).symm

end PolarRelation

def polarMap (w : ℝ × ℝ) : ℝ × ℝ :=
  let s := slope (log (w.2 / w.1)); let v := positiveScale w.1 w.2 s; (s * v, v)

def polarInverse (w : ℝ × ℝ) : ℝ × ℝ :=
  let s := exp (inverseSlope (w.1 / w.2)); let x := positiveScale w.1 w.2 s; (x, s*x)

theorem polarMap_spec (X : 0 < x) (Y : 0 < y) :
    PolarRelation x y (polarMap (x, y)).1 (polarMap (x, y)).2 := by
  let d := slope (log (y/x))
  change PolarRelation x y (d * positiveScale x y d) (positiveScale x y d)
  have h (d : ℝ) := positiveScale_pos (x := x) (y := y) (show _ from by unfold radiusSq; positivity) d
  exact ⟨X, Y, h _, radiusSq_scale .., (div_eq_iff (h d).ne').mpr rfl⟩

theorem polarInverse_spec (V : 0 < v) :
    PolarRelation (polarInverse (u, v)).1 (polarInverse (u, v)).2 u v := by
  let d := exp (inverseSlope (u/v))
  change PolarRelation (positiveScale u v d) (d * positiveScale u v d) u v
  have h := positiveScale_pos (x := u) (y := v) (show _ from by unfold radiusSq; positivity) d
  refine ⟨h, mul_pos (exp_pos _) h, V, (radiusSq_scale u v d).symm.trans (add_comm ..), ?_⟩
  rw [mul_div_cancel_right₀ d h.ne', show d = _ from (rfl : d = exp _), log_exp, slope_inverseSlope]

-- Interior formulas smooth.
theorem polarMap_smooth (z : ℝ × ℝ) (A : 0 < z.1) (B : 0 < z.2) : ContDiffAt ℝ ∞ polarMap z := by
  have h : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => slope (log (u.2/u.1))) z :=
    slope_smooth.contDiffAt.comp z ((contDiffAt_snd.div contDiffAt_fst A.ne').log (div_pos B A).ne')
  unfold polarMap positiveScale radiusSq
  fun_prop (disch := positivity)

theorem polarInverse_smooth (z : ℝ × ℝ) (A : 0 < z.2) : ContDiffAt ℝ ∞ polarInverse z := by
  have h : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => inverseSlope (u.1/u.2)) z :=
    inverseSlope_smooth.contDiffAt.comp z (contDiffAt_fst.div contDiffAt_snd A.ne')
  unfold polarInverse positiveScale radiusSq
  fun_prop (disch := positivity)

lemma nearX {x y : ℝ} (X : 0 < x) (Y : 0 < y) (D : exp 1 * y ≤ x) : PolarRelation x y (-x) y := by
  refine ⟨X, Y, Y, by unfold radiusSq; ring, ?_⟩
  have h : log (y/x) ≤ -1 := by
    rw [← exp_le_exp, exp_log (div_pos Y X), exp_neg, div_le_iff₀ X,
      le_inv_mul_iff₀ (exp_pos _)]
    exact D
  rw [slope_low h, exp_neg, exp_log (div_pos Y X), inv_div, neg_div]

lemma nearY {x y : ℝ} (X : 0 < x) (Y : 0 < y) (D : exp 1 * x ≤ y) : PolarRelation x y y x := by
  refine ⟨X, Y, X, add_comm .., ?_⟩
  have h : 1 ≤ log (y/x) := by rwa [← exp_le_exp,exp_log (div_pos Y X), le_div_iff₀ X]
  rw [slope_high h, exp_log (div_pos Y X)]

abbrev Quadrant := ℝ≥0 × ℝ≥0

abbrev HalfPlane := ℝ × ℝ≥0

def roundQuadrant (w : Quadrant) : HalfPlane :=
  if w.2 = 0 then (- (w.1 : ℝ), w.2) else if w.1 = 0 then ((w.2 : ℝ), w.1) else
    ((polarMap ((w.1 : ℝ), (w.2 : ℝ))).1, ⟨(polarMap ((w.1 : ℝ), (w.2 : ℝ))).2,
          positiveScale_nonneg ..⟩)

variable {X Y A B : ℝ≥0}

@[simp] lemma roundQuadrant_xAxis (X : ℝ≥0) : roundQuadrant (X, 0) = (-(X : ℝ), 0) := by
  simp [roundQuadrant]

@[simp] lemma roundQuadrant_yAxis (Y : ℝ≥0) : roundQuadrant (0, Y) = ((Y : ℝ), 0) := by
  cases eq_or_ne Y 0 <;> simp_all [roundQuadrant]

lemma roundQuadrant_spec (h : 0 < X) (k : 0 < Y) :
    PolarRelation (X : ℝ) (Y : ℝ) (roundQuadrant (X, Y)).1 ((roundQuadrant (X, Y)).2 : ℝ) := by
  simp only [roundQuadrant, h.ne', k.ne', ↓reduceIte]; exact polarMap_spec h k

lemma roundQuadrant_eq (h : PolarRelation (X : ℝ) (Y : ℝ) u (A : ℝ)) :
    roundQuadrant (X, Y) = (u, A) :=
  let e := (roundQuadrant_spec (show 0 < X from h.xpos) (show 0 < Y from h.ypos)).out_unique h
  Prod.ext e.1 (NNReal.eq e.2)

lemma roundQuadrant_left (k : exp 1 * (Y : ℝ) ≤ X) : roundQuadrant (X, Y) = (-(X : ℝ), Y) := by
  rcases eq_zero_or_pos Y with h|h
  · subst Y; rw [roundQuadrant_xAxis]
  exact roundQuadrant_eq (nearX (lt_of_lt_of_le (mul_pos (exp_pos _) h) k) h k)

lemma roundQuadrant_right (k : exp 1 * (X : ℝ) ≤ Y) : roundQuadrant (X, Y) = ((Y : ℝ), X) := by
  rcases eq_zero_or_pos X with h|h
  · subst X; rw [roundQuadrant_yAxis]
  exact roundQuadrant_eq (nearY h (lt_of_lt_of_le (mul_pos (exp_pos _) h) k) k)

def quadrantRadiusSq (q : Quadrant) := radiusSq (q.1 : ℝ) (q.2 : ℝ)

def halfPlaneRadiusSq (q : HalfPlane) := radiusSq q.1 (q.2 : ℝ)

lemma radiusSq_roundQuadrant (q : Quadrant) :
    halfPlaneRadiusSq (roundQuadrant q) = quadrantRadiusSq q := by
  rcases q with ⟨x,y⟩; rcases eq_zero_or_pos y with h|h
  · subst y; simp only [roundQuadrant_xAxis, halfPlaneRadiusSq, quadrantRadiusSq, radiusSq]; ring
  rcases eq_zero_or_pos x with E|E
  · subst x; rw [roundQuadrant_yAxis]; exact add_comm ..
  exact (roundQuadrant_spec E h).radial

lemma roundQuadrant_pos_iff (q : Quadrant) : 0 < (roundQuadrant q).2 ↔ 0 < q.1 ∧ 0 < q.2 := by
  rcases q with ⟨x, y⟩; constructor
  · intro h; rcases eq_zero_or_pos y with E|E; subst y; simp at h
    rcases eq_zero_or_pos x with F|F; subst x; simp at h
    exact ⟨F, E⟩
  rintro ⟨p, q⟩; exact (roundQuadrant_spec p q).vpos

theorem roundQuadrant_surjective : Surjective roundQuadrant := by
  rintro ⟨x,y⟩; rcases eq_zero_or_pos y with E|E
  · subst y; rcases le_total 0 x with h|h
    exact ⟨(0, ⟨x, h⟩), roundQuadrant_yAxis _⟩
    exact ⟨(⟨-x, neg_nonneg.mpr h⟩, 0), (roundQuadrant_xAxis _).trans (Prod.ext (neg_neg _) rfl)⟩
  let A := polarInverse (x, (y : ℝ))
  have h := polarInverse_spec (u := x) (show 0 < (y : ℝ) from E)
  exact ⟨(⟨A.1, h.xpos.le⟩, ⟨A.2, h.ypos.le⟩), roundQuadrant_eq h⟩

private lemma injective_across_axes {x y : ℝ≥0} (e : roundQuadrant (x, 0) =
      roundQuadrant (0, y)) :
    ((x, (0 : ℝ≥0))) = (0, y) := by
  rw [roundQuadrant_xAxis, roundQuadrant_yAxis] at e
  have h : - (x : ℝ) = (y : ℝ) := congrArg Prod.fst e
  have A : 0 ≤ (x : ℝ) := x.2; have B : 0 ≤ (y : ℝ) := y.2
  exact Prod.ext (NNReal.eq (show (x : ℝ) = 0 from by linarith))
    (NNReal.eq (show (0 : ℝ) = (y : ℝ) from by linarith))

private lemma injective_x_axis {x y : ℝ≥0} (e : roundQuadrant (x, 0) = roundQuadrant (y, 0)) :
    x = y := by
  simp only [roundQuadrant_xAxis, Prod.mk.injEq, neg_inj, NNReal.coe_inj] at e; exact e.1

private lemma injective_y_axis {x y : ℝ≥0} (e : roundQuadrant (0, x) = roundQuadrant (0, y)) :
    x = y := by
  simp only [roundQuadrant_yAxis, Prod.mk.injEq, NNReal.coe_inj] at e; exact e.1

lemma roundQuadrant_injective : Injective roundQuadrant := by
  rintro ⟨x, y⟩ ⟨u, v⟩ e
  by_cases h : 0 < (roundQuadrant (x, y)).2
  · obtain ⟨hx, hy⟩ := (roundQuadrant_pos_iff (x, y)).1 h
    obtain ⟨hu, hv⟩ := (roundQuadrant_pos_iff (u, v)).1 (e ▸ h)
    obtain ⟨r, t⟩ := (roundQuadrant_spec hx hy).in_unique (e.symm ▸ roundQuadrant_spec hu hv)
    exact Prod.ext (NNReal.eq r) (NNReal.eq t)
  have axis (t : Quadrant) (k : ¬ 0 < (roundQuadrant t).2) : t.1 = 0 ∨ t.2 = 0 := by
    contrapose! k; exact (roundQuadrant_pos_iff _).2 ⟨lt_of_le_of_ne zero_le k.1.symm, lt_of_le_of_ne zero_le k.2.symm⟩
  have p : x = 0 ∨ y = 0 := axis _ h
  have q : u = 0 ∨ v = 0 := axis (u, v) (e ▸ h)
  rcases p with h|h <;> rcases q with k|k <;> subst h <;> subst k
  exact Prod.ext rfl (injective_y_axis e); exact (injective_across_axes e.symm).symm; exact injective_across_axes e; exact Prod.ext (injective_x_axis e) rfl

end

end OAI.Geometry.Manifold.Gluing.Rounding

/-! ## The re-angling is a homeomorphism up to both faces -/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Filter Function Set _root_.Topology Real NNReal
open scoped NNReal
noncomputable section

def quadrantVal (x : Quadrant) : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ))

def halfPlaneVal (x : HalfPlane) : ℝ × ℝ := (x.1, (x.2 : ℝ))

lemma roundQuadrant_eq_polarMap (z : Quadrant) (h : 0 < z.1 ∧ 0 < z.2) :
    halfPlaneVal (roundQuadrant z) = polarMap (quadrantVal z) :=
  let U :=
    (roundQuadrant_spec h.1 h.2).out_unique (polarMap_spec (show 0 < (z.1 : ℝ) from h.1)
        (show 0 < (z.2 : ℝ) from h.2))
  Prod.ext U.1 U.2

lemma continuous_roundQuadrant : Continuous roundQuadrant := by
  apply (show IsEmbedding halfPlaneVal from IsEmbedding.id.prodMap
      (NNReal.isEmbedding_coe)).isInducing.continuous_iff.mpr
  have H (x : Quadrant) : ContinuousAt (halfPlaneVal ∘ roundQuadrant) x := by
    rcases x with ⟨x,y⟩; rcases eq_zero_or_pos x with h|h <;> rcases eq_zero_or_pos y with E|E
    · subst x; subst y
      have c : Continuous quadrantRadiusSq := by unfold quadrantRadiusSq radiusSq; fun_prop
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro δ K; filter_upwards [c.continuousAt (x := (0, 0)) (IsOpen.mem_nhds (isOpen_Iio (a := δ^2))
        (show quadrantRadiusSq (0,0) ∈ _ from by simpa [quadrantRadiusSq,radiusSq, K.ne'] using sq_pos_of_pos K))] with t h
      change quadrantRadiusSq t < δ^2 at h
      rw [← radiusSq_roundQuadrant t] at h; change ((halfPlaneVal (roundQuadrant t)).1)^2 + ((halfPlaneVal (roundQuadrant t)).2)^2 < δ^2 at h
      rw [show (halfPlaneVal ∘ roundQuadrant) (0, 0) = (0, 0) from by simp [halfPlaneVal]]
      change max (dist (halfPlaneVal (roundQuadrant t)).1 0)
        (dist (halfPlaneVal (roundQuadrant t)).2 0) < δ
      simp only [Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
      constructor <;> constructor <;> nlinarith only [K, h, sq_nonneg (halfPlaneVal (roundQuadrant t)).1, sq_nonneg (halfPlaneVal (roundQuadrant t)).2]
    · subst x
      refine ContinuousAt.congr_of_eventuallyEq (f := fun t : Quadrant => (((t.2 : ℝ)), (t.1 : ℝ)))
        (by fun_prop) ?_
      refine Filter.mem_of_superset ((isOpen_lt (f := fun x : Quadrant => exp 1 * (x.1 : ℝ))
            (g := fun t => (t.2 : ℝ)) (by fun_prop) (by fun_prop)).mem_nhds ?_ ) ?_
      exact (by change _ * ((0 : ℝ≥0) : ℝ) < (y : ℝ); simpa using E)
      intro t hy; exact congrArg halfPlaneVal (roundQuadrant_right (le_of_lt hy))
    · subst y
      refine ContinuousAt.congr_of_eventuallyEq (f := fun t : Quadrant => (-(t.1 : ℝ), (t.2 : ℝ)))
        (by fun_prop) ?_
      refine Filter.mem_of_superset ((isOpen_lt (f := fun x : Quadrant => exp 1 * (x.2 : ℝ))
            (g := fun t => (t.1 : ℝ)) (by fun_prop) (by fun_prop)).mem_nhds ?_ ) ?_
      exact (by change _ * ((0 : ℝ≥0) : ℝ) < (x : ℝ); simpa using h)
      intro t hy; exact congrArg halfPlaneVal (roundQuadrant_left (le_of_lt hy))
    refine ((polarMap_smooth (quadrantVal (x, y)) h E).continuousAt.comp (f := quadrantVal) (by unfold quadrantVal; fun_prop)).congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset (((isOpen_Ioi (a := 0)).prod (isOpen_Ioi (a := 0))).mem_nhds
        (x := (x, y)) ⟨h, E⟩) fun u hu =>
      roundQuadrant_eq_polarMap u hu
  exact continuous_iff_continuousAt.mpr H

lemma isProperMap_roundQuadrant : IsProperMap roundQuadrant := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_roundQuadrant, fun K h => ?_⟩
  have e : Continuous halfPlaneRadiusSq := by unfold halfPlaneRadiusSq radiusSq; fun_prop
  obtain ⟨M, hM⟩ := (h.image e).bddAbove
  let T : ℝ≥0 := ⟨Real.sqrt (max M 0), sqrt_nonneg _⟩
  have t : (T : ℝ)^2 = max M 0 := Real.sq_sqrt (le_max_right _ _)
  refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := T) |>.prod (isCompact_Icc (a := 0)
        (b := T))).of_isClosed_subset
    (h.isClosed.preimage continuous_roundQuadrant) ?_
  intro x hx
  have e :=
    (hM (mem_image_of_mem halfPlaneRadiusSq (show roundQuadrant x ∈ K from hx))).trans
      (le_max_left M 0)
  rw [radiusSq_roundQuadrant, ← t] at e; change ((x.1 : ℝ)^2+(x.2 : ℝ)^2) ≤ _ at e
  have p : 0 ≤ (T : ℝ) := T.2
  exact ⟨⟨zero_le, (show (x.1 : ℝ) ≤ T from by nlinarith [sq_nonneg (x.2 : ℝ)])⟩,
         ⟨zero_le, (show (x.2:ℝ) ≤ T from by nlinarith [sq_nonneg (x.1:ℝ)])⟩⟩

/-- Full collar re-angle, in unbounded coordinates. -/
def quadrantEquiv : Quadrant ≃ₜ HalfPlane :=
  (Equiv.ofBijective roundQuadrant ⟨roundQuadrant_injective,
        roundQuadrant_surjective⟩).toHomeomorphOfContinuousClosed
    continuous_roundQuadrant isProperMap_roundQuadrant.isClosedMap

lemma quadrantEquiv_apply (x) : quadrantEquiv x = roundQuadrant x := rfl

lemma quadrantEquiv_symm_apply (x : HalfPlane) (h : 0 < x.2) :
    quadrantVal (quadrantEquiv.symm x) = polarInverse (halfPlaneVal x) := by
  let y := quadrantEquiv.symm x
  have e : roundQuadrant y = x := quadrantEquiv.apply_symm_apply x
  obtain ⟨hy, k⟩ := (roundQuadrant_pos_iff y).1 (e.symm ▸ h)
  have H : PolarRelation (y.1 : ℝ) (y.2 : ℝ) x.1 (x.2 : ℝ) := e ▸ roundQuadrant_spec hy k
  obtain ⟨r, s⟩ := H.in_unique (polarInverse_spec (u := x.1) (show 0 < (x.2 : ℝ) from h))
  exact Prod.ext r s

end

end OAI.Geometry.Manifold.Gluing.Rounding

/-! Compression using tangent at the ends of the open unit interval. -/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Filter Function Set _root_.Topology TopologicalSpace Real
open scoped NNReal ContDiff
noncomputable section

private abbrev halfPi := π/2

private lemma halfPi_pos : 0 < halfPi := by dsimp only [halfPi]; positivity

def widen (x : ℝ) := tan (x*halfPi)

def compress (x : ℝ) := arctan x / halfPi

lemma compress_mem (x : ℝ) : compress x ∈ Band := by
  refine ⟨(lt_div_iff₀ halfPi_pos).mpr ?_, (div_lt_iff₀ halfPi_pos).mpr ?_⟩
  · simpa using (arctan_mem_Ioo x).1
  simpa using (arctan_mem_Ioo x).2

lemma angle_mem {x : ℝ} (h : x ∈ Band) : x*halfPi ∈ Ioo (-halfPi) halfPi :=
  ⟨by simpa using (mul_lt_mul_of_pos_right h.1 halfPi_pos), by simpa using (mul_lt_mul_of_pos_right h.2 halfPi_pos)⟩

lemma widen_smooth (x : ℝ) (h : x ∈ Band) : ContDiffAt ℝ ∞ widen x :=
  (contDiffAt_tan.mpr (cos_pos_of_mem_Ioo (angle_mem h)).ne').comp x (f := fun x : ℝ => x * halfPi)
    (by fun_prop)

lemma compress_smooth : ContDiff ℝ ∞ compress := contDiff_arctan.div_const _

lemma widen_compress (x : ℝ) : widen (compress x) = x := by
  rw [widen, compress, div_mul_cancel₀ _ halfPi_pos.ne', tan_arctan]

lemma compress_widen (x : ℝ) (h : x ∈ Band) : compress (widen x) = x := by
  rw [compress, widen, arctan_tan (angle_mem h).1 (angle_mem h).2,
      mul_div_cancel_right₀ _ halfPi_pos.ne']

lemma strictMonoOn_widen : StrictMonoOn widen Band :=
  fun _ U _ V h => strictMonoOn_tan (angle_mem U) (angle_mem V)
    (mul_lt_mul_of_pos_right h halfPi_pos)

lemma widen_nonneg (x : Half) : 0 ≤ widen x.1 := by
  simpa [widen] using
    strictMonoOn_widen.monotoneOn (show (0 : ℝ) ∈ Band from (0 : Band).2) ((Band.pos x).property) (show 0 ≤ (x : ℝ) from x.2.1)

lemma compress_nonneg (y : ℝ≥0) : 0 ≤ compress y :=
  div_nonneg (arctan_nonneg.mpr y.2) halfPi_pos.le

def bandEquiv : (Band : Type) ≃ₜ ℝ where
  toFun := fun x => widen x.1
  invFun x := ⟨compress x, compress_mem x⟩
  continuous_toFun := continuous_iff_continuousAt.mpr fun x => (widen_smooth x.1 x.2).continuousAt.comp continuous_subtype_val.continuousAt
  continuous_invFun := compress_smooth.continuous.subtype_mk _
  left_inv x := Subtype.ext (compress_widen _ x.2)
  right_inv := widen_compress

def halfEquiv : (Half : Type) ≃ₜ ℝ≥0 where
  toFun x := ⟨widen x.1, widen_nonneg x⟩
  invFun x := ⟨compress x, compress_nonneg x, (compress_mem x).2⟩
  continuous_toFun := ((bandEquiv.continuous.comp Band.closed_pos.continuous)).subtype_mk _
  continuous_invFun := (compress_smooth.continuous.comp NNReal.continuous_coe).subtype_mk _
  left_inv x := Subtype.ext (compress_widen _ (Band.pos x).2)
  right_inv _ := NNReal.eq (widen_compress _)

lemma halfEquiv_zero : halfEquiv 0 = 0 := NNReal.eq (show widen 0 = 0 from by simp [widen])

lemma bandEquiv_pos (x : Half) : bandEquiv (Band.pos x) = halfEquiv x := rfl

lemma bandEquiv_neg (x : Half) : bandEquiv (Band.neg x) = - ((halfEquiv x) : ℝ) := by
  change Real.tan (- (x : ℝ) * halfPi) = - Real.tan ((x : ℝ) * halfPi); rw [neg_mul, tan_neg]

lemma halfEquiv_pos_iff (x : Half) : 0 < halfEquiv x ↔ x ≠ 0 := by
  rw [pos_iff_ne_zero, ← halfEquiv_zero, ne_eq, halfEquiv.injective.eq_iff]

lemma monotone_halfEquiv : Monotone halfEquiv := fun _ _ h => strictMonoOn_widen.monotoneOn
  ((Band.pos _).2) ((Band.pos _).2) (show (_ : ℝ) ≤ (_ : ℝ) from h)

end

end OAI.Geometry.Manifold.Gluing.Rounding

/-! Construction of the corner-rounding data used below. -/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Filter Function Set _root_.Topology TopologicalSpace Real _root_.Manifold
open scoped NNReal ContDiff
noncomputable section

abbrev squareEquiv := halfEquiv.prodCongr halfEquiv

abbrev rectEquiv := bandEquiv.prodCongr halfEquiv

def roundSquare : Square ≃ₜ Rect := squareEquiv.trans (quadrantEquiv.trans rectEquiv.symm)

lemma roundSquare_left (x y) (h : exp 1 * (halfEquiv y : ℝ) ≤ (halfEquiv x : ℝ)) :
    roundSquare (x, y) = (Band.neg x, y) := by
  apply rectEquiv.injective
  rw [show rectEquiv (roundSquare (x, y)) = roundQuadrant (halfEquiv x,
        halfEquiv y) from rectEquiv.apply_symm_apply _, roundQuadrant_left h]
  exact Prod.ext (bandEquiv_neg x).symm rfl

lemma roundSquare_right (x y) (h : exp 1 * (halfEquiv x : ℝ) ≤ (halfEquiv y : ℝ)) :
    roundSquare (x, y) = (Band.pos y, x) := by
  apply rectEquiv.injective
  rw [show rectEquiv (roundSquare (x, y)) = roundQuadrant (halfEquiv x, halfEquiv y) from rectEquiv.apply_symm_apply _, roundQuadrant_right h]; rfl

lemma widen_dominates (z : Half) :
    ∃ a : Half, ∀ᶠ t : Half in 𝓝 z, ∀ (x : Half), a ≤ x → exp 1 * (halfEquiv t : ℝ) ≤
      (halfEquiv x : ℝ) := by
  obtain ⟨w, H⟩ := exists_gt (halfEquiv z)
  obtain ⟨a, ha⟩ := halfEquiv.surjective (⟨exp 1 * (w : ℝ), by positivity⟩)
  refine ⟨a, ?_⟩
  filter_upwards [halfEquiv.continuous.continuousAt (x := z) (IsOpen.mem_nhds
        (isOpen_Iio (a := w)) H)] with t ht x hx
  exact (mul_le_mul_of_nonneg_left (show (halfEquiv t : ℝ) ≤ (w : ℝ) from le_of_lt
        (show halfEquiv t < w from ht)) (exp_pos _).le).trans (show exp 1 * (w : ℝ) ≤
      (halfEquiv x : ℝ) from by
    have h := monotone_halfEquiv hx; rw [ha] at h; exact h)

lemma roundSquare_pos_iff (x : Square) : (roundSquare x).2 ≠ 0 ↔ x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  rw [← halfEquiv_pos_iff, ← halfEquiv_pos_iff, ← halfEquiv_pos_iff]
  rw [show halfEquiv (roundSquare x).2 = (roundQuadrant (squareEquiv x)).2 from congrArg Prod.snd
      (rectEquiv.apply_symm_apply (roundQuadrant (squareEquiv x)))]
  exact roundQuadrant_pos_iff _

lemma exists_inner (x : OpenSquare) :
    ∃ a : OpenRect, includeRect a = roundSquare (includeSquare x) := by
  obtain ⟨a, H⟩ :=
    Band.exists_toHalf ((roundSquare_pos_iff (includeSquare x)).2 ⟨toHalf_ne_zero _,
          toHalf_ne_zero _⟩)
  exact ⟨((roundSquare (includeSquare x)).1, a), Prod.ext rfl H⟩

def innerMap (x : OpenSquare) := (exists_inner x).choose

@[simp] lemma innerMap_eq (x : OpenSquare) :
    includeRect (innerMap x) = roundSquare (includeSquare x) :=
  (exists_inner x).choose_spec

lemma isOpenEmbedding_includeSquare : IsOpenEmbedding includeSquare :=
  isOpenEmbedding_toHalf.prodMap isOpenEmbedding_toHalf

lemma isOpenEmbedding_includeRect : IsOpenEmbedding includeRect :=
  IsOpenEmbedding.id.prodMap isOpenEmbedding_toHalf

private lemma innerMap_bijective : Bijective innerMap := by
  refine ⟨fun x y h => isOpenEmbedding_includeSquare.injective (roundSquare.injective ?_), ?_⟩
  · rw [← innerMap_eq, ← innerMap_eq, h]
  intro y
  obtain ⟨k, h⟩ := roundSquare.surjective (includeRect y)
  have e := (roundSquare_pos_iff k).1 (show (roundSquare k).2 ≠ 0 by rw [h]; exact toHalf_ne_zero y.2)
  obtain ⟨x, hx⟩ := Band.exists_toHalf e.1; obtain ⟨t, ht⟩ := Band.exists_toHalf e.2
  have L : includeSquare (x, t) = k := Prod.ext hx ht
  exact ⟨(x, t), isOpenEmbedding_includeRect.injective (by rw [innerMap_eq, L, h])⟩

def innerEquiv : OpenSquare ≃ OpenRect := Equiv.ofBijective innerMap innerMap_bijective

lemma innerEquiv_symm_eq (x : OpenRect) :
    includeSquare (innerEquiv.symm x) = roundSquare.symm (includeRect x) := by
  apply roundSquare.injective; rw [← innerMap_eq, show innerMap (innerEquiv.symm x) = x from innerEquiv.apply_symm_apply _, Homeomorph.apply_symm_apply]

def forwardFormula := Prod.map compress compress ∘ polarMap ∘ Prod.map widen widen

def inverseFormula := Prod.map compress compress ∘ polarInverse ∘ Prod.map widen widen

variable {a b c d r s t u : ℝ}

abbrev OpenPair (a b c d : ℝ) := ↥(Ioo a b) × ↥(Ioo c d)

abbrev valPair : OpenPair a b c d → ℝ × ℝ := Prod.map Subtype.val Subtype.val

-- Equality in raw coordinates.
lemma innerEquiv_formula (x : OpenSquare) : valPair (innerEquiv x) = forwardFormula (valPair x) :=
  calc
    _ = Prod.map ((↑) : Gluing.Band → ℝ) ((↑) : Half → ℝ) (includeRect (innerMap x)) := rfl
    _ = _ := by
      rw [innerMap_eq]
      exact congrArg (Prod.map compress compress)
        (roundQuadrant_eq_polarMap (squareEquiv (includeSquare x)) ⟨(halfEquiv_pos_iff _).2 (toHalf_ne_zero _), (halfEquiv_pos_iff _).2 (toHalf_ne_zero _)⟩)

lemma innerEquiv_symm_formula (x : OpenRect) :
    valPair (innerEquiv.symm x) = inverseFormula (valPair x) :=
  calc
    _ = Prod.map ((↑) : Half → ℝ) ((↑) : Half → ℝ) (includeSquare (innerEquiv.symm x)) := rfl
    _ = _ := by rw [innerEquiv_symm_eq]; exact congrArg (Prod.map compress compress) (quadrantEquiv_symm_apply (rectEquiv (includeRect x)) ((halfEquiv_pos_iff _).2 (toHalf_ne_zero _)))

/-- When two interval coordinates are being used. -/
lemma smooth_of_valPair (f : OpenPair a b c d → OpenPair r s t u) (e : ℝ × ℝ → ℝ × ℝ)
    (h : ∀ x, valPair (f x) = e (valPair x)) (k : ∀ x : OpenPair a b c d,
        ContDiffAt ℝ ∞ e (valPair x)) :
    ((intervalAtlas a b).prod (intervalAtlas c d)).SmoothMap ((intervalAtlas r s).prod
        (intervalAtlas t u)) f := by
  let F := (intervalAtlas a b).prod (intervalAtlas c d)
  let α : OpenPair a b c d → ℝ × ℝ := valPair
  have hl (x : OpenPair a b c d) :
      ContMDiffAt F.I (modelWithCornersSelf ℝ (ℝ × ℝ)) ∞ α x :=
    (ContMDiffAt.prodMk_space (I := (intervalAtlas a b).I.prod (intervalAtlas c d).I)
      ((IsLocalDiffeomorphAt.contMDiffAt (localDiffeo_val a b x.1)).comp _ contMDiffAt_fst)
      ((IsLocalDiffeomorphAt.contMDiffAt (localDiffeo_val c d x.2)).comp _ contMDiffAt_snd))
  intro x
  have z := ((k x).contMDiffAt).comp x (hl x)
  rw [← show valPair ∘ f = e ∘ α from funext h] at z
  have A := (contMDiffAt_prod_module_iff (I := F.I) (valPair ∘ f)).1 z
  exact (contMDiffAt_prod_iff (I' := (intervalAtlas r s).I) (J' := (intervalAtlas t u).I) f).2
    ⟨SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val r s (f x).1) (Subtype.val_injective) A.1,
      SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val t u (f x).2) (Subtype.val_injective) A.2⟩

private lemma mem_band (x : OpenUnit) : (x : ℝ) ∈ Band := (Band.pos (toHalf x)).2

private lemma widen_pos (x : OpenUnit) : 0 < widen x.val := by
  change 0 < (halfEquiv (toHalf x) : ℝ); exact (halfEquiv_pos_iff _).2 (toHalf_ne_zero x)

def innerDiffeo : squareAtlas.Diffeo rectAtlas where
  toEquiv := innerEquiv
  contMDiff_toFun := smooth_of_valPair _ forwardFormula innerEquiv_formula fun x =>
    (compress_smooth.prodMap compress_smooth).contDiffAt.comp _ ((polarMap_smooth _ (widen_pos x.1) (widen_pos x.2)).comp _
      ((widen_smooth _ (mem_band x.1)).prodMap (widen_smooth _ (mem_band x.2))))
  contMDiff_invFun := smooth_of_valPair _ inverseFormula innerEquiv_symm_formula fun x =>
    (compress_smooth.prodMap compress_smooth).contDiffAt.comp _ ((polarInverse_smooth _ (widen_pos x.2)).comp _
      ((widen_smooth _ x.1.2).prodMap (widen_smooth _ (mem_band x.2))))

def standard : CornerMap where
  map := roundSquare
  map_red x := roundSquare_left x 0 (by simp [halfEquiv_zero])
  map_blue x := roundSquare_right 0 x (by simp [halfEquiv_zero])
  inner := innerDiffeo
  map_inner := innerMap_eq
  flatRed z := let H := widen_dominates z; ⟨H.choose, H.choose_spec.mono fun y h x k => roundSquare_left x y (h x k)⟩
  flatBlue z := let H := widen_dominates z; ⟨H.choose, H.choose_spec.mono fun y h x k => roundSquare_right y x (h x k)⟩

end

end OAI.Geometry.Manifold.Gluing.Rounding

/-! ## Canonical pattern exactly reflection-symmetric -/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open scoped ContDiff _root_.Topology _root_.Manifold Function BigOperators NNReal
open Function Set Real Filter _root_.Topology TopologicalSpace _root_.Manifold
noncomputable section

namespace Reflection

private lemma step_neg (s : ℝ) : step (-s) = 1-step s := by
 suffices v : ∀ t : ℝ, Real.smoothTransition (1-t) = 1 - Real.smoothTransition t from
    (congrArg Real.smoothTransition (show (-s+1)/2 = 1-(s+1)/2 by ring)).trans (v ((s+1)/2))
 intro t
 unfold Real.smoothTransition
 rw [sub_sub_cancel, add_comm (expNegInvGlue _) (expNegInvGlue t)]
 field_simp [(Real.smoothTransition.pos_denom t).ne']; ring

private lemma slope_neg (s : ℝ) : slope (-s) = - slope s := by
  rw [slope, step_neg, slope, neg_neg]; ring

lemma relation_swap {x y u v : ℝ} (p : PolarRelation x y u v) : PolarRelation y x (-u) v := by
 have k : log (x/y) = - log (y/x) := by rw [log_div p.xpos.ne' p.ypos.ne', log_div p.ypos.ne' p.xpos.ne']; ring
 exact ⟨p.ypos, p.xpos, p.vpos, by
    rw [show radiusSq (-u) v=radiusSq u v by unfold radiusSq; ring,p.radial, show radiusSq x y = radiusSq y x from add_comm ..], by rw [k,slope_neg,← p.slope_eq,neg_div]⟩

lemma roundQuadrant_swap (x y : ℝ≥0) :
    roundQuadrant (y, x) = (-(roundQuadrant (x, y)).1, (roundQuadrant (x, y)).2) := by
 rcases eq_zero_or_pos x with j|j
 · subst x; rw [roundQuadrant_xAxis y, roundQuadrant_yAxis y]
 rcases eq_zero_or_pos y with l|l
 · subst y; rw [roundQuadrant_yAxis, roundQuadrant_xAxis, neg_neg]
 exact roundQuadrant_eq (relation_swap (roundQuadrant_spec j l))

lemma bandEquiv_reflect (x : Gluing.Band) : bandEquiv (Band.reflect x) = -(bandEquiv x) := by
 change tan ((-(x : ℝ))*(π/2)) = - tan ((x : ℝ)*(π/2))
 rw [neg_mul, tan_neg]

private lemma standard_eq_roundQuadrant (x y : Half) :
    rectEquiv (standard.map (x, y)) = roundQuadrant (halfEquiv x, halfEquiv y) :=
  rectEquiv.apply_symm_apply _

lemma map_flip_standard (x y : Half) : standard.flip.map (x, y) = standard.map (x, y) := by
 apply rectEquiv.injective
 rw [standard.flip_apply, standard_eq_roundQuadrant]
 change (bandEquiv (Band.reflect (standard.map (y, x)).1), halfEquiv (standard.map (y, x)).2) = _
 rw [bandEquiv_reflect]
 exact (congrArg (fun z : HalfPlane => (-z.1, z.2)) (standard_eq_roundQuadrant y x)).trans
   (roundQuadrant_swap (halfEquiv y) (halfEquiv x)).symm

@[simp] theorem flip_standard : standard.flip = standard := by
 have ext {U V : CornerMap} (H : U.map = V.map) : U = V := by
   have k : U.inner=V.inner := by ext x : 1; exact isOpenEmbedding_includeRect.injective (by rw [U.map_inner,V.map_inner,H])
   rcases U with ⟨a, h, v, f, x, i, j⟩; rcases V with ⟨b, l, m, g, y, p, q⟩
   cases H; cases k; rfl
 exact ext (DFunLike.ext _ _ fun ⟨x, y⟩ => map_flip_standard x y)

end Reflection

end

end OAI.Geometry.Manifold.Gluing.Rounding
