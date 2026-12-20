module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Truncated
public import OAI.NumberTheory.HeckeWeil.G.Web
public import OAI.NumberTheory.HeckeWeil.AR.ProductDispl
public import OAI.NumberTheory.HeckeWeil.AR.Reval
import OAI.NumberTheory.HeckeWeil.G.PureLens
import OAI.NumberTheory.HeckeWeil.G.WebConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Squaring inequality for truncated moments

Use pairs of capped points and their tensor squares. Truncated moments are
continuous affine on the prism. At extreme valuations the laws on tensor
products are convolved, so the desired inequality follows; then apply
Krein–Milman and pass to general points.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.G Optics MeasureTheory Set

variable {J a b : ℝ} {F : Frame} {W : Web F} [Lat W] {A : F}
variable [DisplAPI.{1}]

/-! ## Pure case -/

private lemma pure_square [ProductDisplAPI.{1}] [AllTight W] [TrivialCenter W]
    (hJ : 0 < J) (h : a ≤ b) (x y : W A) :
    part J a b x y ^ 2 ≤ part J (a+a) (b+b) (x ⊗ᵍ x) (y ⊗ᵍ y) := by
  unfold part
  rw [displ_ten_pair, Measure.conv,
    integral_map (by fun_prop) (ramp.continuous ..).aestronglyMeasurable,
    sq, ← integral_prod_mul]
  have i := ramp.integrable hJ h (displ x y)
  refine integral_mono (i.mul_prod i) ?_ (fun z => ramp.mul hJ h z.1 z.2)
  exact Integrable.of_bound ((ramp.continuous ..).comp
    (continuous_fst.add continuous_snd)).aestronglyMeasurable _
      (ae_of_all _ fun z => ramp.norm_le hJ (add_le_add h h) _)

/-! ## Convexity -/

private def curves (x y : Bnd (W A)) (p : Hue W) (t : ℝ) : ℝ :=
  p A y - p A (y ⊓ shift x t)

private def eval (J a b : ℝ) (x y : Bnd (W A)) (p : Hue W) : ℝ :=
  callOp J a b (curves x y p)

variable [RevalAPI.{1}]

private lemma curves_eq (x y : Bnd (W A)) (p : prism W) :
    curves x y p.val = call (see p x) (see p y) := by
  funext t
  rw [call, gap, ← seeShift, ← seeInf, seeLen, seeLen]
  rfl

private lemma curves_lip (x y : Bnd (W A)) {p : Hue W} (hp : p ∈ prism W) :
    LipschitzWith 1 (curves x y p) := by
  rw [curves_eq x y ⟨p,hp⟩]
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simpa [Real.dist_eq, Lat.rate_one] using
    call_slope (see ⟨p,hp⟩ x) (see ⟨p,hp⟩ y) s t

private lemma continuous_eval (J a b : ℝ) (x y : Bnd (W A)) :
    ContinuousOn (eval J a b x y) (prism W) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_callOp
  refine continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun p => curves_lip x y p.property) ?_
  intro t
  change Continuous (fun p : prism W => p.val A y - p.val A (y ⊓ shift x t))
  have c (z : Bnd (W A)) : Continuous (fun p : prism W => p.val A z) :=
    (continuous_apply z).comp ((continuous_apply A).comp continuous_subtype_val)
  exact (c _).sub (c _)

private lemma combo_eval (J a b : ℝ) (x y : Bnd (W A))
    {p q : Hue W} (hp : p ∈ prism W) (hq : q ∈ prism W) (c d : ℝ) :
    eval J a b x y (c • p + d • q) =
      c * eval J a b x y p + d * eval J a b x y q := by
  have e : curves x y (c • p + d • q) =
      fun t => c * curves x y p t + d * curves x y q t := by
    funext t
    simp only [curves, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold eval
  rw [e, callOp_combo _ _ _ _ _ (curves_lip x y hp).continuous (curves_lip x y hq).continuous]

omit [DisplAPI] [RevalAPI] in
private lemma sq_combo {x y u v c d : ℝ}
    (hx : x^2 ≤ u) (hy : y^2 ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : c+d = 1) :
    (c*x + d*y)^2 ≤ c*u + d*v := by
  linear_combination c*hx + d*hy + c*d*(sq_nonneg (x-y)) + (c*x^2+d*y^2)*hs

variable [ProductDisplAPI.{1}]

omit [ProductDisplAPI] in
private lemma eval_see (J : ℝ) (h : a ≤ b) (x y : Bnd (W A)) (p : prism W) :
    eval J a b x y p.val = part J a b (see p x) (see p y) := by
  rw [eval, curves_eq, part_eq J h]

private lemma eval_square (hJ : 0 < J) (h : a ≤ b) (x y : Bnd (W A))
    {p : Hue W} (hp : p ∈ prism W) :
    eval J a b x y p ^ 2 ≤ eval J (a+a) (b+b) (cappedTen x x) (cappedTen y y) p := by
  let S := {q | q ∈ prism W ∧
    eval J a b x y q ^ 2 ≤ eval J (a+a) (b+b) (cappedTen x x) (cappedTen y y) q}
  have cl : IsClosed S := (closed_prism W).isClosed_le
    ((continuous_eval _ _ _ _ _).pow 2) (continuous_eval _ _ _ _ _)
  have cv : Convex ℝ S := by
    rintro q ⟨hq,k⟩ r ⟨hr,l⟩ c d hc hd hs
    refine ⟨convex_prism W hq hr hc hd hs, ?_⟩
    rw [combo_eval _ _ _ _ _ hq hr, combo_eval _ _ _ _ _ hq hr]
    exact sq_combo k l hc hd hs
  suffices prism W ⊆ S from (this hp).2
  rw [← closure_convexHull_extremePoints (compact_prism W) (convex_prism W)]
  refine closure_minimal (convexHull_min ?_ cv) cl
  intro q he
  refine ⟨he.1, ?_⟩
  let r : prism W := ⟨q,he.1⟩
  have := (focused_extreme r he).center
  rw [eval_see J h x y r, eval_see J (add_le_add h h) _ _ r, seeTen, seeTen]
  exact pure_square hJ h ..

variable [AllTight W]

omit [ProductDisplAPI] [RevalAPI] [AllTight W] in
private lemma eval_orig (J : ℝ) (h : a ≤ b) (x y : Bnd (W A)) :
    eval J a b x y (original W).val = part J a b x.val y.val := by
  rw [part_eq J h]
  rfl

public theorem part_square (hJ : 0 < J) (h : a ≤ b) (x y : W A) :
    part J a b x y ^ 2 ≤ part J (a+a) (b+b) (x ⊗ᵍ x) (y ⊗ᵍ y) := by
  have d : DenseRange (fun z : Bnd (W A) => z.val) := by
    intro z
    have b : {t | Capped t} ⊆ range (fun u : Bnd (W A) => u.val) :=
      fun t ht => ⟨⟨t,ht⟩,rfl⟩
    exact closure_mono b (bt_tight z)
  refine d.induction_on₂ (p := fun x y => part J a b x y ^ 2 ≤
    part J (a+a) (b+b) (x ⊗ᵍ x) (y ⊗ᵍ y)) ?_ ?_ x y
  · apply isClosed_le ((continuous_part J h).pow 2)
    exact (continuous_part J (add_le_add h h)).comp
      (show Continuous (fun p : W A × W A => (p.1 ⊗ᵍ p.1, p.2 ⊗ᵍ p.2)) by fun_prop)
  · intro u v
    have k := eval_square hJ h u v (original W).property
    rw [eval_orig J h, eval_orig J (add_le_add h h)] at k
    exact k

end OAI.NumberTheory.BSD.RADCOM.Moment
