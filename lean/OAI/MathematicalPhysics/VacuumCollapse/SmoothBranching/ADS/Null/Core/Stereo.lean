module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Common
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
import Mathlib.MeasureTheory.Function.Floor

/-!
# Error and support calculus in the core

To compare fields on a small patch with a flat torus model we use
a simple algebra, including control on localization.

* `Echo A x y`: both values ≲ A; difference ≲ dust × A. Here
  dust is a fixed margin; polynomially small, and in particular
  beats the losses from the (also small) frequency range in the core.
* `Audible s x`: value polynomial, negligible unless `s`.
* `Stereo A p s t x y`: Echo if `p`, Audible on the left with
  support condition `s`, on the right with support condition `t`.

For example, `x` and `y` can be the values of two kernels at
respective pairs of points (a pair in the cylinder and a pair
on the torus). `p` says the points match within the patch, and
`s` and `t` say that the respective pairs are near the diagonal.

All growth estimates in this algebra are taken modulo the budget
`faint` of subpower losses, except that the coarser comparisons
(polynomial; negligible) use the polynomial budget `coarse`.

* Basics, products, arrays
* Integration on a single space
* Matched spaces, with a matched pair of pockets.
  `FitsPocket.integral`: rule for integration on the two spaces.
  `FitsPocket.lpOn`: transfer of L² from model to patch.
* Geometry on the torus: coordinates in the cube.
  Small displacements (`Touch`) preserve the `Follows` condition
  describing support of localized fields.
* Rapid decay gives negligibility.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

public section

open scoped Ultra.Auction Ultra.Grow

open Micro Ultra RM Years MeasureTheory
open scoped Matrix FastInstances FastInstances.Normed

variable [Request] [Design]

/-- Error margin in comparing physical and model fields. -/
@[expose] noncomputable def dust [Moment] : ℝ := m ^ (gam / 10000)

variable [Scene]

section
open scoped Years.TimePrice RM.BudgetPrice SessionPrice

theorem dust_scale :
    Ev (0 < dust) ∧ (dust ≺[faint] 1) ∧ (dust ≐[coarse] 1) := by
  unfold dust
  price []

/-- Relation of the core error margin to the gear and the
gear/radius range. -/
theorem BasicScale.dust_scale {C : Hy Cell} (h : BasicScale C) :
    (1 ≺[faint] dust ^ 1000 * C.P) ∧
    (C.R * C.P ≺[faint] dust ^ (-0.00001 : ℝ)) := by
  unfold dust
  constructor
  · price [h.lo]
  · price [h.upper]

end

variable {A B : Hy ℝ} {p q s t s' t' : Prop}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Support bookkeeping: significant only under condition `s`. -/
structure Audible (s : Prop) (x : Hy E) : Prop where
  poly : ‖x‖ ≲[coarse] 1
  quiet : ¬s → ‖x‖ ≺[coarse] 1

/-- Approximation within the margin. Often the right value lives on the torus. -/
structure Echo (A : Hy ℝ) (x y : Hy E) : Prop where
  left : ‖x‖ ≲[faint] A
  error : ‖x - y‖ ≲[faint] dust * A

/-- Support and error. -/
structure Stereo (A : Hy ℝ) (p s t : Prop) (x y : Hy E) : Prop where
  left : Audible s x
  right : Audible t y
  echo : p → Echo A x y

variable {x y x' y' : Hy E}

/-! ## Basics and linear operations -/

namespace Audible

theorem mono (hx : Audible s x) (h : s → s') : Audible s' x :=
  ⟨hx.poly, fun hn => hx.quiet (mt h hn)⟩

theorem full (hx : ‖x‖ ≲[coarse] 1) : Audible True x :=
  ⟨hx, fun h => (h trivial).elim⟩

theorem silent (hx : ‖x‖ ≺[coarse] 1) : Audible s x :=
  ⟨by ugrow [hx], fun _ => hx⟩

theorem zero : Audible (E := E) s 0 :=
  silent (by vgrow [])

theorem add (hx : Audible s x) (hy : Audible s y) : Audible s (x + y) :=
  ⟨by vgrow [hx.poly, hy.poly], fun hs => by vgrow [hx.quiet hs, hy.quiet hs]⟩

theorem smaller {u : Hy F} (hx : Audible s x) (h : ‖u‖ ≲[coarse] ‖x‖) : Audible s u :=
  ⟨by ugrow [hx.poly, h], fun hs => by ugrow [hx.quiet hs, h]⟩

theorem neg (hx : Audible s x) : Audible s (-x) :=
  hx.smaller (by vgrow [])

theorem change (hx : Audible s x) (h : ‖x' - x‖ ≺[coarse] 1) :
    Audible s x' :=
  ⟨by vgrow! [hx.poly, h], fun hs => by vgrow! [hx.quiet hs, h]⟩

theorem congr (hx : Audible s x) (h : Ev (x' = x)) : Audible s x' :=
  hx.smaller (by vgrow [h])

end Audible

namespace Echo

theorem right (h : Echo A x y) : ‖y‖ ≲[faint] A := by
  vgrow! [h.left, h.error, dust_scale]

theorem mono (h : Echo A x y) (hA : A ≲[faint] B) : Echo B x y :=
  ⟨by ugrow [h.left, hA], by ugrow [h.error, hA]⟩

theorem symm (h : Echo A x y) : Echo A y x := by
  refine ⟨h.right, ?_⟩
  simpa only [norm_sub_rev] using h.error

theorem trans (h : Echo A x y) (h' : Echo A y y') : Echo A x y' := by
  refine ⟨h.left, ?_⟩
  have he : Ev (x - y' = x - y + (y - y')) := .of_forall (by simp)
  vgrow [he, h.error, h'.error]

theorem refl (h : ‖x‖ ≲[faint] A) : Echo A x x :=
  ⟨h, by simp only [sub_self]; vgrow []⟩

theorem zero : Echo (E := E) A 0 0 := refl (by vgrow [])

theorem tiny (hx : ‖x‖ ≲[faint] dust * A) (hy : ‖y‖ ≲[faint] dust * A) :
    Echo A x y :=
  ⟨by ugrow [hx, dust_scale], by vgrow [hx, hy]⟩

theorem silent (hA : 1 ≲[coarse] A) (hx : ‖x‖ ≺[coarse] 1) (hy : ‖y‖ ≺[coarse] 1) :
    Echo A x y :=
  tiny (by ugrow [hx, hA, dust_scale]) (by ugrow [hy, hA, dust_scale])

theorem replaceRight (h : Echo A x y) (hy : ‖y - y'‖ ≲[faint] dust * A) : Echo A x y' :=
  h.trans ⟨h.right, hy⟩

theorem replaceLeft (h : Echo A x y) (hx : ‖x - x'‖ ≲[faint] dust * A) : Echo A x' y :=
  (h.symm.replaceRight hx).symm

theorem congr (h : Echo A x y) (hx : Ev (x' = x)) (hy : Ev (y' = y)) : Echo A x' y' := by
  have he := (hx.and hy).mono fun v => congrArg₂ (· - ·) v.1 v.2
  exact ⟨by vgrow [hx, h.left], by vgrow [he, h.error]⟩

theorem add (h : Echo A x y) (h' : Echo A x' y') : Echo A (x + x') (y + y') := by
  have he : Ev (x + x' - (y + y') = x - y + (x' - y')) := .of_forall (by intro; abel)
  exact ⟨by vgrow [h.left, h'.left], by vgrow [he, h.error, h'.error]⟩

theorem smaller {u v : Hy F} (h : Echo A x y) (hl : ‖u‖ ≲[faint] ‖x‖)
    (he : ‖u - v‖ ≲[faint] ‖x - y‖) : Echo A u v :=
  ⟨by ugrow [h.left, hl], by ugrow [h.error, he]⟩

theorem neg (h : Echo A x y) : Echo A (-x) (-y) := by
  have he : Ev (-x - -y = -(x - y)) := .of_forall (by intro; abel)
  exact h.smaller (by vgrow []) (by vgrow [he])

end Echo

namespace Stereo

theorem relabel (h : Stereo A p s t x y) (hp : q → p) (hs : s → s') (ht : t → t') :
    Stereo A q s' t' x y :=
  ⟨h.left.mono hs, h.right.mono ht, fun hq => h.echo (hp hq)⟩

theorem mono (h : Stereo A p s t x y) (hA : A ≲[faint] B) :
    Stereo B p s t x y :=
  ⟨h.left, h.right, fun hp => (h.echo hp).mono hA⟩

theorem symm (h : Stereo A p s t x y) : Stereo A p t s y x :=
  ⟨h.right, h.left, fun hp => (h.echo hp).symm⟩

theorem full (h : Echo A x y) (hA : A ≲[coarse] 1) : Stereo A p True True x y :=
  ⟨.full (by ugrow [h.left, hA, faint_coarse]),
    .full (by ugrow [h.right, hA, faint_coarse]),
    fun _ => h⟩

theorem unit (hx : ‖x‖ ≲[faint] 1) : Stereo 1 p True True x x :=
  full (.refl hx) (by ugrow [])

theorem zero : Stereo (E := E) A p s t 0 0 := ⟨.zero, .zero, fun _ => .zero⟩

theorem congr (h : Stereo A p s t x y) (hx : Ev (x' = x)) (hy : Ev (y' = y)) :
    Stereo A p s t x' y' :=
  ⟨h.left.congr hx, h.right.congr hy, fun hp => (h.echo hp).congr hx hy⟩

theorem add (h : Stereo A p s t x y) (h' : Stereo A p s t x' y') :
    Stereo A p s t (x + x') (y + y') :=
  ⟨h.left.add h'.left, h.right.add h'.right, fun hp => (h.echo hp).add (h'.echo hp)⟩

theorem neg (h : Stereo A p s t x y) : Stereo A p s t (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, fun hp => (h.echo hp).neg⟩

theorem smaller {u v : Hy F} (h : Stereo A p s t x y) (hl : ‖u‖ ≲[faint] ‖x‖)
    (hr : ‖v‖ ≲[faint] ‖y‖) (he : p → ‖u - v‖ ≲[faint] ‖x - y‖) :
    Stereo A p s t u v :=
  ⟨h.left.smaller (by ugrow [hl, faint_coarse]), h.right.smaller (by ugrow [hr, faint_coarse]),
    fun hp => (h.echo hp).smaller hl (he hp)⟩

theorem norm (h : Stereo A p s t x y) : Stereo A p s t ‖x‖ ‖y‖ := by
  refine h.smaller (by ugrow []) (by ugrow []) (fun _ => ?_)
  have he : Ev (|‖x‖ - ‖y‖| ≤ ‖x - y‖) := .of_forall (abs_norm_sub_norm_le ..)
  ugrow [he]

end Stereo

/-! ## Products -/

theorem Audible.product {G : Type*} [NormedAddCommGroup G] {u : Hy F} {v : Hy G}
    (hx : Audible s x) (hu : Audible t u) (h : ‖v‖ ≲[coarse] ‖x‖ * ‖u‖) : Audible (s ∧ t) v := by
  refine ⟨by ugrow [hx.poly, hu.poly, h], fun hn => ?_⟩
  by_cases hs : s
  · ugrow [hx.poly, hu.quiet (fun ht => hn ⟨hs, ht⟩), h]
  · ugrow [hx.quiet hs, hu.poly, h]

section

variable {K : Type*} [NormedField K] [NormedSpace K E] {u v : Hy K}

theorem Audible.smul (h : Audible s u) (h' : Audible t x) : Audible (s ∧ t) (u • x) :=
  h.product h' (by vgrow [])

theorem Echo.smul (h : Echo A u v) (h' : Echo B x y) : Echo (A * B) (u • x) (v • y) := by
  have he : Ev (u • x - v • y = u • (x - y) + (u - v) • y) := by
    refine .of_forall ?_
    intro
    rw [smul_sub, sub_smul, sub_add_sub_cancel]
  exact ⟨by vgrow [h.left, h'.left], by vgrow [he, h.left, h'.error, h.error, h'.right]⟩

theorem Stereo.smul (h : Stereo A p s t u v) (h' : Stereo B q s' t' x y) :
    Stereo (A * B) (p ∧ q) (s ∧ s') (t ∧ t') (u • x) (v • y) :=
  ⟨h.left.smul h'.left, h.right.smul h'.right, fun hp => (h.echo hp.1).smul (h'.echo hp.2)⟩

theorem Audible.scale (h : Audible s x) (hu : ‖u‖ ≲[coarse] 1) : Audible s (u • x) :=
  ((Audible.full hu).smul h).mono And.right

theorem Echo.scale (h : Echo A x y) (hu : Echo 1 u v) : Echo A (u • x) (v • y) :=
  (hu.smul h).mono (by ugrow [])

theorem Stereo.scale (h : Stereo A p s t x y) (hu : Stereo 1 p True True u v) :
    Stereo A p s t (u • x) (v • y) :=
  ((hu.smul h).relabel (fun a => ⟨a, a⟩) And.right And.right).mono (by ugrow [])

variable {u' v' : Hy K}

theorem Audible.mul (h : Audible s u) (h' : Audible t u') : Audible (s ∧ t) (u * u') :=
  h.smul h'

theorem Stereo.mul (h : Stereo A p s t u v) (h' : Stereo B q s' t' u' v') :
    Stereo (A * B) (p ∧ q) (s ∧ s') (t ∧ t') (u * u') (v * v') :=
  h.smul h'

end

/-! ## Finite arrays -/

variable {I J : Type*}

section
variable {f g : Hy (I → E)}

theorem Audible.sum (S : Finset I) (h : ∀ i : I, Audible s (f i)) :
    Audible s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (s := s) (E := E))
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Echo.sum (S : Finset I) (h : ∀ i : I, Echo A (f i) (g i)) :
    Echo A (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem Stereo.sum (S : Finset I) (h : ∀ i : I, Stereo A p s t (f i) (g i)) :
    Stereo A p s t (∑ i ∈ S, f i) (∑ i ∈ S, g i) :=
  ⟨.sum S (fun i => (h i).left), .sum S (fun i => (h i).right),
    fun hp => .sum S (fun i => (h i).echo hp)⟩

variable [Fintype I]

theorem Audible.pi (h : ∀ i : I, Audible s (f i)) : Audible s f := by
  classical
  have h₁ : Audible s (∑ i : I, Pi.single (M := fun _ => E) i (f i)) :=
    .sum _ fun i => (h i).smaller (by simp only [Pi.norm_single]; ugrow [])
  simpa only [Finset.univ_sum_single] using h₁

theorem Echo.pi (h : ∀ i : I, Echo A (f i) (g i)) : Echo A f g := by
  classical
  have h₁ : Echo A (∑ i : I, Pi.single (M := fun _ => E) i (f i))
      (∑ i : I, Pi.single (M := fun _ => E) i (g i)) :=
    .sum _ fun i => (h i).smaller (by simp only [Pi.norm_single]; ugrow [])
      (by simp only [← Pi.single_sub, Pi.norm_single]; ugrow [])
  simpa only [Finset.univ_sum_single] using h₁

theorem Stereo.pi (h : ∀ i : I, Stereo A p s t (f i) (g i)) : Stereo A p s t f g :=
  ⟨.pi (fun i => (h i).left), .pi (fun i => (h i).right),
    fun hp => .pi (fun i => (h i).echo hp)⟩

omit [Request] [Design] [Scene] in
theorem eval_norm (b : Budget) (f : Hy (I → E)) (i : Hy I) : ‖f i‖ ≲[b] ‖f‖ := by
  have h : Ev (‖f i‖ ≤ ‖f‖) := .of_forall (norm_le_pi_norm ..)
  ugrow [h]

theorem Audible.eval (h : Audible s f) (i : Hy I) : Audible s (f i) :=
  h.smaller (eval_norm _ f i)

theorem Stereo.eval (h : Stereo A p s t f g) (i : Hy I) : Stereo A p s t (f i) (g i) :=
  h.smaller (eval_norm _ f i) (eval_norm _ g i) (fun _ => eval_norm _ (f - g) i)

end

section
open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

variable [Fintype I] [Fintype J] {f g : Hy (Matrix J I E)}

theorem Audible.row (h : Audible s f) (j : Hy J) : Audible s (f j) :=
  Audible.eval (f := fun j => f j) h j

theorem Stereo.row (h : Stereo A p s t f g) (j : Hy J) : Stereo A p s t (f j) (g j) :=
  Stereo.eval (f := fun j => f j) (g := fun j => g j) h j

variable {a b : Hy (Matrix J I ℂ)} {u v u' v' : Hy (I → ℂ)}

theorem Audible.dot (h : Audible s u) (h' : Audible t v) : Audible (s ∧ t) (u ⬝ᵥ v) :=
  .sum _ fun i => (h.eval i).mul (h'.eval i)

theorem Stereo.dot (h : Stereo A p s t u v) (h' : Stereo B q s' t' u' v') :
    Stereo (A * B) (p ∧ q) (s ∧ s') (t ∧ t') (u ⬝ᵥ u') (v ⬝ᵥ v') :=
  .sum _ fun i => (h.eval i).mul (h'.eval i)

theorem Audible.mulVec (h : Audible s a) (h' : Audible t u) : Audible (s ∧ t) (a *ᵥ u) :=
  .pi fun j => (h.row j).dot h'

theorem Stereo.mulVec (h : Stereo A p s t a b) (h' : Stereo B q s' t' u v) :
    Stereo (A * B) (p ∧ q) (s ∧ s') (t ∧ t') (a *ᵥ u) (b *ᵥ v) :=
  .pi fun j => (h.row j).dot h'

end

/-! ## Integration on one space -/

section

variable [MeasurableSpace I] {μ : Hy (Measure I)} {S : Hy (Set I)}

/-- Polynomial total volume. -/
structure RoomVol (μ : Hy (Measure I)) : Prop where
  finite : Ev (IsFiniteMeasure μ)
  size : μ.real Set.univ ≲[coarse] 1

theorem room_tvol (n : ℕ) : RoomVol (I := V n) tvol where
  finite := .of_forall (by intro; infer_instance)
  size := by simp only [probReal_univ]; ugrow []

theorem RoomVol.bound (h : RoomVol μ) (S : Hy (Set I)) : μ.real S ≲[coarse] 1 := by
  have h' : Ev (0 ≤ μ.real S ∧ μ.real S ≤ μ.real Set.univ) := by
    refine h.finite.mono fun _ => ?_
    exact ⟨measureReal_nonneg, measureReal_mono (Set.subset_univ _)⟩
  ugrow [h', h.size]

variable [Nonempty I] {f g : Hy (I → E)}

theorem RoomVol.memLp (h : RoomVol μ) (hf : Ev (AEStronglyMeasurable f μ))
    (hb : ∀ i : Hy I, ‖f i‖ ≲[coarse] 1) (r : ENNReal) :
    Ev (MemLp f r μ) := by
  obtain ⟨_, -, -, hc⟩ := coarse.uniform (fun _ => True) (fun i => ‖f i‖) (fun _ => 1)
    (fun i _ => hb i)
  filter_upwards [h.finite, hf, hc] with j hμ hm hc
  exact MemLp.of_bound hm _ (.of_forall fun i => le_trans (le_abs_self _) (hc i trivial))

theorem RoomVol.integrable (h : RoomVol μ) (hf : Ev (AEStronglyMeasurable f μ))
    (hb : ∀ i : Hy I, ‖f i‖ ≲[coarse] 1) : Ev (Integrable f μ) :=
  (h.memLp hf hb 1).mono fun hm => memLp_one_iff_integrable.mp hm

variable [NormedSpace ℝ E]

omit [Request] [Design] [Scene] in
theorem setIntegral_bound (b : Budget) (h : Ev (μ S < ⊤))
    (hf : ∀ i : Hy I, Ev (i ∈ S) → ‖f i‖ ≲[b] A) :
    ‖∫ i in S, f i ∂μ‖ ≲[b] μ.real S * A := by
  obtain ⟨C, hC, -, hc⟩ := b.uniform (fun i => i ∈ S) (fun i => ‖f i‖) (fun _ => A) hf
  have hb : Ev (‖∫ i in S, f i ∂μ‖ ≤ C * |A| * μ.real S) :=
    (h.and hc).mono fun v =>
      norm_setIntegral_le_of_norm_le_const v.1 fun i hi => le_trans (le_abs_self _) (v.2 i hi)
  ugrow [b.bound_one.mpr hC, hb]

theorem RoomVol.setIntegral_silent (h : RoomVol μ)
    (hf : ∀ i : Hy I, Ev (i ∈ S) → ‖f i‖ ≺[coarse] 1) :
    ‖∫ i in S, f i ∂μ‖ ≺[coarse] 1 := by
  obtain ⟨C, hC, -, hc⟩ := coarse.uniform_little (fun i => i ∈ S) (fun i => ‖f i‖) (fun _ => 1)
    (fun i hi => Or.inr (hf i hi))
  have hb : Ev (‖∫ i in S, f i ∂μ‖ ≤ C * |(1 : ℝ)| * μ.real S) := by
    filter_upwards [h.finite, hc] with j hμ hv
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top ..) fun i hi =>
      le_trans (le_abs_self _) (hv i hi)
  ugrow [hC, hb, h.bound S]

theorem Echo.setIntegral (h : Ev (μ S < ⊤)) (hf : Ev (IntegrableOn f S μ))
    (hg : Ev (IntegrableOn g S μ))
    (he : ∀ i : Hy I, Ev (i ∈ S) → Echo A (f i) (g i)) :
    Echo (μ.real S * A) (∫ i in S, f i ∂μ) (∫ i in S, g i ∂μ) := by
  refine ⟨setIntegral_bound faint h (fun i hi => (he i hi).left), ?_⟩
  have hd := setIntegral_bound (A := dust * A) (f := fun i => f i - g i) faint h
    (fun i hi => (he i hi).error)
  have hs : Ev ((∫ i in S, f i - g i ∂μ) = (∫ i in S, f i ∂μ) - ∫ i in S, g i ∂μ) :=
    (hf.and hg).mono fun v => integral_sub v.1 v.2
  vgrow [hd, hs]

theorem Audible.integral (h : RoomVol μ)
    (hf : ∀ i : Hy I, Audible s (f i)) : Audible s (∫ i, f i ∂μ) := by
  constructor
  · have hfin : Ev (μ Set.univ < ⊤) := h.finite.mono fun _ => measure_lt_top ..
    have hb := setIntegral_bound (A := 1) (f := f) coarse hfin (fun i _ => (hf i).poly)
    simp only [setIntegral_univ, mul_one] at hb
    ugrow [h.size, hb]
  · intro hn
    simpa only [setIntegral_univ] using h.setIntegral_silent (f := f) (S := Set.univ)
      (fun i _ => (hf i).quiet hn)

end

/-! ## A pocket in matched spaces

Here we isolate the integration argument behind the approximation
by a torus model. On a small region (pocket) we can change variables
with almost constant Jacobian from one space to another. Within the
pocket we also distinguish the relevant points (conditions `L` and `R`
on the two spaces), which can be externally specified.
-/

section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure Pocket (X Y : Type) where
  left : Set X
  right : Set Y
  point : Y → X
  weight : Y → ℝ

/-- Hypotheses on a pocket `K` of volume scale `V`, density factor `J`. -/
structure FitsPocket (μ : Hy (Measure X)) (ν : Hy (Measure Y)) (V J : Hy ℝ)
    (L : Hy X → Prop) (R : Hy Y → Prop) (M : Hy X → Hy Y → Prop)
    (K : Hy (Pocket X Y)) : Prop where
  roomLeft : RoomVol μ
  roomRight : RoomVol ν
  measurableLeft : Ev (MeasurableSet K.left)
  measurableRight : Ev (MeasurableSet K.right)
  volume_scale : V ≐[coarse] 1
  size : ν.real K.right ≲[faint] V
  density : J ≐[faint] 1
  includesLeft {x : Hy X} : L x → Ev (x ∈ K.left)
  includesRight {y : Hy Y} : R y → Ev (y ∈ K.right)
  pair {y : Hy Y} (hy : Ev (y ∈ K.right)) :
    L (K.point y) ∨ R y → M (K.point y) y
  echo {y : Hy Y} (hy : Ev (y ∈ K.right)) : Echo 1 (K.weight y) J
  transport {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (f : Hy (X → B)) :
    Ev ((∫ x in K.left, f x ∂μ) = ∫ y in K.right, K.weight y • f (K.point y) ∂ν) ∧
    Ev (IntegrableOn f K.left μ →
      IntegrableOn (fun y => K.weight y • f (K.point y)) K.right ν)

variable [Nonempty X] [Nonempty Y]
variable {μ : Hy (Measure X)} {ν : Hy (Measure Y)} {V J : Hy ℝ}
  {L : Hy X → Prop} {R : Hy Y → Prop} {M : Hy X → Hy Y → Prop} {K : Hy (Pocket X Y)}
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Hy (X → G)} {g : Hy (Y → G)}

omit [Nonempty X] in
private theorem FitsPocket.inside
    (h : FitsPocket μ ν V J L R M K) (hA : 1 ≲[coarse] A)
    (hf : Ev (Integrable f μ)) (hg : Ev (Integrable g ν))
    (hl : ∀ x : Hy X, ¬L x → ‖f x‖ ≺[coarse] 1)
    (hr : ∀ y : Hy Y, ¬R y → ‖g y‖ ≺[coarse] 1)
    (he : ∀ {x : Hy X} {y : Hy Y}, M x y → Echo A (f x) (g y)) :
    Echo (V * A) (∫ x in K.left, f x ∂μ) (J • ∫ y in K.right, g y ∂ν) := by
  obtain ⟨hmap, hpres⟩ := h.transport f
  have hm : Ev (IntegrableOn (fun y => K.weight y • f (K.point y)) K.right ν) :=
    (hpres.and hf).mono fun v => v.1 v.2.restrict
  have hn : Ev (IntegrableOn (fun y => J • g y) K.right ν) :=
    hg.mono fun v => (v.smul J).restrict
  have ht : Ev (ν K.right < ⊤) :=
    h.roomRight.finite.mono fun _ => measure_lt_top ..
  have hp (y : Hy Y) (hy : Ev (y ∈ K.right)) :
      Echo A (K.weight y • f (K.point y)) (J • g y) := by
    refine Echo.scale ?_ (h.echo hy)
    by_cases hy' : L (K.point y) ∨ R y
    · exact he (h.pair hy hy')
    · exact .silent hA (hl _ (mt Or.inl hy')) (hr _ (mt Or.inr hy'))
  exact ((Echo.setIntegral ht hm hn hp).mono (by ugrow [h.size])).congr hmap
    (.of_forall (integral_smul ..).symm)

/-- Matched integrals. -/
theorem FitsPocket.integral_echo
    (h : FitsPocket μ ν V J L R M K) (hA : 1 ≲[coarse] A)
    (hf : Ev (Integrable f μ)) (hg : Ev (Integrable g ν))
    (hl : ∀ x : Hy X, ¬L x → ‖f x‖ ≺[coarse] 1)
    (hr : ∀ y : Hy Y, ¬R y → ‖g y‖ ≺[coarse] 1)
    (he : ∀ {x : Hy X} {y : Hy Y}, M x y → Echo A (f x) (g y)) :
    Echo (V * A) (∫ x, f x ∂μ) (J • ∫ y, g y ∂ν) := by
  have hf' : ‖∫ x in K.leftᶜ, f x ∂μ‖ ≺[coarse] 1 :=
    h.roomLeft.setIntegral_silent fun x hx => hl x (mt h.includesLeft (ev_not.mp hx))
  have hg' : ‖∫ y in K.rightᶜ, g y ∂ν‖ ≺[coarse] 1 :=
    h.roomRight.setIntegral_silent fun y hy => hr y (mt h.includesRight (ev_not.mp hy))
  have hout : Echo (V * A) (∫ x in K.leftᶜ, f x ∂μ) (J • ∫ y in K.rightᶜ, g y ∂ν) :=
    .silent (by ugrow [hA, h.volume_scale]) hf' (by vgrow [hg', faint_coarse, h.density])
  refine ((h.inside hA hf hg hl hr he).add hout).congr ?_ ?_
  · exact (h.measurableLeft.and hf).mono fun v => (integral_add_compl v.1 v.2).symm
  · filter_upwards [h.measurableRight, hg] with i hr hi
    rw [← smul_add, integral_add_compl hr hi]

/-- Stereo rule for integration. When comparison is expected
(condition `p`), significant values must be located in the matched
region. -/
theorem FitsPocket.integral
    (h : FitsPocket μ ν V J L R M K) (hA : 1 ≲[coarse] A)
    (hf : Ev (AEStronglyMeasurable f μ)) (hg : Ev (AEStronglyMeasurable g ν))
    (he : ∀ (x : Hy X) (y : Hy Y),
      Stereo A (p ∧ M x y) (s ∧ (p → L x)) (t ∧ (p → R y)) (f x) (g y)) :
    Stereo (V * A) p s t (∫ x, f x ∂μ) (J • ∫ y, g y ∂ν) := by
  have hl (x : Hy X) := (he x (Classical.ofNonempty : Hy Y)).left
  have hr (y : Hy Y) := (he (Classical.ofNonempty : Hy X) y).right
  constructor
  · exact Audible.integral h.roomLeft (fun x => (hl x).mono And.left)
  · exact (Audible.integral h.roomRight (fun y => (hr y).mono And.left)).scale
      (by ugrow [faint_coarse, h.density])
  · intro hp
    exact h.integral_echo hA (h.roomLeft.integrable hf (fun x => (hl x).poly))
      (h.roomRight.integrable hg (fun y => (hr y).poly))
      (fun x hx => (hl x).quiet fun v => hx (v.2 hp))
      (fun y hy => (hr y).quiet fun v => hy (v.2 hp))
      (fun v => (he ..).echo ⟨hp, v⟩)

/-- Version absorbing the density factor. -/
theorem FitsPocket.integral_absorb
    (h : FitsPocket μ ν V J L R M K) (hA : 1 ≲[coarse] A)
    (hf : Ev (AEStronglyMeasurable f μ)) (hg : Ev (AEStronglyMeasurable g ν))
    (he : ∀ (x : Hy X) (y : Hy Y),
      Stereo A (p ∧ M x y) (s ∧ (p → L x)) (t ∧ (p → R y)) (J • f x) (g y)) :
    Stereo (V * A) p s t (∫ x, f x ∂μ) (∫ y, g y ∂ν) := by
  have hm : Ev (AEStronglyMeasurable (fun x => J • f x) μ) :=
    hf.mono fun v => v.const_smul _
  have hd : Stereo 1 p True True J⁻¹ J⁻¹ := .unit (by ugrow [h.density])
  have hn : Ev (J ≠ 0) := by ugrow [h.density]
  refine ((h.integral hA hm hg he).scale hd).congr ?_ ?_
  · filter_upwards [hn] with i hi
    rw [integral_smul, inv_smul_smul₀ hi]
  · exact hn.mono fun v => (inv_smul_smul₀ v _).symm

end

/-! ## One-sided L² transfer

Again we only need to compare values in the pocket, in the case
the left-hand tail is negligible. We can restrict the left-hand
field to a further subset.
-/

section
open Front.Tcook
open scoped Real
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

omit [Request] [Design] [Scene] in
private theorem integral_by_energy (ν : Measure Y) [IsFiniteMeasure ν] (S : Set Y)
    (hm : MeasurableSet S) (u : Y → ℝ) {g : Y → F} (hg : MemLp g 2 ν) {a b : ℝ}
    (hb : 0 ≤ b) (h : ∀ y ∈ S, |u y| ≤ a + b * ‖g y‖ ^ 2) :
    |∫ y in S, u y ∂ν| ≤ ν.real S * a + b * lpNorm g 2 ν ^ 2 := by
  have hi := lp_sq_int hg
  have hi' := (hi.const_mul b).integrableOn (s := S)
  rw [lp_two_sq hg.aestronglyMeasurable]
  calc
    ‖∫ y in S, u y ∂ν‖ ≤ ∫ y in S, a + b * ‖g y‖ ^ 2 ∂ν :=
      norm_integral_le_of_norm_le ((integrable_const _).add hi') ((ae_restrict_mem hm).mono h)
    _ = ν.real S * a + b * ∫ y in S, ‖g y‖ ^ 2 ∂ν := by
      rw [integral_add (integrable_const _) hi', setIntegral_const, smul_eq_mul,
        integral_const_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun y => sq_nonneg _))) hb)

variable [Nonempty X] [Nonempty Y]
variable {μ : Hy (Measure X)} {ν : Hy (Measure Y)} {V J : Hy ℝ}
  {L : Hy X → Prop} {R : Hy Y → Prop} {M : Hy X → Hy Y → Prop} {K : Hy (Pocket X Y)}
  {g : Hy (Y → F)}

omit [Nonempty X] in
private theorem FitsPocket.by_energy {u : Hy (Y → ℝ)}
    (h : FitsPocket μ ν V J L R M K) (hg : Ev (MemLp g 2 ν))
    (hp : ∀ y : Hy Y, Ev (y ∈ K.right) → u y ≲[faint] A ^ 2 + B ^ 2 * ‖g y‖ ^ 2) :
    (∫ y in K.right, u y ∂ν) ≲[faint] |V| * A ^ 2 + B ^ 2 * lpNorm g 2 ν ^ 2 := by
  obtain ⟨c, hc, hc₀, hall⟩ := faint.uniform (fun y => y ∈ K.right) u
    (fun y => A ^ 2 + B ^ 2 * ‖g y‖ ^ 2) hp
  have he : Ev (|∫ y in K.right, u y ∂ν| ≤
      ν.real K.right * (c * A ^ 2) + c * B ^ 2 * lpNorm g 2 ν ^ 2) := by
    filter_upwards [h.roomRight.finite, h.measurableRight, hg, hall, hc₀] with i _ hm hi ha hc'
    apply integral_by_energy _ _ hm _ hi (by positivity)
    intro y hy
    have hp : 0 ≤ A ^ 2 + B ^ 2 * ‖g y‖ ^ 2 := by positivity
    simpa only [abs_of_nonneg hp, mul_add, mul_assoc] using ha y hy
  ugrow [faint.bound_one.mpr hc, he, h.size]

private theorem FitsPocket.energy {u : Hy (X → ℝ)}
    (h : FitsPocket μ ν V J L R M K) (hA : 1 ≲[coarse] A)
    (hu : Ev (Integrable u μ)) (hg : Ev (MemLp g 2 ν))
    (hl : ∀ x : Hy X, ¬L x → u x ≺[coarse] 1)
    (hp : ∀ (x : Hy X) (y : Hy Y), M x y → u x ≲[faint] A ^ 2 + B ^ 2 * ‖g y‖ ^ 2) :
    (∫ x, u x ∂μ) ≲[faint] |V| * A ^ 2 + B ^ 2 * lpNorm g 2 ν ^ 2 := by
  let r : Hy ℝ := |V| * A ^ 2 + B ^ 2 * lpNorm g 2 ν ^ 2
  have hb : (∫ y in K.right, K.weight y * u (K.point y) ∂ν) ≲[faint] r := by
    refine h.by_energy hg fun y hy => ?_
    have hw := (h.echo hy).left
    by_cases hm : L (K.point y)
    · ugrow [hw, hp _ _ (h.pair hy (.inl hm))]
    · ugrow [hw, hl _ hm, hA, faint_coarse]
  have hn : (∫ x in K.leftᶜ, u x ∂μ) ≺[coarse] 1 := by
    have := h.roomLeft.setIntegral_silent (f := u) (S := K.leftᶜ) fun x hx =>
      show ‖u x‖ ≺[coarse] 1 from by ugrow [hl x (mt h.includesLeft (ev_not.mp hx))]
    ugrow [this]
  have he := (h.measurableLeft.and hu).mono fun v => integral_add_compl v.1 v.2
  have ht := (h.transport u).1
  simp only [smul_eq_mul] at ht
  dsimp only [r] at hb
  ugrow [hb, hn, he, ht, hA, h.volume_scale]

variable {f : Hy (X → E)}

/-- Compare L² by pointwise domination in the pocket. -/
theorem FitsPocket.lpOn {S : Hy (Set X)}
    (h : FitsPocket μ ν V J L R M K) (hA : 1 ≲[coarse] A) (hm : Ev (MeasurableSet S))
    (hf : Ev (MemLp f 2 (μ.restrict S))) (hg : Ev (MemLp g 2 ν))
    (hl : ∀ x : Hy X, Ev (x ∈ S) → ¬L x → ‖f x‖ ≺[coarse] 1)
    (hp : ∀ (x : Hy X) (y : Hy Y), Ev (x ∈ S) → M x y → ‖f x‖ ≲[faint] |A| + |B| * ‖g y‖) :
    lpNorm f 2 (μ.restrict S) ≲[faint] √|V| * |A| + |B| * lpNorm g 2 ν := by
  let u : Hy (X → ℝ) := S.indicator (fun x => ‖f x‖ ^ 2)
  have hu : Ev (Integrable u μ) :=
    (hm.and hf).mono fun v => (integrable_indicator_iff v.1).mpr (lp_sq_int v.2)
  have hmem (x : Hy X) (hx : Ev (x ∈ S)) : Ev (u x = ‖f x‖ ^ 2) :=
    hx.mono fun v => Set.indicator_of_mem v _
  have hnon (x : Hy X) (hx : ¬Ev (x ∈ S)) : Ev (u x = 0) :=
    (ev_not.mpr hx).mono fun v => Set.indicator_of_notMem v _
  have hb := h.energy (B := B) hA hu hg (by
    intro x hn
    by_cases hx : Ev (x ∈ S)
    · ugrow [hmem x hx, hl x hx hn]
    · ugrow [hnon x hx]) (by
    intro x y hxy
    by_cases hx : Ev (x ∈ S)
    · ugrow [hmem x hx, hp x y hx hxy]
    · ugrow [hnon x hx])
  have he : Ev ((∫ x, u x ∂μ) = lpNorm f 2 (μ.restrict S) ^ 2) := by
    filter_upwards [hm, hf] with i hm hi
    rw [lp_two_sq hi.aestronglyMeasurable]
    exact integral_indicator hm
  have hn : Ev (0 ≤ lpNorm g 2 ν) := .of_forall lpNorm_nonneg
  ugrow [hb, he, hn]

theorem FitsPocket.lp
    (h : FitsPocket μ ν V J L R M K) (hA : 1 ≲[coarse] A)
    (hf : Ev (MemLp f 2 μ)) (hg : Ev (MemLp g 2 ν))
    (hl : ∀ x : Hy X, ¬L x → ‖f x‖ ≺[coarse] 1)
    (hp : ∀ (x : Hy X) (y : Hy Y), M x y → ‖f x‖ ≲[faint] |A| + |B| * ‖g y‖) :
    lpNorm f 2 μ ≲[faint] √|V| * |A| + |B| * lpNorm g 2 ν := by
  simpa only [Measure.restrict_univ] using h.lpOn (f := f) (B := B) hA
    (.of_forall MeasurableSet.univ) (hf.mono fun v => v.restrict _) hg
    (fun x _ => hl x) (fun x y _ => hp x y)

end

/-! ## Geometry on the torus

To get the right-hand pocket we take the preimage by `intoCube`
of a small ball. This map rolls coordinates into the cube at zero.
-/

section

omit [Request] [Design] [Scene]

open Metric
variable {n : ℕ}

theorem cube_measurable : Measurable (intoCube (n := n)) := by
  unfold intoCube toIcoMod
  simp only [toIcoDiv_eq_floor, zsmul_eq_mul, div_one, mul_one]
  exact Measurable.of_eval fun i => (measurable_pi_apply i).sub
    ((measurable_of_countable (f := fun z : ℤ => (z : ℝ))).comp
      (((measurable_pi_apply i).sub measurable_const).floor))

variable [LocalGeoAPI]

theorem integral_cube [NormedSpace ℝ E] (f : V n → E) :
    ∫ x, f (intoCube x) ∂tvol = ∫ x in ball 0 (1/2), f x := by
  have hp : TPer fun x => f (intoCube x) := fun x k => congrArg f (intoCube_add ..)
  rw [← hp.integral_ball 0]
  exact setIntegral_congr_fun measurableSet_ball fun x hx =>
    congrArg f (intoCube_eq (by simpa only [mem_ball, dist_zero_right] using hx))

theorem integrable_cube (f : V n → E) :
    Integrable (fun x => f (intoCube x)) tvol ↔ IntegrableOn f (ball 0 (1/2)) := by
  have hp : TPer fun x => f (intoCube x) := fun x k => congrArg f (intoCube_add ..)
  rw [← hp.integrableOn_closedBall 0]
  rw [IntegrableOn, ← Measure.restrict_congr_set (ball_ae_eq_closedBall 0 (by norm_num))]
  refine integrableOn_congr_fun (fun x hx => ?_) measurableSet_ball
  exact congrArg f (intoCube_eq (by simpa only [mem_ball, dist_zero_right] using hx))

section
variable {K : Set (V n)} (hm : MeasurableSet K) (hk : K ⊆ ball 0 (1/2))
include hm hk

theorem setIntegral_cube [NormedSpace ℝ E] (f : V n → E) :
    ∫ x in intoCube ⁻¹' K, f (intoCube x) ∂tvol = ∫ x in K, f x := by
  have hi : (intoCube ⁻¹' K).indicator (fun x => f (intoCube x)) =
      fun x => K.indicator f (intoCube x) :=
    funext fun _ => Set.indicator_comp_right _
  rw [← integral_indicator (cube_measurable hm), hi, integral_cube,
    setIntegral_indicator hm, Set.inter_eq_self_of_subset_right hk]

theorem integrableOn_cube (f : V n → E) :
    IntegrableOn (fun x => f (intoCube x)) (intoCube ⁻¹' K) tvol ↔ IntegrableOn f K := by
  have hi : (intoCube ⁻¹' K).indicator (fun x => f (intoCube x)) =
      fun x => K.indicator f (intoCube x) :=
    funext fun _ => Set.indicator_comp_right _
  rw [← integrable_indicator_iff (cube_measurable hm), hi, integrable_cube,
    integrableOn_indicator_iff hm, Set.inter_eq_self_of_subset_left hk]

theorem volume_cube :
    tvol.real (intoCube ⁻¹' K) = volume.real K := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    setIntegral_cube hm hk (fun _ => (1 : ℝ))

end

theorem cube_per {E' : Type*} {f : V n → E'} (h : TPer f) (x : V n) :
    f (intoCube x) = f x := by
  obtain ⟨k, hk⟩ := intoCube_shift x
  rw [hk, h x k]

theorem cube_add (x y : V n) :
    intoCube (intoCube x + intoCube y) = intoCube (x + y) := by
  obtain ⟨k, hk⟩ := intoCube_shift x
  obtain ⟨l, hl⟩ := intoCube_shift y
  rw [hk, hl, add_add_add_comm, ← grid_add, intoCube_add]

theorem cube_sub (x y : V n) :
    intoCube (intoCube x - intoCube y) = intoCube (x - y) := by
  obtain ⟨k, hk⟩ := intoCube_shift x
  obtain ⟨l, hl⟩ := intoCube_shift y
  rw [hk, hl, add_sub_add_comm, ← grid_sub, intoCube_add]

theorem cube_le (x : V n) : ‖intoCube x‖ ≤ ‖x‖ := by
  rcases lt_or_ge ‖x‖ (1/2) with h | h
  · rw [intoCube_eq h]
  · exact (norm_intoCube x).trans h

theorem cube_unwrap {x y : V n} (h : ‖intoCube (y - x)‖ + ‖intoCube x‖ < 1/2) :
    intoCube y - intoCube x = intoCube (y - x) := by
  have he : intoCube (intoCube (y - x) + intoCube x) = intoCube y := by
    rw [cube_add, sub_add_cancel]
  rw [intoCube_eq ((norm_add_le ..).trans_lt h)] at he
  exact sub_eq_iff_eq_add.mpr he.symm

theorem cube_neg_norm (x : V n) : ‖intoCube (-x)‖ = ‖intoCube x‖ := by
  have h (y : V n) : ‖intoCube (-y)‖ ≤ ‖intoCube y‖ := by
    have he : intoCube (-y) = intoCube (-intoCube y) := by
      have hz : intoCube (0 : V n) = 0 := intoCube_eq (by norm_num)
      simpa only [hz, zero_sub] using (cube_sub 0 y).symm
    rw [he]
    exact (cube_le _).trans_eq (norm_neg _)
  exact le_antisymm (h x) (by simpa only [neg_neg] using h (-x))

theorem cube_comm (x y : V n) : ‖intoCube (x - y)‖ = ‖intoCube (y - x)‖ := by
  rw [← neg_sub, cube_neg_norm]

theorem cube_triangle (x y z : V n) :
    ‖intoCube (x - z)‖ ≤ ‖intoCube (x - y)‖ + ‖intoCube (y - z)‖ := by
  rw [← sub_add_sub_cancel x y z, ← cube_add]
  exact (cube_le _).trans (norm_add_le ..)

end

/-! ## Cells and small displacements

On the torus side we will propagate support information
(`Follows`) through integrals where the kernels satisfy
localization at a scale small even compared with `pitch`
(in radius units).
-/

structure Arena (C : Hy Cell) : Prop where
  scale : BasicScale C
  chart : Ev (C.chart.valid C.c ∧ ‖C.chart.focus C.c‖ ≤ 0.11)

variable {C : Hy Cell}

theorem Valid.arena [Years.Pace] [Years.Timing] [Years.Span] [Years.GoodSpan]
    {i : HPane} (h : Valid i C) : Arena C :=
  ⟨h.scale, h.chart⟩

theorem BasicScale.radius_small (h : BasicScale C) : C.R ≺[faint] 1 := by
  ugrow [h.fast, h.radius]

/-- The torus points are very near each other. -/
@[expose] def Touch {n : ℕ} (C : Hy Cell) (X Y : Hy (V n)) : Prop :=
  ‖intoCube (X - Y)‖ ≺ C.R * pitch

namespace Touch

variable {n : ℕ} {X Y Z : Hy (V n)}

theorem small (h : Touch C X Y) : ‖intoCube (X - Y)‖ ≺ C.R := by
  unfold Touch at h
  ugrow [h, pitch_scale]

variable [LocalGeoAPI]

theorem symm (h : Touch C X Y) : Touch C Y X := by
  have he : Ev (‖intoCube (X - Y)‖ = ‖intoCube (Y - X)‖) :=
    .of_forall (cube_comm ..)
  unfold Touch at *
  ugrow [he, h]

theorem trans (h : Touch C X Y) (h' : Touch C Y Z) : Touch C X Z := by
  have he : Ev (‖intoCube (X - Z)‖ ≤ ‖intoCube (X - Y)‖ + ‖intoCube (Y - Z)‖) :=
    .of_forall (cube_triangle ..)
  unfold Touch at *
  ugrow [he, h, h']

theorem unwrap (h : Touch C X Y) (hc : BasicScale C)
    (hx : Ev (‖intoCube X‖ ≤ 0.2)) :
    ‖intoCube Y - intoCube X‖ ≺ C.R * pitch := by
  have hs : Ev (‖intoCube (Y - X)‖ + ‖intoCube X‖ < 1/2) := by
    aprice [h.symm.small, hc.radius_small, hx]
  have he := hs.mono fun v => cube_unwrap v
  have h' : ‖intoCube (Y - X)‖ ≺ C.R * pitch := h.symm
  vgrow [he, h']

end Touch

section

variable {X Y : Hy (V 4)}

theorem Arena.inside (hc : Arena C) (hx : ‖C.offset X‖ ≲ 1) :
    Ev (‖intoCube X‖ ≤ 0.2) := by
  have hc' : Ev (‖C.chart.focus C.c‖ ≤ 0.11) := hc.chart.mono fun v => v.2
  have he : ‖intoCube X - C.chart.focus C.c‖ ≺ 1 := by
    unfold Cell.offset at hx
    vgrow [hc.scale.radius_small, hc.scale.radius, hx]
  have ht : Ev (‖intoCube X‖ ≤ ‖intoCube X - C.chart.focus C.c‖ + ‖C.chart.focus C.c‖) :=
    .of_forall (norm_le_norm_sub_add ..)
  aprice [he, hc', ht]

variable [LocalGeoAPI]

theorem Touch.offset (h : Touch C X Y) (hc : Arena C) (hx : ‖C.offset X‖ ≲ 1) :
    ‖C.offset Y - C.offset X‖ ≺ pitch := by
  simp only [Cell.offset, ← smul_sub, sub_sub_sub_cancel_right]
  vgrow [h.unwrap hc.scale (hc.inside hx)]

theorem Touch.limited (h : Touch C X Y) (hc : Arena C) (hx : ‖C.offset X‖ ≲ 1) :
    ‖C.offset Y‖ ≲ 1 := by
  vgrow! [hx, h.offset hc hx, pitch_scale]

theorem Follows.touch {a : Hy Tag} (hx : Follows a (C.offset X)) (ha : Ev a.sound)
    (hc : Arena C) (h : Touch C X Y) : Follows a (C.offset Y) where
  near hy := by
    have hb : Ev (0 ≤ a.gap (C.offset Y) ∧
        a.gap (C.offset Y) ≤ a.gap (C.offset X) + 3 * ‖C.offset Y - C.offset X‖) := by
      simp only [← dist_eq_norm]
      exact ha.mono fun v => ⟨Tag.nonneg .., Tag.gap_lip v ..⟩
    have hl := h.symm.limited hc hy
    ugrow [hb, hx.near hl, h.offset hc hl]
  limited hl := h.limited hc (hx.limited hl)
  time hl := by
    obtain ⟨t, ht, he⟩ := hx.time hl
    obtain ⟨s, hs, hs'⟩ := exists_between ht
    have hd : Ev (|C.offset Y 0 - C.offset X 0| ≤ ‖C.offset Y - C.offset X‖) :=
      .of_forall (norm_le_pi_norm (C.offset Y - C.offset X) 0)
    exact ⟨s, hs', by aprice [he, hs, hd, h.offset hc (hx.limited hl), pitch_scale]⟩

end

/-! ## Rapid decay and localization

Arbitrary-power estimates give negligibility as soon as their
ratio gains strictly even against subpower losses.
-/

theorem power_over (ha : 1 ≺[faint] A) (hb : B ≲[coarse] 1) :
    ∃ n : ℕ, B ≺[faint] A ^ n := by
  have h : Huge 0 |A| := by
    intro Z hZ
    obtain ⟨z, hz⟩ := std_zero_iff.mp hZ
    ugrow [ha, hz]
  have he : coarse ≤ Budget.poly 0 |A| :=
    (BudgetPrice.huge.poly_le_iff_lt h).mpr (by ugrow [ha])
  obtain ⟨D, hD, hB⟩ := h.bound_poly_iff.mp (hb.mono he)
  obtain ⟨d, hd⟩ := std_zero_iff.mp hD
  obtain ⟨n, hn⟩ := exists_nat_gt d
  exact ⟨n, by aprice [ha, hB, hd, hn]⟩

theorem power_decay {X : Hy ℝ} (ha : 1 ≺[faint] A) (hb : B ≲[coarse] 1)
    (h : ∀ n : ℕ, X ≲[faint] B / A ^ n) : X ≺[coarse] 1 := by
  by_contra hx
  obtain ⟨n, hn⟩ := power_over (B := B / X) ha (by ugrow [hb, hx])
  ugrow [hx, hn, h n]

/-- Rapid localization, at high frequency. -/
theorem High.audible {p d : Hy ℝ} (hp : High C p) (hd : Ev (0 ≤ d))
    (ha : A ≲[coarse] 1)
    (hx : ∀ n : ℕ, ‖x‖ ≲[faint] A / (1 + p * d) ^ n) :
    Audible (d ≺ C.R * pitch) x := by
  refine ⟨by ugrow [hx 0, ha, faint_coarse], fun hn => power_decay ?_ ha hx⟩
  ugrow [hd, hn, hp.one_le, hp.pitch_sep, pitch_scale]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
