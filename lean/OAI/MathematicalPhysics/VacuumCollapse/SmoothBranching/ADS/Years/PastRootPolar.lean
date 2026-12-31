module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootForm
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax

/-!
# Polarizing and differentiating the action

Algebraic facts about the raw and transformed nonlinearities.
All the slots expected to be linear really are linear, even
on unrestricted arrays: we have chosen everywhere-linear
extensions for integration (including spectral pairings).

For differentiation, it's useful that these are genuinely
polynomial expressions. We only need lines over ℂ; the `Stroke`
calculus handles that even in abstract vector spaces, so continuity
issues for the operators don't arise. In particular `gGrad` is
differentiable on lines, which will let us use Cauchy estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Micro RM Action Null

variable {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
  [Module ℂ E] [Module ℂ F] [Module ℂ G]

/-! ### Linearity laws -/

/-- Linearity over ℂ, used to abbreviate the collection of equalities
for zero, addition, negation, subtraction and scaling (and finite sums)
in one slot of an expression. -/
abbrev Laws (L : E → F) : Prop := IsLinearMap ℂ L

namespace Laws

variable {L M : E → F} {N : F → G} {c : ℂ}

theorem map_sum (h : Laws L) {ι : Type*} (s : Finset ι) (f : ι → E) :
    L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) :=
  _root_.map_sum (h.mk' L) f s

theorem comp (h : Laws N) (g : Laws L) : Laws (fun x => N (L x)) :=
  ((h.mk' N).comp (g.mk' L)).isLinear

theorem fromLinear (T : E →ₗ[ℂ] F) : Laws (fun x => T x) :=
  T.isLinear

theorem add (h : Laws L) (g : Laws M) : Laws (fun x => L x + M x) :=
  fromLinear (h.mk' L + g.mk' M)

theorem neg (h : Laws L) : Laws (fun x => -L x) :=
  fromLinear (-h.mk' L)

theorem sub (h : Laws L) (g : Laws M) : Laws (fun x => L x - M x) :=
  fromLinear (h.mk' L - g.mk' M)

theorem smul (h : Laws L) : Laws (fun x => c • L x) :=
  fromLinear (c • h.mk' L)

theorem mul {L : E → ℂ} (h : Laws L) : Laws (fun x => c * L x) :=
  h.smul

theorem mul_right {L : E → ℂ} (h : Laws L) : Laws (fun x => L x * c) := by
  simpa only [mul_comm c] using h.mul (c := c)

theorem div {L : E → ℂ} (h : Laws L) : Laws (fun x => L x / c) := by
  simpa only [div_eq_mul_inv] using h.mul_right (c := c⁻¹)

theorem sum {ι : Type*} {s : Finset ι} {f : E → ι → F}
    (h : ∀ i, Laws (fun x => f x i)) : Laws (fun x => ∑ i ∈ s, f x i) where
  map_add x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (h i).map_add x y)
  map_smul a x := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => (h i).map_smul a x)

theorem pi {ι : Type*} {f : E → ι → F} (h : ∀ i, Laws (fun x => f x i)) :
    Laws f where
  map_add x y := funext fun i => (h i).map_add x y
  map_smul a x := funext fun i => (h i).map_smul a x

theorem eval {ι : Type*} {i : ι} : Laws (fun x : ι → F => x i) where
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem self : Laws (fun x : E => x) where
  map_add _ _ := rfl
  map_smul _ _ := rfl

end Laws

/-! ### Polynomial curves -/

/-- Evidence that `f : ℂ → E` is given by a polynomial, with formal derivative
at `z` as specified. Uses closure under addition and multiplication by the variable.
This avoids having to specify a topology on the vector space. -/
inductive Stroke (z : ℂ) : (ℂ → E) → E → Prop
  | const (a : E) : Stroke z (fun _ => a) 0
  | add {f g : ℂ → E} {a b : E} (hf : Stroke z f a) (hg : Stroke z g b) :
      Stroke z (fun w => f w + g w) (a + b)
  | step {f : ℂ → E} {a : E} (hf : Stroke z f a) :
      Stroke z (fun w => w • f w) (f z + z • a)

namespace Stroke

variable {z : ℂ}

theorem line (a b : E) : Stroke z (fun w => a + w • b) b := by
  simpa only [smul_zero, add_zero, zero_add] using (Stroke.const (z := z) a).add (Stroke.const b).step

variable {f g : ℂ → E} {a b : E}

theorem linear {L : E → F} (h : Laws L) (hf : Stroke z f a) :
    Stroke z (fun w => L (f w)) (L a) := by
  induction hf with
  | const a => rw [h.map_zero]; exact .const _
  | add _ _ ih₁ ih₂ => simp only [h.map_add]; exact ih₁.add ih₂
  | step _ ih => simp only [h.map_add, h.map_smul]; exact ih.step

theorem smul (hf : Stroke z f a) (c : ℂ) :
    Stroke z (fun w => c • f w) (c • a) :=
  linear Laws.self.smul hf

theorem neg (hf : Stroke z f a) : Stroke z (fun w => -f w) (-a) :=
  linear Laws.self.neg hf

theorem sub (hf : Stroke z f a) (hg : Stroke z g b) :
    Stroke z (fun w => f w - g w) (a - b) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Substituting a polynomial curve in a linear slot. -/
theorem vary {L : ℂ → E → F} {K : E → F}
    (h : ∀ w, Laws (L w)) (k : Laws K)
    (d : ∀ x, Stroke z (fun w => L w x) (K x))
    (hf : Stroke z f a) :
    Stroke z (fun w => L w (f w)) (L z a + K (f z)) := by
  induction hf with
  | const => rw [(h z).map_zero, zero_add]; exact d _
  | add _ _ ih₁ ih₂ =>
    simp only [(h _).map_add, k.map_add]
    rw [add_add_add_comm]
    exact ih₁.add ih₂
  | step _ ih =>
    simp only [(h _).map_smul, (h z).map_add, k.map_smul, add_assoc, ← smul_add]
    exact ih.step

theorem hasDerivAt {p : ℂ → ℂ} {e : ℂ} (h : Stroke z p e) :
    HasDerivAt p e z := by
  induction h with
  | const => exact hasDerivAt_const ..
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | step _ ih => simpa only [id, one_mul] using! (hasDerivAt_id _).mul ih

end Stroke

structure Laws₂ (B : E → E → F) : Prop where
  one {y} : Laws (B · y)
  two {x} : Laws (B x ·)

structure Laws₃ (B : E → E → E → F) : Prop where
  one {y z} : Laws (B · y z)
  two {x z} : Laws (B x · z)
  three {x y} : Laws (B x y ·)

structure Laws₄ (B : E → E → E → E → F) : Prop where
  one {y z t} : Laws (B · y z t)
  two {x z t} : Laws (B x · z t)
  three {x y t} : Laws (B x y · t)
  four {x y z} : Laws (B x y z ·)

section

variable {z : ℂ} {f g s t : ℂ → E} {a b c d : E}

theorem Laws₂.stroke {B : E → E → F} (h : Laws₂ B)
    (hf : Stroke z f a) (hg : Stroke z g b) :
    Stroke z (fun w => B (f w) (g w)) (B a (g z) + B (f z) b) :=
  .vary (L := fun w x => B x (g w)) (fun _ => h.one) h.one (fun _ => .linear h.two hg) hf

theorem Laws₃.slot {B : E → E → E → F} (h : Laws₃ B) {x} : Laws₂ (B x) :=
  ⟨h.two, h.three⟩

theorem Laws₄.slot {B : E → E → E → E → F} (h : Laws₄ B) {x} : Laws₃ (B x) :=
  ⟨h.two, h.three, h.four⟩

theorem Laws₃.stroke {B : E → E → E → F} (h : Laws₃ B)
    (hf : Stroke z f a) (hg : Stroke z g b) (hs : Stroke z s c) :
    Stroke z (fun w => B (f w) (g w) (s w))
      (B a (g z) (s z) + (B (f z) b (s z) + B (f z) (g z) c)) :=
  .vary (L := fun w x => B x (g w) (s w)) (fun _ => h.one) (h.one.add h.one)
    (fun _ => h.slot.stroke hg hs) hf

theorem Laws₄.stroke {B : E → E → E → E → F} (h : Laws₄ B)
    (hf : Stroke z f a) (hg : Stroke z g b) (hs : Stroke z s c) (ht : Stroke z t d) :
    Stroke z (fun w => B (f w) (g w) (s w) (t w))
      (B a (g z) (s z) (t z) +
        (B (f z) b (s z) (t z) + (B (f z) (g z) c (t z) + B (f z) (g z) (s z) d))) :=
  .vary (L := fun w x => B x (g w) (s w) (t w)) (fun _ => h.one)
    (h.one.add (h.one.add h.one))
    (fun _ => h.slot.stroke hg hs ht) hf

end

/-! ### Multilinearity of forms

E.g. for additivity in the first slot of `cubic`,
use `linear_cubic.one.map_add`.
-/

theorem linear_cbra {I : Type} [Swap I] : Laws₂ (cbra (I := I)) where
  one := by
    intro
    unfold cbra
    constructor
    · intro x z
      rw [map_add, pair_add_left]
    · intro c x
      rw [map_smulₛₗ, pair_smul_left, starRingEnd_self_apply]
      rfl
  two := ⟨fun _ _ => pair_add_right .., fun _ _ => pair_smul_right ..⟩

theorem linear_ap {I J : Type} {T : MatOp I J} : Laws (fun x => T x) :=
  Laws.fromLinear T.run

section

variable [RawKit]

theorem linear_triAt [StagePt] {p} : Laws₃ (triAt p) := by
  constructor
  all_goals
    intros
    unfold triAt
    iterate 3
      apply Laws.sum
      intro
  · exact Laws.eval.mul.mul_right.mul_right
  · exact Laws.eval.mul.mul_right
  · exact Laws.eval.mul

theorem linear_quartAt {p} : Laws₄ (quartAt p) := by
  constructor
  all_goals
    intros
    unfold quartAt
    iterate 4
      apply Laws.sum
      intro
  · exact Laws.eval.mul.mul_right.mul_right.mul_right
  · exact Laws.eval.mul.mul_right.mul_right
  · exact Laws.eval.mul.mul_right
  · exact Laws.eval.mul

variable [Period]

theorem linear_realizePhase {p : ESU} : Laws (fun x => realizePhase x p) :=
  Laws.eval.comp ((Laws.fromLinear toFn).comp linear_ap)

theorem linear_rawTri [StagePt] : Laws₃ rawTri := by
  constructor
  all_goals
    intros
    unfold rawTri
    apply (Laws.fromLinear (hintegral _)).comp
    apply Laws.pi
    intro
  · exact linear_triAt.one.comp linear_realizePhase
  · exact linear_triAt.two.comp linear_realizePhase
  · exact linear_triAt.three.comp linear_realizePhase

theorem linear_rawQuart : Laws₄ rawQuart := by
  constructor
  all_goals
    intros
    unfold rawQuart
    apply (Laws.fromLinear (hintegral _)).comp
    apply Laws.pi
    intro
  · exact linear_quartAt.one.comp linear_realizePhase
  · exact linear_quartAt.two.comp linear_realizePhase
  · exact linear_quartAt.three.comp linear_realizePhase
  · exact linear_quartAt.four.comp linear_realizePhase

end

theorem Laws₃.shuffle {V : Type} [AddCommGroup V] [Module ℂ V]
    {B : V → V → V → ℂ} (h : Laws₃ B) :
    Laws₃ (triShuffle B) := by
  unfold triShuffle
  exact
    ⟨(h.one.add h.three).add h.two,
     (h.two.add h.one).add h.three,
     (h.three.add h.two).add h.one⟩

theorem Laws₄.shuffle {V : Type} [AddCommGroup V] [Module ℂ V]
    {B : V → V → V → V → ℂ} (h : Laws₄ B) :
    Laws₄ (quartShuffle B) := by
  unfold quartShuffle
  exact
    ⟨((((h.one.add h.one).add h.three).add h.one).add h.three).add h.three,
     ((((h.two.add h.three).add h.one).add h.three).add h.one).add h.four,
     ((((h.three.add h.two).add h.two).add h.four).add h.four).add h.one,
     ((((h.four.add h.four).add h.four).add h.two).add h.two).add h.two⟩

section

variable [RawKit] [Period]

theorem linear_quartFourth : Laws₄ quartFourth :=
  linear_rawQuart.shuffle

theorem linear_quartic : Laws₄ quartic := by
  unfold quartic
  exact ⟨linear_quartFourth.one.div, linear_quartFourth.two.div,
    linear_quartFourth.three.div, linear_quartFourth.four.div⟩

variable [StagePt]

theorem linear_triThird : Laws₃ triThird :=
  linear_rawTri.shuffle

theorem linear_cubic : Laws₃ cubic := by
  unfold cubic
  exact ⟨linear_triThird.one.div, linear_triThird.two.div, linear_triThird.three.div⟩

theorem linear_rawB {v} : Laws₂ (rawB v) := by
  unfold rawB
  exact ⟨linear_triThird.two.add linear_quartFourth.three.div,
    linear_triThird.three.add linear_quartFourth.four.div⟩

theorem linear_rawVar [KitPt] {A v} : Laws (rawVar A v) := by
  unfold rawVar
  exact (linear_cbra.one.add linear_triThird.three.div).add linear_quartFourth.four.div

end

section

variable [Request] [Design] [Scene] [Null.Tie] [Ultra.UIdx] [Horizon]

theorem linear_tie : Laws₂ (fun x y => tie x y) :=
  ⟨Laws.fromLinear (tie.flip _), Laws.fromLinear (tie _)⟩

theorem linear_tieDeriv {u} : Laws (tieDeriv u) := by
  unfold tieDeriv
  exact Laws.self.add linear_tie.two.smul

variable [RawKit] [KitPt] [StagePt]

theorem linear_gGrad {A u} : Laws (gGrad A u) := by
  unfold gGrad
  exact (linear_rawVar.comp linear_tieDeriv).sub linear_cbra.one

theorem linear_gForce {A x} : Laws (gForce A x) := by
  unfold gForce
  exact linear_gGrad.comp linear_ap

theorem linear_hessCore {u} : Laws₂ (hessCore u) := by
  unfold hessCore
  constructor
  · intro
    apply Laws.sub
    · exact (linear_rawB.one.comp linear_tieDeriv).add
        (linear_cbra.two.comp (linear_ap.comp linear_tieDeriv))
    · exact linear_cbra.two.comp linear_ap
  · intro
    exact ((linear_rawB.two.comp linear_tieDeriv).add
      (linear_cbra.one.comp linear_tieDeriv)).sub linear_cbra.one

theorem linear_gThree : Laws₃ gThree := by
  unfold gThree
  constructor
  all_goals intros; apply Laws.add; apply Laws.add
  · exact linear_cubic.one.mul.add (linear_cbra.two.comp (linear_ap.comp linear_tie.one))
  · exact linear_cbra.two.comp (linear_ap.comp linear_tie.one)
  · exact linear_cbra.one
  · exact linear_cubic.two.mul.add (linear_cbra.two.comp (linear_ap.comp linear_tie.two))
  · exact linear_cbra.one
  · exact linear_cbra.two.comp (linear_ap.comp linear_tie.one)
  · exact linear_cubic.three.mul.add linear_cbra.one
  · exact linear_cbra.two.comp (linear_ap.comp linear_tie.two)
  · exact linear_cbra.two.comp (linear_ap.comp linear_tie.two)

theorem linear_gFour : Laws₄ gFour := by
  unfold gFour
  constructor
  all_goals intros; apply Laws.add; apply Laws.add
  · exact (linear_cbra.two.comp (linear_ap.comp linear_tie.one)).mul
  · exact (linear_cubic.one.comp linear_tie.one).mul
  · exact linear_cubic.one.mul
  · exact (linear_cbra.two.comp (linear_ap.comp linear_tie.two)).mul
  · exact (linear_cubic.one.comp linear_tie.two).mul
  · exact linear_cubic.two.mul
  · exact (linear_cbra.one.comp linear_tie.one).mul
  · exact linear_cubic.two.mul
  · exact (linear_cubic.three.comp linear_tie.one).mul
  · exact (linear_cbra.one.comp linear_tie.two).mul
  · exact linear_cubic.three.mul
  · exact (linear_cubic.three.comp linear_tie.two).mul

end

/-! ### Differentiability of the nonlinear terms -/

theorem Stroke.mul {z : ℂ} {p : ℂ → ℂ} {v : ℂ} (h : Stroke z p v) (c : ℂ) :
    Stroke z (fun w => c * p w) (c * v) :=
  h.smul c

theorem Stroke.div {z : ℂ} {p : ℂ → ℂ} {v : ℂ} (h : Stroke z p v) (c : ℂ) :
    Stroke z (fun w => p w / c) (v / c) :=
  linear Laws.self.div h

/-- Polynomiality, here via the unexpanded raw variation. -/
theorem Stroke.gGrad [Request] [Design] [Scene] [Null.Tie] [Ultra.UIdx] [Horizon]
    [RawKit] [KitPt] [StagePt] {z : ℂ} {A u t : ℂ → RawField} {A' u' t' : RawField}
    (hA : Stroke z A A') (hu : Stroke z u u') (ht : Stroke z t t') :
    ∃ d : ℂ, Stroke z (fun w => Years.gGrad (A w) (u w) (t w)) d := by
  have hv := hu.add (linear_tie.stroke hu hu)
  have hw := ht.add ((linear_tie.stroke hu ht).smul 2)
  unfold Years.gGrad rawVar tied tieDeriv
  exact ⟨_, (((linear_cbra.stroke hw ((Stroke.linear linear_ap hv).sub hA)).add
    ((linear_triThird.stroke hv hv hw).div 2)).add
    ((linear_quartFourth.stroke hv hv hv hw).div 6)).sub
    (linear_cbra.stroke ht (Stroke.linear linear_ap hu))⟩

section
variable [Request] [Design] [Scene] [Null.Tie] [Ultra.UIdx] [Horizon]
  [RawKit] [KitPt] [StagePt]

theorem differentiable_gGrad_line (A u h t) :
    Differentiable ℂ (fun z : ℂ => gGrad A (u + z • h) t) := by
  intro z
  obtain ⟨_, d⟩ := Stroke.gGrad (z := z) (.const A) (.line u h) (.const t)
  exact d.hasDerivAt.differentiableAt

theorem gForce_line (A x h t z) :
    gForce A (x + (z : ℂ) • h) t =
      gGrad A (injectPair x + z • (injectPair h)) (injectPair t) := by
  rw [gForce, linear_ap.map_add, linear_ap.map_smul]

theorem differentiable_gForce_line (A x h t) :
    Differentiable ℂ (fun z : ℂ => gForce A (x + z • h) t) := by
  simp only [gForce_line]
  exact differentiable_gGrad_line _ _ _ _

end

/-! ### A Cauchy estimate

Convenient to apply on lines after step normalization.
The non-sharp constant also lets us cover radius one.
-/

section
open Metric
variable {f : ℂ → ℂ} {R B : ℝ}

private theorem cauchy_max (hr : 0 < R)
    (h : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    {z : ℂ} (hz : ‖z‖ ≤ R) : ‖f z‖ ≤ B := by
  rw [← closure_ball _ hr.ne'] at hf
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl
  · simpa only [frontier_ball _ hr.ne', mem_sphere, dist_zero_right] using h
  · simpa only [closure_ball _ hr.ne', mem_closedBall, dist_zero_right] using hz

private theorem cauchy_step (hr : 0 < R)
    (h : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B) (hf : DifferentiableOn ℂ f (closedBall 0 R)) :
    (∀ z, ‖z‖ = R → ‖dslope f 0 z‖ ≤ 2 * B / R) ∧
      DifferentiableOn ℂ (dslope f 0) (closedBall 0 R) := by
  refine ⟨fun z hz => ?_,
    (Complex.differentiableOn_dslope (closedBall_mem_nhds _ hr)).2 hf⟩
  have ht := (norm_sub_le (f z) (f 0)).trans
    (add_le_add (h z hz) (cauchy_max hr h hf (by rw [norm_zero]; exact hr.le)))
  rw [← sub_smul_dslope, sub_zero, norm_smul, hz] at ht
  rw [le_div_iff₀ hr, two_mul, mul_comm]
  exact ht

theorem taylor_cauchy (h : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hr : 1 ≤ R) :
    ‖f 1 - f 0 - deriv f 0‖ ≤ 4 * B / R ^ 2 := by
  have hr0 := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨h₁, hf₁⟩ := cauchy_step hr0 h hf
  obtain ⟨h₂, hf₂⟩ := cauchy_step hr0 h₁ hf₁
  have hz := cauchy_max hr0 h₂ hf₂ (z := 1) (by simpa only [norm_one])
  have eq : 2 * (2 * B / R) / R = 4 * B / R ^ 2 := by
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  rw [← sub_smul_dslope f, sub_zero, one_smul, ← dslope_same,
    ← sub_smul_dslope, sub_zero, one_smul, ← eq]
  exact hz

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
