module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Chart
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Basic lemmas for transmission

Adjoint notation, generated canonical relations, families of charts.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit

open Filter Symp
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {P Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-! ## Adjoint -/

section

variable [CompleteSpace Z]

lemma adj_inner_left (A : Op Z) (x y : Z) : ⟪adj A x, y⟫ = ⟪x, A y⟫ :=
  A.adjoint_inner_left ..

lemma adj_inner_right (A : Op Z) (x y : Z) : ⟪x, adj A y⟫ = ⟪A x, y⟫ :=
  A.adjoint_inner_right ..

lemma adj_adj (A : Op Z) : adj (adj A) = A := A.adjoint_adjoint

lemma adj_comp (A B : Op Z) : adj (A.comp B) = (adj B).comp (adj A) :=
  A.adjoint_comp B

lemma adj_eq {A B : Op Z} :
    adj A = B ↔ ∀ x y, ⟪B x, y⟫ = ⟪x, A y⟫ :=
  ⟨fun h => h ▸ adj_inner_left A, fun h =>
    ContinuousLinearMap.ext fun x =>
      ext_inner_right ℝ fun y => (adj_inner_left A x y).trans (h x y).symm⟩

lemma adj_eq_self {A : Op Z} :
    adj A = A ↔ ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫ :=
  adj_eq

lemma adj_one : adj (1 : Op Z) = 1 := adj_eq.mpr (fun _ _ => rfl)

lemma adj_mul (A B : Op Z) : adj (A * B) = adj B * adj A := adj_comp ..

lemma adj_pow (A : Op Z) (n : ℕ) : adj (A ^ n) = adj A ^ n := by
  induction n with
  | zero => simp only [pow_zero, adj_one]
  | succ n ih => rw [pow_succ, adj_mul, ih, pow_succ']

def adjL : Op (Op Z) := ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap

lemma adjL_apply (A : Op Z) : adjL A = adj A := rfl

lemma norm_adj (A : Op Z) : ‖adj A‖ = ‖A‖ :=
  ContinuousLinearMap.adjoint.norm_map A

lemma contDiff_adj {k : ℕ∞ω} : ContDiff ℝ k (adj (Z := Z)) :=
  adjL.contDiff

lemma adj_add (A B : Op Z) : adj (A + B) = adj A + adj B := adjL.map_add ..

lemma adj_smul (t : ℝ) (A : Op Z) : adj (t • A) = t • adj A := adjL.map_smul ..

lemma adj_neg (A : Op Z) : adj (-A) = -adj A := adjL.map_neg ..

end

/-! ## Partial derivatives and the implicit function theorem -/

section

variable {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f : X × Y → W} {x : X} {y : Y}

lemma partial_right (h : DifferentiableAt ℝ f (x, y)) :
    fderiv ℝ (fun t => f (x, t)) y =
      (fderiv ℝ f (x, y)).comp (.inr ℝ X Y) :=
  (h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv

lemma ccomp {g : Y → W} {f : X → Y} {k : ℕ∞ω}
    (hg : ContDiffAt ℝ k g y) (hf : ContDiffAt ℝ k f x) (h : f x = y := by rfl) :
    ContDiffAt ℝ k (fun t => g (f t)) x :=
  ContDiffAt.comp x (h.symm ▸ hg) hf

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace W] {k : ℕ∞ω}

lemma implicit_zero (hk : k ≠ 0) (h : ContDiffAt ℝ k f (x, y)) (hz : f (x, y) = 0)
    (hi : (fderiv ℝ (fun t => f (x, t)) y).IsInvertible) :
    ∃ g : X → Y, g x = y ∧ ContDiffAt ℝ k g x ∧
      (∀ᶠ u in 𝓝 x, f (u, g u) = 0) ∧
      (∀ᶠ z in 𝓝 (x, y), f z = 0 ↔ g z.1 = z.2) := by
  rw [partial_right (h.differentiableAt hk)] at hi
  rw [← hz]
  exact ⟨_, h.implicitFunction_apply_self hk hi, h.contDiffAt_implicitFunction hk hi,
    h.eventually_apply_implicitFunction hk hi,
    h.eventually_apply_eq_iff_implicitFunction hk hi⟩

lemma contDiffAt_inverse (hk : k ≠ 0) (f : X → Y ≃ W) {z : W}
    (h : ContDiffAt ℝ k (fun p : X × Y => f p.1 p.2) (x, (f x).symm z))
    (hi : (fderiv ℝ (f x) ((f x).symm z)).IsInvertible) :
    ContDiffAt ℝ k (fun p : X × W => (f p.1).symm p.2) (x, z) := by
  let F : (X × W) × Y → W := fun p => f p.1.1 p.2 - p.1.2
  have hF : ContDiffAt ℝ k F ((x, z), (f x).symm z) :=
    (ccomp h (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨g, _, hg, he, _⟩ := implicit_zero hk hF
    (sub_eq_zero.mpr ((f x).apply_symm_apply z))
    (show (fderiv ℝ (fun y => f x y - z) ((f x).symm z)).IsInvertible from by
      rwa [fderiv_sub_const])
  exact hg.congr_of_eventuallyEq (he.mono fun p hp =>
    (f p.1).symm_apply_eq.mpr (sub_eq_zero.mp hp).symm)

end

/-! ## Families of charts -/

namespace Family

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {g h : P → M Z}

lemma chart_base (hg : Family p g) : IsChart (canon Z) (canon Z) (g p) 1 :=
  hg.chart.self_of_nhds

lemma refl : Family p (fun _ => Equiv.refl (Z × Z)) :=
  ⟨Eventually.of_forall fun _ => IsChart.refl _, fun _ => contDiffAt_snd⟩

lemma trans (hg : Family p g) (hh : Family p h) :
    Family p (fun x => (g x).trans (h x)) :=
  ⟨(hg.chart.and hh.chart).mono (fun _ hx => hx.1.trans_one hx.2),
    fun z => ccomp (hh.smooth (g p z)) (contDiffAt_fst.prodMk (hg.smooth z))⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z]

lemma symm (hg : Family p g) : Family p (fun x => (g x).symm) :=
  letI := FiniteDimensional.complete ℝ P
  letI := FiniteDimensional.complete ℝ Z
  let h := isSymp_canon Z
  ⟨hg.chart.mono (fun _ hx => hx.symm_one h),
    fun _ => contDiffAt_inverse (by simp) g (hg.smooth _) (hg.chart_base.isInvertible h _)⟩

lemma either (hg : Family p g) (b : Bool) :
    Family p (fun x => either b (g x)) := by
  cases b
  · exact hg
  · exact hg.symm

end Family

section Iterate

def iter {X : Type} (g : X ≃ X) (n : ℕ) : X ≃ X where
  toFun := g^[n]
  invFun := g.symm^[n]
  left_inv := g.left_inv.iterate n
  right_inv := g.symm.left_inv.iterate n

lemma iter_succ {X : Type} (g : X ≃ X) (n : ℕ) :
    iter g (n + 1) = g.trans (iter g n) :=
  Equiv.ext fun _ => rfl

lemma isChart_iter {g : M Z} (hg : IsChart (canon Z) (canon Z) g 1) (n : ℕ) :
    IsChart (canon Z) (canon Z) (iter g n) 1 := by
  induction n with
  | zero => exact IsChart.refl _
  | succ n ih =>
    rw [iter_succ]
    exact hg.trans_one ih

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {g : P → M Z}

lemma Family.iter (hg : Family p g) (n : ℕ) :
    Family p (fun x => iter (g x) n) := by
  induction n with
  | zero => exact refl
  | succ n ih =>
    simp only [iter_succ]
    exact hg.trans ih

end Iterate

/-! ## First variations

Here we use a small set of operations on first variations, with `dv` as
a wrapper for speed/readability. (See also `OAI.MathematicalPhysics.NewtonianGravity.Dx` for similar operations
without that wrapper.)
-/

section

variable {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Derivative applied to a vector. -/
def dv (f : X → Y) (x u : X) : Y := fderiv ℝ f x u

/-- A first variation of the map. -/
structure Vary (f : X → Y) (x u : X) (v : Y) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : dv f x u = v

namespace Vary

variable {f : X → Y} {x u : X} {v : Y}

lemma of_diff (h : DifferentiableAt ℝ f x) (u : X) :
    Vary f x u (dv f x u) :=
  ⟨h, rfl⟩

lemma of_has {L : X →L[ℝ] Y} (h : HasFDerivAt f L x) (u : X) :
    Vary f x u (L u) :=
  ⟨h.differentiableAt, congrArg (fun Q => Q u) h.fderiv⟩

lemma const (x u : X) (y : Y) : Vary (fun _ => y) x u 0 :=
  of_has (hasFDerivAt_const ..) u

lemma id (x u : X) : Vary (fun t => t) x u u := of_has (hasFDerivAt_id x) u

lemma prod {g : X → W} {w : W} (hf : Vary f x u v) (hg : Vary g x u w) :
    Vary (fun t => (f t, g t)) x u (v, w) := by
  rw [← hf.eq, ← hg.eq]
  exact of_has (hf.diff.hasFDerivAt.prodMk hg.diff.hasFDerivAt) u

lemma fst {g : X → Y × W} {z : Y × W} (h : Vary g x u z) :
    Vary (fun t => (g t).1) x u z.1 := by
  rw [← h.eq]
  exact of_has h.diff.hasFDerivAt.fst u

lemma snd {g : X → Y × W} {z : Y × W} (h : Vary g x u z) :
    Vary (fun t => (g t).2) x u z.2 := by
  rw [← h.eq]
  exact of_has h.diff.hasFDerivAt.snd u

lemma post {g : Y → W} (hf : Vary f x u v) (hg : DifferentiableAt ℝ g (f x)) :
    Vary (fun t => g (f t)) x u (dv g (f x) v) := by
  rw [← hf.eq]
  exact of_has (hg.hasFDerivAt.comp x hf.diff.hasFDerivAt) u

lemma match_of_eq {g : X → Y} {w : Y}
    (hf : Vary f x u v) (hg : Vary g x u w)
    (he : f =ᶠ[𝓝 x] g) : v = w :=
  hf.eq.symm.trans ((congrArg (fun Q : X →L[ℝ] Y => Q u) he.fderiv_eq).trans hg.eq)

lemma chain {g : Y → W} {h : X → W} {w : W}
    (hf : Vary f x u v) (hh : Vary h x u w)
    (hg : DifferentiableAt ℝ g (f x)) (he : ∀ᶠ z in 𝓝 x, g (f z) = h z) :
    dv g (f x) v = w :=
  (hf.post hg).match_of_eq hh he

end Vary

end

/-! ## Generating sections -/

/-- Left diagonal block of the derivative of a generating section. -/
def leftD (g : Z × Z → Z × Z) (x : Z × Z) : Op Z :=
  fderiv ℝ (fun t => (g (t, x.2)).1) x.1

/-- Right diagonal block of the derivative of a generating section. -/
def rightD (g : Z × Z → Z × Z) (x : Z × Z) : Op Z :=
  fderiv ℝ (fun t => (g (x.1, t)).2) x.2

/-- Lower left block of that derivative (upper right is `cross`). -/
def lowerD (g : Z × Z → Z × Z) (x : Z × Z) : Op Z :=
  fderiv ℝ (fun t => (g (t, x.2)).2) x.1

namespace Generates

variable {f g : Z × Z → Z × Z} {x : Z × Z}

lemma spans (h : Generates f g x) : Spans f x (g x) := h.germ.self_of_nhds

lemma tangent (h : Generates f g x) (u : Z × Z) :
    dv f (x.1, (g x).1) (u.1, (dv g x u).1) = (u.2, (dv g x u).2) :=
  let i := Vary.id x u
  let v := Vary.of_diff (h.smooth.differentiableAt (by simp)) u
  (i.fst.prod v.fst).chain (i.snd.prod v.snd) (h.differentiable _) h.germ

end Generates

lemma dv_left {g : Z × Z → Z × Z} {x : Z × Z}
    (hg : DifferentiableAt ℝ g x) (u : Z) :
    dv g x (u, 0) = (leftD g x u, lowerD g x u) :=
  let v := ((Vary.id x.1 u).prod (Vary.const _ _ x.2)).post hg
  Prod.ext v.fst.eq.symm v.snd.eq.symm

lemma dv_right {g : Z × Z → Z × Z} {x : Z × Z}
    (hg : DifferentiableAt ℝ g x) (u : Z) :
    dv g x (0, u) = (cross g x u, rightD g x u) :=
  let v := ((Vary.const _ _ x.1).prod (Vary.id x.2 u)).post hg
  Prod.ext v.fst.eq.symm v.snd.eq.symm

namespace Generates

variable {f g : Z × Z → Z × Z} {x : Z × Z}

lemma diff (h : Generates f g x) : DifferentiableAt ℝ g x :=
  h.smooth.differentiableAt (by simp)

lemma left_tangent (h : Generates f g x) (u : Z) :
    dv f (x.1, (g x).1) (u, leftD g x u) = (0, lowerD g x u) := by
  simpa only [dv_left h.diff] using h.tangent (u, 0)

lemma right_tangent (h : Generates f g x) (u : Z) :
    dv f (x.1, (g x).1) (0, cross g x u) = (u, rightD g x u) := by
  simpa only [dv_right h.diff] using h.tangent (0, u)

/-- Pair an arbitrary variation with a left and a right variation.
In particular, in a variation the two momentum increments are
determined by the two position increments. -/
private lemma paired (h : Generates f g x) {a b c d : Z}
    (ht : dv f (x.1, (g x).1) (a, b) = (c, d)) (y : Z) :
    ⟪y, b⟫ = ⟪a, leftD g x y⟫ - ⟪c, lowerD g x y⟫ ∧
    ⟪y, d⟫ = ⟪c, rightD g x y⟫ - ⟪a, cross g x y⟫ := by
  have aux {v w : Z × Z} (h' : dv f (x.1, (g x).1) v = w) :
      ⟪v.1, b⟫ - ⟪a, v.2⟫ = ⟪w.1, d⟫ - ⟪c, w.2⟫ := by
    have : canon Z v (a, b) = canon Z w (c, d) :=
      (h.preserves _ v (a, b)).symm.trans (congrArg₂ (fun s t => canon Z s t) h' ht)
    simpa only [canon_apply] using this
  have id {A B C : ℝ} (h : A - B = 0 - C) : A = B - C :=
    (sub_eq_iff_eq_add.mp h).trans (by rw [zero_sub, add_comm, sub_eq_add_neg])
  constructor
  · apply id
    simpa only [inner_zero_left] using aux (h.left_tangent y)
  · apply id
    simpa only [inner_zero_left] using (aux (h.right_tangent y)).symm

section
variable [CompleteSpace Z]

lemma left (h : Generates f g x) : adj (leftD g x) = leftD g x := by
  refine adj_eq_self.mpr fun u v => ?_
  rw [real_inner_comm, (h.paired (h.left_tangent u) v).1, inner_zero_left, sub_zero]

lemma right (h : Generates f g x) : adj (rightD g x) = rightD g x := by
  refine adj_eq_self.mpr fun u v => ?_
  rw [real_inner_comm, (h.paired (h.right_tangent u) v).2, inner_zero_left, sub_zero]

lemma mixed (h : Generates f g x) : lowerD g x = -adj (cross g x) := by
  refine neg_eq_iff_eq_neg.mp (adj_eq.mpr ?_).symm
  intro u v
  rw [neg_apply, inner_neg_left, real_inner_comm,
    (h.paired (h.left_tangent u) v).2, inner_zero_left, zero_sub, neg_neg]

end

lemma unique (h : Generates f g x) {a b b' c d d' : Z}
    (ht : dv f (x.1, (g x).1) (a, b) = (c, d))
    (ht' : dv f (x.1, (g x).1) (a, b') = (c, d')) :
    b = b' ∧ d = d' :=
  ⟨ext_inner_left ℝ fun y => (h.paired ht y).1.trans (h.paired ht' y).1.symm,
   ext_inner_left ℝ fun y => (h.paired ht y).2.trans (h.paired ht' y).2.symm⟩

lemma cross_invertible [FiniteDimensional ℝ Z] (h : Generates f g x) :
    (cross g x).IsInvertible := by
  refine isInvertible_of_injective ?_ rfl
  intro a b he
  have ht := h.right_tangent a
  rw [he, h.right_tangent b] at ht
  exact congrArg Prod.fst ht.symm

variable (h : Generates f g x) (P : Z → Z) (h0 : P 0 = 0)
  (hc : Function.Commute (dv f (x.1, (g x).1)) (Prod.map P P))
include h h0 hc

lemma left_comm (u : Z) : leftD g x (P u) = P (leftD g x u) := by
  have ha := hc (u, leftD g x u)
  rw [h.left_tangent, Prod.map_apply, Prod.map_apply, h0] at ha
  exact (h.unique (h.left_tangent _) ha).1

lemma right_comm (u : Z) : rightD g x (P u) = P (rightD g x u) := by
  have ha := hc (0, cross g x u)
  rw [h.right_tangent, Prod.map_apply, Prod.map_apply, h0] at ha
  exact (h.unique (h.right_tangent _) ha).2

end Generates

/-- Split behavior of a map descends to commutation of its derivative. -/
lemma comm_dv_of_zip {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Op X) {f : X → X} {x : X} (hf : DifferentiableAt ℝ f x)
    (he : ∀ u v, f (v + P (u - v)) = f v + P (f u - f v)) :
    Function.Commute (dv f x) P := by
  have h {g : X → X} {L : Op X} (hg : HasFDerivAt g L x) :
      HasFDerivAt (fun y => g x + P (g y - g x)) (P.comp L) x :=
    (P.hasFDerivAt.comp x (hg.sub_const _)).const_add _
  intro u
  have hi := Vary.of_has (h (hasFDerivAt_id x)) u
  have heq : id x + P (id x - id x) = x := by rw [sub_self, map_zero, add_zero]; rfl
  have t := hi.chain (Vary.of_has (h hf.hasFDerivAt) u)
    (show DifferentiableAt ℝ f _ from by rwa [heq])
    (Eventually.of_forall fun y => he y x)
  rw [heq] at t
  exact t

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit

/-! ## Auxiliary convergence lemma for powers -/

namespace OAI.MathematicalPhysics.NewtonianGravity

open Filter
open scoped ContDiff Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

private lemma const_high {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : A) (y : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ (i + 1) (fun _ => y) x‖ = 0 := by
  rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
  exact norm_zero

private lemma id_high (x : A) (i : ℕ) :
    ‖iteratedFDeriv ℝ (i + 1 + 1) id x‖ = 0 := by
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (id : A → A) =
    fun _ => ContinuousLinearMap.id ℝ A from funext fun _ => fderiv_id,
    const_high]

private def pnorm (k n : ℕ) (x : A) : ℝ :=
  ‖iteratedFDeriv ℝ k (fun y => y ^ n) x‖

private lemma pnorm_step (k n : ℕ) (x : A) :
    pnorm (k + 1) (n + 1) x ≤ ((k + 1 : ℕ) : ℝ) * pnorm k n x + ‖x‖ * pnorm (k + 1) n x := by
  unfold pnorm
  rw [show (fun y : A => y ^ (n + 1)) = fun y => id y * y ^ n from funext fun y => pow_succ' y n]
  refine (norm_iteratedFDeriv_mul_le contDiff_id
    (show ContDiff ℝ ω (fun y : A => y ^ n) from contDiff_id.pow _) x le_top).trans ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  -- Only terms 0 and 1 survive
  simp only [id_high, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Nat.choose_one_right, Nat.choose_zero_right,
    Nat.cast_one, norm_iteratedFDeriv_zero, id_eq, one_mul, Nat.sub_zero]
  rw [norm_iteratedFDeriv_one, fderiv_id]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg _) ContinuousLinearMap.norm_id_le)
      (norm_nonneg _))
    le_rfl

private lemma pnorm_bound {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : A), ‖x‖ ≤ r → ∀ n, pnorm k n x ≤ C * s ^ n := by
  have hs := hr.trans hrs.le
  induction k with
  | zero =>
    refine ⟨‖(1 : A)‖, norm_nonneg _, fun x hx n => ?_⟩
    rw [pnorm, norm_iteratedFDeriv_zero]
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, ← mul_assoc]
      exact (norm_mul_le ..).trans
        (mul_le_mul ih (hx.trans hrs.le) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (pow_nonneg hs _)))
  | succ k ih =>
    obtain ⟨C, hC, hn⟩ := ih
    let a := ((k + 1 : ℕ) : ℝ)
    have ha : 0 ≤ a := Nat.cast_nonneg _
    let D := (a * C) / (s - r)
    have hp := sub_pos.mpr hrs
    have hD : 0 ≤ D := div_nonneg (mul_nonneg ha hC) hp.le
    refine ⟨D, hD, fun x hx n => ?_⟩
    induction n with
    | zero =>
      rw [pnorm, show (fun y : A => y ^ 0) = fun _ => 1 from funext fun _ => pow_zero _,
        const_high, pow_zero, mul_one]
      exact hD
    | succ n ih =>
      calc
        _ ≤ a * pnorm k n x + ‖x‖ * pnorm (k + 1) n x := pnorm_step ..
        _ ≤ a * (C * s ^ n) + r * (D * s ^ n) :=
          add_le_add (mul_le_mul_of_nonneg_left (hn x hx n) ha)
            (mul_le_mul hx ih (norm_nonneg _) hr)
        _ = _ := by
          have : a * C = D * (s - r) := (div_mul_cancel₀ _ hp.ne').symm
          rw [← mul_assoc, this, pow_succ]
          ring

/-- Powers tend smoothly to zero near any point of norm less than one.
Used in transmission for normalized contracting powers. -/
lemma cconv_pow_zero (x : A) (hx : ‖x‖ < 1) :
    CConv ω atTop x (fun (n : ℕ) y => y ^ n) (fun _ => 0) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hx
  obtain ⟨s, hrs, hs⟩ := exists_between hr'
  have hr0 := (norm_nonneg _).trans hr.le
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (hr0.trans hrs.le) hs
  refine ⟨{y | ‖y‖ < r}, (isOpen_lt continuous_norm continuous_const).mem_nhds hr,
    fun y _ => contDiffAt_const, Eventually.of_forall fun n y _ => (contDiff_id.pow n).contDiffAt,
    fun k _ ε hε => ?_⟩
  have h : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (k + 1), ∀ y : A, ‖y‖ < r → pnorm j n y ≤ ε := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨C, _, hb⟩ := pnorm_bound (A := A) hr0 hrs j
    have hc : Tendsto (fun n : ℕ => C * s ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul C
    exact (hc.eventually_lt_const hε).mono fun n hn y hy => (hb y hy.le n).trans hn.le
  refine h.mono fun n hn y hy => ?_
  change CBound k ((fun t => t ^ n) - 0) y ε
  rw [sub_zero]
  exact ⟨(contDiff_id.pow n).contDiffAt, fun j hj => hn ⟨j, Nat.lt_succ_iff.mpr hj⟩ y hy⟩

end OAI.MathematicalPhysics.NewtonianGravity
