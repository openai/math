module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Lattice
public import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open ContinuousLinearMap renaming map_add → clm_add, map_sub → clm_sub, map_zero → clm_zero,
  map_neg → clm_neg, map_smul → clm_smul

open Metric

/-! ## Newton estimate -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma invertible {f : E →L[ℝ] E} (hf : Function.Bijective f) : f.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective f
    (LinearMap.ker_eq_bot.mpr hf.injective) (LinearMap.range_eq_top.mpr hf.surjective),
    rfl⟩

/-- Frozen Newton validation on a closed ball of radius `r`.
Here `M` bounds the norm of the frozen inverse; the contraction
constant is `M * k * r`. -/
theorem frozen {f : E → E} (diff : Differentiable ℝ f) (x : E) {M r k : ℝ}
    (bij : Function.Bijective (fderiv ℝ f x))
    (lb : ∀ v, ‖v‖ ≤ M * ‖fderiv ℝ f x v‖)
    (lip : ∀ y, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ k * ‖x - y‖)
    (hM : 0 ≤ M) (hk : 0 ≤ k)
    (hzero : M * ‖f x‖ ≤ r/2) (hq : M * k * r ≤ 1/2) :
    ∃ y, dist y x ≤ 2 * M * ‖f x‖ ∧ f y = 0 ∧ (fderiv ℝ f y).IsInvertible ∧
      ∀ z, dist z x ≤ r → f z = 0 → z = y := by
  obtain ⟨D, hD⟩ := invertible bij
  let g (y : E) := y - D.symm (f y)
  let dg (y : E) : E →L[ℝ] E := 1 - D.symm.toContinuousLinearMap.comp (fderiv ℝ f y)
  have d (y : E) : HasFDerivAt g (dg y) y :=
    ((hasFDerivAt_id y).sub (D.symm.hasFDerivAt.comp y (diff y).hasFDerivAt) : _)
  rw [← hD] at lb
  change ∀ v, ‖v‖ ≤ M * ‖D v‖ at lb
  have hr : 0 ≤ r := by est [hzero, hM]
  let q : NNReal := ⟨M*k*r, by est [hM, hk, hr]⟩
  have hq' : (q : ℝ) ≤ 1/2 := hq
  have small (y) (hy : y ∈ closedBall x r) : ‖dg y‖ ≤ (q : ℝ) := by
    have k' := (lip y).trans (mul_le_mul_of_nonneg_left
      (show ‖x-y‖ ≤ r by rw [← dist_eq_norm, dist_comm]; exact hy) hk)
    refine ContinuousLinearMap.opNorm_le_bound _ q.coe_nonneg fun v => (lb _).trans ?_
    have e : D (dg y v) = (fderiv ℝ f x - fderiv ℝ f y) v := by
      change D (v - D.symm _) = _
      rw [map_sub, D.apply_symm_apply, ← hD]; rfl
    rw [e]
    change _ ≤ M * k * r * ‖v‖
    est [k', hM, (fderiv ℝ f x - fderiv ℝ f y).le_opNorm v]
  have glip : LipschitzOnWith q g (closedBall x r) :=
    (convex_closedBall x r).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y _ => (d y).differentiableAt)
      (fun y hy => by rw [(d y).fderiv]; exact small y hy)
  have err : dist (g x) x ≤ M * ‖f x‖ := by
    rw [dist_comm, dist_eq_norm, sub_sub_cancel]
    apply (lb _).trans
    rw [D.apply_symm_apply]
  have hx := mem_closedBall_self (x := x) hr
  have move (y) (hy : y ∈ closedBall x r) :
      dist (g y) x ≤ dist y x / 2 + M * ‖f x‖ := by
    apply (dist_triangle _ (g x) _).trans
    est [glip.dist_le_mul y hy x hx, hq', err]
  have maps : MapsTo g (closedBall x r) (closedBall x r) := by
    intro y hy
    exact (move y hy).trans (by est [mem_closedBall.mp hy, hzero])
  have lt : (q : ℝ) < 1 := by est [hq']
  obtain ⟨y, hy, fixy, -⟩ := ContractingWith.exists_fixedPoint' (K := q)
    isClosed_closedBall.isComplete maps ⟨lt, fun z w => glip z.2 w.2⟩ hx (edist_ne_top _ _)
  change g y = y at fixy
  have fix (z) : g z = z ↔ f z = 0 := by
    simp [g]
  refine ⟨y, ?_, (fix y).mp fixy, ?_, ?_⟩
  · have := move y hy
    rw [fixy] at this
    est [this]
  · have h := isUnit_one_sub_of_norm_lt_one ((small y hy).trans_lt lt)
    rw [show dg y = 1 - _ from rfl, sub_sub_cancel] at h
    exact invertible ((D.symm.bijective.of_comp_iff' _).mp
      (ContinuousLinearMap.isUnit_iff_bijective.mp h))
  · intro z hz h
    have := glip.dist_le_mul z hz y hy
    rw [(fix z).mpr h, fixy] at this
    exact dist_eq_zero.mp (by est [this, lt])

end

/-! ## Augmented system -/

abbrev Aug := L × L × ℝ

/-- Augmented system; `a = m⁻¹`. Its derivative at a point
`(u, e, b)`, applied to a triple `(z, w, β)`, is displayed in `jac_apply`. -/
def system (a : ℝ) (z : Aug) : Aug :=
  (H a z.2.2 z.1, A a z.2.2 z.1 z.2.1, ev 0 z.2.1 - 1)

lemma system_zero (a : ℝ) (z : Aug) :
    system a z = 0 ↔ H a z.2.2 z.1 = 0 ∧ A a z.2.2 z.1 z.2.1 = 0 ∧ ev 0 z.2.1 = 1 := by
  simp [system, Prod.ext_iff, sub_eq_zero]

def jac (a : ℝ) (z : Aug) : Aug →L[ℝ] Aug := fderiv ℝ (system a) z

lemma jac_apply (a : ℝ) (u e : L) (b : ℝ) (z w : L) (β : ℝ) :
    jac a (u, e, b) (z, w, β) =
      (β • T 1 u + A a b u z,
       β • T 1 e + B z e + A a b u w,
       ev 0 w) := by
  unfold jac system
  fd
  simp only [zero_smul, add_zero, add_apply, smul_apply]

lemma aug_le (x y : L) (b c : ℝ) :
    ‖(x, y, b)‖ ≤ c ↔ ‖x‖ ≤ c ∧ ‖y‖ ≤ c ∧ |b| ≤ c := by
  rw [Prod.norm_def, max_le_iff]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]

lemma aug_bounds (x y : L) (b : ℝ) :
    ‖x‖ ≤ ‖(x, y, b)‖ ∧ ‖y‖ ≤ ‖(x, y, b)‖ ∧ |b| ≤ ‖(x, y, b)‖ :=
  (aug_le ..).mp le_rfl

private lemma jac_est (f : Lop) (x y z w : L) (β d : ℝ)
    (hf : ‖f‖ ≤ 6 * d) (hx : ‖x‖ ≤ d) (hy : ‖y‖ ≤ d) :
    ‖(β • T 1 x + f z, β • T 1 y + B z y + f w, (0 : ℝ))‖ ≤ 12 * d * ‖(z, w, β)‖ := by
  obtain ⟨hz, hw, hb⟩ := aug_bounds z w β
  rw [aug_le]
  exact ⟨by est [hf, hx, hz, hb, norm_T x 1, f.le_opNorm z],
         by est [hf, hy, hz, hw, hb, norm_T y 1, norm_B_apply z y, f.le_opNorm w],
         by est [hx]⟩

lemma lip_jac (a : ℝ) (x y : Aug) : ‖jac a x - jac a y‖ ≤ 12 * ‖x - y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by est) ?_
  obtain ⟨u, e, b⟩ := x
  obtain ⟨v, f, c⟩ := y
  rintro ⟨z, w, β⟩
  obtain ⟨hu, he, hb⟩ := aug_bounds (u-v) (e-f) (b-c)
  rw [sub_apply, jac_apply, jac_apply, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self,
    add_sub_add_comm, add_sub_add_comm (_ + B z e), add_sub_add_comm _ (B z e)]
  rw [← smul_sub, ← smul_sub, ← clm_sub, ← clm_sub, ← clm_sub]
  have hf := (A_sub_le a b c u v).trans
    (show _ ≤ 6 * ‖(u-v, e-f, b-c)‖ by est [hu, hb])
  exact (jac_est _ _ _ z w β _ hf hu he : _)

/-! ### Invertibility at the seed -/

namespace FoldSeed

variable {u e : L} {b : ℝ} (h : FoldSeed u e b)
include h

lemma split : Split punct nearest 0.06 (A 8⁻¹ b u) := h.test.choose_spec.split

/-!
For the lower bound just pair with `e` and use that

* `A` is symmetric, `Ae` is tiny;
* the compression to the punctured lattice is invertible.

Indeed, pairing the first row controls `β`, then compression controls
`z` up to a multiple of `e`. Pairing the second row controls that
multiple (via `⟪e, B e e⟫`), then compression and the last row control `w`.
`Y` is the data size plus a tiny multiple of the input size (to absorb
errors from `Ae`).
-/

private lemma off (z : L) (Y : ℝ) (hz : ‖A 8⁻¹ b u e‖ * ‖z‖ ≤ 0.01 * Y) :
    0.06 * ‖z - ev 0 z • e‖ ≤ ‖A 8⁻¹ b u z‖ + 0.01 * Y := by
  have s : Supported punct (z - ev 0 z • e) :=
    supported_punct.mpr (by rw [clm_sub, clm_smul, h.e0, smul_eq_mul, mul_one, sub_self])
  apply (h.split.lower s).trans
  rw [clm_sub, clm_smul]
  est [hz, abs_le_norm z 0]

private lemma first_eq (z : L) (β Y : ℝ)
    (hz : ‖A 8⁻¹ b u e‖ * ‖z‖ ≤ 0.01 * Y)
    (hf : ‖β • T 1 u + A 8⁻¹ b u z‖ ≤ Y) :
    |β| ≤ Y ∧ ‖z - ev 0 z • e‖ ≤ 90 * Y := by
  have hb : |β| ≤ Y := by
    have p : |⟪e, β • T 1 u + A 8⁻¹ b u z⟫| ≤ 1.1 * Y := by est [h.norm_e, hf]
    rw [inner_add_right, real_inner_smul_right, ← A_inner] at p
    est [hz, p, h.pair1.1]
  exact ⟨hb, by est [hf, hb, h.off z Y hz, norm_T u 1, h.norm_u]⟩

private lemma second_eq (z w : L) (β Y : ℝ)
    (hw : ‖A 8⁻¹ b u e‖ * ‖w‖ ≤ 0.01 * Y)
    (hg : ‖β • T 1 e + B z e + A 8⁻¹ b u w‖ ≤ Y)
    (hb : |β| ≤ Y) (hz : ‖z - ev 0 z • e‖ ≤ 90 * Y)
    (h0 : |ev 0 w| ≤ Y) :
    ‖z‖ ≤ 420 * Y ∧ ‖w‖ ≤ 34000 * Y := by
  have te : ‖β • T 1 e‖ ≤ 2.2 * Y := by est [hb, norm_T e 1, h.norm_e]
  have p : |⟪e, B z e⟫| ≤ 4 * Y := by
    have k : |⟪e, β • T 1 e + B z e + A 8⁻¹ b u w⟫| ≤ 1.1 * Y := by est [hg, h.norm_e]
    rw [inner_add_right, inner_add_right, ← A_inner] at k
    est [k, hw, te, h.norm_e]
  have q : |⟪e, B e (z - ev 0 z • e)⟫| ≤ 440 * Y := by
    est [hz, h.norm_e, norm_B_apply e (z - ev 0 z • e)]
  rw [clm_sub, clm_smul, inner_sub_right, real_inner_smul_right, B_comm e z] at q
  have z0 : |ev 0 z| ≤ 300 * Y := by est [p, q, h.cube]
  have zn : ‖z‖ ≤ 420 * Y := by est [z0, hz, h.norm_e]
  exact ⟨zn, by est [h.off w Y hw, hg, te, norm_B_apply z e, h.norm_e, zn, h0]⟩

lemma lower (x : Aug) : ‖x‖ ≤ 40000 * ‖jac 8⁻¹ (u, e, b) x‖ := by
  obtain ⟨z, w, β⟩ := x
  let Y := ‖jac 8⁻¹ (u, e, b) (z, w, β)‖ + 1e-9 * ‖(z, w, β)‖
  have err (v : L) (hv : ‖v‖ ≤ ‖(z, w, β)‖) :
      ‖A 8⁻¹ b u e‖ * ‖v‖ ≤ 0.01 * Y := by
    unfold Y
    est [h.residual', hv]
  have small : ‖jac 8⁻¹ (u, e, b) (z, w, β)‖ ≤ Y := by unfold Y; est
  rw [jac_apply, aug_le] at small
  obtain ⟨hz, hw, -⟩ := aug_bounds z w β
  obtain ⟨hb, hz⟩ := h.first_eq z β Y (err z hz) small.1
  obtain ⟨hz, hw⟩ := h.second_eq z w β Y (err w hw) small.2.1 hb hz small.2.2
  have n : ‖(z, w, β)‖ ≤ 34000 * Y := (aug_le ..).mpr ⟨by est [hz], hw, by est [hb]⟩
  unfold Y at n
  est [n]

omit h in
/-- Exterior elimination: if we can solve prescribing core values and allowing a residual
on the core, injectivity suffices for surjectivity. -/
private lemma eliminate {X K : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    (f : X →ₗ[ℝ] X) (p : X →ₗ[ℝ] K) (i : K →ₗ[ℝ] X)
    (hf : Function.Injective f)
    (hs : ∀ y a, ∃ x b, p x = a ∧ f x = y + i b) :
    Function.Bijective f := by
  obtain ⟨t, ht⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have left (x) : t (f x) = x := LinearMap.congr_fun ht x
  have inj : Function.Injective (p ∘ₗ t ∘ₗ i) := by
    apply LinearMap.injective_iff_surjective.mpr
    intro a
    obtain ⟨x, b, hx, e⟩ := hs 0 a
    rw [zero_add] at e
    exact ⟨b, show p (t (i b)) = a by rw [← e, left, hx]⟩
  refine ⟨hf, fun y => ?_⟩
  obtain ⟨x, b, hx, e⟩ := hs y (p (t y))
  rw [← left x, e, map_add, map_add, add_eq_left] at hx
  have : b = 0 := inj (by rw [map_zero]; exact hx)
  exact ⟨x, by rw [e, this, map_zero, add_zero]⟩

private lemma solve (v f : L) (x : ℝ) :
    ∃ (z : L) (c : ℝ), ev 0 z = x ∧ v + A 8⁻¹ b u z = f + c • pt 0 := by
  obtain ⟨t, hs, he⟩ := h.split.solve (by est) (by est) (f - v - A 8⁻¹ b u (x • e))
  let z := t + x • e
  let r := v + A 8⁻¹ b u z - f
  refine ⟨z, ev 0 r, ?_, ?_⟩
  · rw [clm_add, clm_smul, supported_punct.mp hs, zero_add, h.e0, smul_eq_mul, mul_one]
  · have k : mask punct r = 0 := by
      rw [clm_sub, clm_add, clm_add, clm_add, he, clm_sub, clm_sub, sub_add_cancel,
        add_sub_cancel, sub_self]
    rw [← mask_center, mask_compl, k, sub_zero, add_sub_cancel]

lemma bijective : Function.Bijective (jac 8⁻¹ (u, e, b)) := by
  let p : Aug →ₗ[ℝ] ℝ × ℝ × ℝ :=
    (ev 0).toLinearMap.prodMap ((ev 0).toLinearMap.prodMap LinearMap.id)
  let d : ℝ →ₗ[ℝ] L := LinearMap.id.smulRight (pt 0)
  refine eliminate (jac 8⁻¹ (u, e, b)).toLinearMap p
    (d.prodMap (d.prodMap LinearMap.id)) ?_ ?_
  · exact (ContinuousLinearMap.antilipschitz_of_bound _ (K := ⟨40000, by est⟩) h.lower).injective
  · rintro ⟨f, g, r⟩ ⟨x, y, β⟩
    obtain ⟨z, c, hz, hf⟩ := h.solve (β • T 1 u) f x
    obtain ⟨w, j, hw, hg⟩ := h.solve (β • T 1 e + B z e) g y
    refine ⟨(z, w, β), (c, j, y-r), Prod.ext hz (Prod.ext hw rfl), ?_⟩
    change jac _ _ _ = (f + c • pt 0, g + j • pt 0, r + (y-r))
    rw [jac_apply, hf, hg, hw, add_sub_cancel]

end FoldSeed

def reflectAug (z : Aug) : Aug := (reflect z.1, reflect z.2.1, z.2.2)

lemma dist_reflectAug (z y : Aug) : dist (reflectAug z) (reflectAug y) = dist z y := by
  rcases z with ⟨u, e, b⟩
  rcases y with ⟨v, f, c⟩
  simp only [reflectAug, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
    ← clm_sub, norm_reflect]

lemma reflect_zero {a : ℝ} {z : Aug} (h : system a z = 0) : system a (reflectAug z) = 0 := by
  obtain ⟨hz, he, h0⟩ := (system_zero ..).mp h
  simpa only [system_zero, reflectAug, ← reflect_H, ← reflect_A, hz, he, clm_zero,
    ev_reflect, neg_zero, true_and] using h0

/-- `z` is the certified zero near the seed `w`. -/
structure Validated (w z : Aug) : Prop where
  near : dist z w ≤ 8e-17
  zero : system 8⁻¹ z = 0
  invertible : (jac 8⁻¹ z).IsInvertible
  reflect : reflectAug z = z
  unique : ∀ y, dist y w ≤ 2e-15 → system 8⁻¹ y = 0 → y = z

namespace FoldSeed
variable {u e : L} {b : ℝ} (h : FoldSeed u e b)
include h

theorem validate : ∃ z, Validated (u, e, b) z := by
  have err : ‖system 8⁻¹ (u, e, b)‖ ≤ 1e-21 :=
    (aug_le ..).mpr ⟨h.residual, h.residual', by rw [h.e0]; est⟩
  have diff : Differentiable ℝ (system 8⁻¹) := by unfold system; cd
  obtain ⟨z, d, hz, i, uniq⟩ := frozen (r := 2e-15) diff _
    h.bijective h.lower (lip_jac _ _) (by est) (by est) (by est [err]) (by est)
  have dz : dist z (u, e, b) ≤ 8e-17 := by est [err, d]
  refine ⟨z, dz, hz, i, uniq _ ?_ (reflect_zero hz), uniq⟩
  have R0 : reflectAug (u, e, b) = (u, e, b) := Prod.ext h.symm.1 (Prod.ext h.symm.2 rfl)
  rw [← R0, dist_reflectAug]
  est [dz]

end FoldSeed

/-! ## Estimates on the continued branch -/

/-- Data and inequalities at a solution of the augmented system.
In particular, `e` is a normalized kernel vector and we have the
nondegeneracy pairings. -/
structure FoldPoint (m b : ℝ) (u e : L) : Prop where
  params : Soft.Params m b
  pos : 0 < m
  close : |b - b0| ≤ 2e-14
  zero : H m⁻¹ b u = 0
  kernel : A m⁻¹ b u e = 0
  e0 : ev 0 e = 1
  reflect_u : reflect u = u
  reflect_e : reflect e = e
  u0 : 0 < ev 0 u
  pair1 : ⟪e, T 1 u⟫ ∈ Ioo 1.928 1.930
  pair2 : ⟪e, T 2 u⟫ ∈ Ioo 0.234 0.235
  cube : ⟪e, B e e⟫ < 0
  split : Split punct nearest 0.05 (A m⁻¹ b u)

/-- An analytic arc `z m = (u(m), e(m), b(m))` through fold points. -/
structure FoldArc (z : ℝ → Aug) : Prop where
  smooth : ContDiffAt ℝ ω z 8
  points : ∀ᶠ m in 𝓝 8, FoldPoint m (z m).2.2 (z m).1 (z m).2.1

namespace FoldSeed

variable {u e : L} {b : ℝ} (h : FoldSeed u e b)
include h

private lemma cube_neg {f : L} (hf : ‖f - e‖ ≤ 1e-14) : ⟪f, B f f⟫ < 0 := by
  have diff : ‖B f f - B e e‖ ≤ 1e-10 := by
    rw [← sub_add_sub_cancel (B f f) (B f e), ← clm_sub, ← sub_apply, ← clm_sub]
    est [hf, h.norm_e, norm_B_apply f (f-e), norm_B_apply (f-e) e]
  have k : ⟪f, B f f - B e e⟫ + ⟪f-e, B e e⟫ ≤ 1 := by
    est [hf, diff, h.norm_e, norm_B_apply e e]
  rw [inner_sub_right, inner_sub_left] at k
  est [k, h.cube]

lemma point {m : ℝ} {z : Aug}
    (hm : |m - 8| < 0.001) (hz : system m⁻¹ z = 0) (r : reflectAug z = z)
    (d : dist z (u, e, b) ≤ 1e-14) :
    FoldPoint m z.2.2 z.1 z.2.1 := by
  obtain ⟨v, f, c⟩ := z
  rw [dist_eq_norm, Prod.mk_sub_mk, Prod.mk_sub_mk, aug_le] at d
  change FoldPoint m c v f
  obtain ⟨dv, df, dc⟩ := d
  have close : |c - b0| ≤ 2e-14 := by est [dc, h.b_err]
  have pair (i : ℤ) : |⟪f, T i v⟫ - ⟪e, T i u⟫| ≤ 1e-5 := by
    rw [← sub_add_sub_cancel _ ⟪f, T i u⟫, ← inner_sub_right, ← inner_sub_left, ← clm_sub]
    est [dv, df, h.norm_u, h.norm_e, norm_T (v-u) i, norm_T u i]
  obtain ⟨zero, kernel, e0⟩ := (system_zero ..).mp hz
  refine ⟨⟨hm, by unfold b0 at close; est [close]⟩, by est [hm], close, zero, kernel, e0,
      congrArg Prod.fst r, congrArg (fun z => z.2.1) r, ?_,
      ⟨by est [pair 1, h.pair1.1], by est [pair 1, h.pair1.2]⟩,
      ⟨by est [pair 2, h.pair2.1], by est [pair 2, h.pair2.2]⟩,
      h.cube_neg df, h.split.perturb ?_⟩
  · have := abs_le_norm (v-u) 0
    rw [clm_sub] at this
    est [this, dv, h.u0.1]
  · have ma : |m⁻¹ - 8⁻¹| ≤ 0.001 := by est [hm]
    rw [← sub_add_sub_cancel _ (A 8⁻¹ c v)]
    have k : A m⁻¹ c v - A 8⁻¹ c v = (m⁻¹ - 8⁻¹) • T 2 := by
      simp only [A, P, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, sub_smul]
    rw [k]
    est [A_sub_le 8⁻¹ c b v u, dc, dv, ma, norm_T_op 2]

theorem continuation :
    ∃ z, FoldArc z ∧ Validated (u, e, b) (z 8) := by
  obtain ⟨y, hy⟩ := h.validate
  have c : ContDiffAt ℝ ω (fun p : ℝ × Aug => system p.1⁻¹ p.2) (8, y) := by
    unfold system
    cd; norm_num
  obtain ⟨z, rfl, sm, zero, un⟩ := exists_implicit c (by simp) hy.zero hy.invertible
  have tr : Tendsto (fun m => reflectAug (z m)) (𝓝 8) (𝓝 (z 8)) := by
    have iso := Isometry.of_dist_eq dist_reflectAug
    rw [← hy.reflect]
    exact (iso.continuous.continuousAt.tendsto.comp sm.continuousAt : _)
  have nd := (sm.continuousAt.dist continuousAt_const).eventually
    (gt_mem_nhds (show dist (z 8) (u, e, b) < 1e-14 by est [hy.near]))
  refine ⟨z, ⟨sm, ?_⟩, hy⟩
  filter_upwards [zero, nd, (tendsto_id.prodMk_nhds tr).eventually un,
    ball_mem_nhds (8 : ℝ) (show 0 < (0.001 : ℝ) by est)] with m hz hd hu hm
  exact h.point (by rwa [← Real.dist_eq]) hz ((hu.mp (reflect_zero hz)).symm) hd.le

end FoldSeed

/-! ### Derivative along the fold -/

theorem fold_derivative {m : ℝ} {z : ℝ → Aug} (cz : ContDiffAt ℝ ω z m)
    (hz : ∀ᶠ r in 𝓝 m, FoldPoint r (z r).2.2 (z r).1 (z r).2.1) :
    HasDerivAt (fun r => (z r).2.2)
      (⟪(z m).2.1, T 2 (z m).1⟫ / (m^2 * ⟪(z m).2.1, T 1 (z m).1⟫)) m := by
  have h : (fun r => H r⁻¹ (z r).2.2 (z r).1) =ᶠ[𝓝 m] (fun _ => 0) :=
    hz.mono fun _ hr => hr.zero
  have p := hz.self_of_nhds
  have d := AutoDiff.diffEq ℝ h 1
  fd [cz] at d
  have k := congrArg (inner ℝ (z m).2.1) d
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    ← A_inner, p.kernel, inner_zero_left, inner_zero_right] at k
  cd [cz]
  est [k, p.pos, p.pair1.1]
  exact p.pos.ne'

/-! ## Validation on the past -/

namespace PastSeed

variable {b : ℝ} {u d : L} (h : PastSeed u d) (hb : |b - b0| ≤ 2e-14)
include h hb

lemma split {x : L} (hx : dist x u ≤ 4e-11) : Split past ∅ 0.055 (A 8⁻¹ b x) := by
  apply h.test.choose_spec.split.perturb
  est [hb, hx, A_sub_le 8⁻¹ b b0 x u]

lemma residual_exact : ‖mask past (H 8⁻¹ b u)‖ ≤ 1e-13 := by
  have k : ‖u‖ ≤ 0.1 := by
    rw [← mask_add past u, h.boundary]
    est [h.norm_u, norm_pt 1]
  have j : ‖mask past (H 8⁻¹ b u) - mask past (H 8⁻¹ b0 u)‖ ≤ 1e-14 := by
    rw [← clm_sub, H_sub]
    apply (norm_mask ..).trans
    est [hb, k, norm_T u 1]
  est [j, h.residual]

lemma derivative_residual (x : L) : ‖mask past (A 8⁻¹ b x d)‖ ≤ 1e-13 + 8 * dist x u := by
  have k : ‖d‖ ≤ 2 := by
    rw [← mask_add past d, h.boundary']
    est [h.norm_d, norm_pt 1]
  have j : ‖mask past (A 8⁻¹ b x d) - mask past (A 8⁻¹ b0 u d)‖ ≤
      9e-14 + 8 * dist x u := by
    rw [← clm_sub, ← sub_apply]
    apply (norm_mask ..).trans
    apply (ContinuousLinearMap.le_opNorm ..).trans
    est [hb, k, A_sub_le 8⁻¹ b b0 x u]
  est [j, h.residual']

lemma validate {v : L} (hv : mask pastᶜ u = mask pastᶜ v) :
    ∃ x, dist x u < 4e-11 ∧ G past 8⁻¹ b v 0 x = 0 ∧
      (fderiv ℝ (G past 8⁻¹ b v 0) x).IsInvertible := by
  have est0 : ‖G past 8⁻¹ b v 0 u‖ ≤ 1e-13 := by
    rw [G_of_boundary hv, sub_zero]
    exact h.residual_exact hb
  have hs := h.split hb (show dist u u ≤ 4e-11 by rw [dist_self]; est)
  obtain ⟨x, hx, he, hi, -⟩ := frozen
    (f := G past 8⁻¹ b v 0) (M := 20) (r := 4e-11)
    (fun _ => (has_G ..).differentiableAt) u
    (by rw [fderiv_G _ hv]; exact hs.bijective (by est) (by est))
    (by rw [fderiv_G _ hv]; intro y; est [hs.lower_compress (by est) (by est) y])
    (lip_G _ _ _ _ _ u) (by est) (by est) (by est [est0]) (by est)
  exact ⟨x, by est [hx, est0], he, hi⟩

lemma derivative_err {x dx : L} (hx : dist x u ≤ 4e-11)
    (bound : mask pastᶜ dx = -pt 1) (zero : mask past (A 8⁻¹ b x dx) = 0) :
    dist dx d < 2e-7 := by
  have hs : Supported past (dx - d) := by
    rw [supported_iff, ← sub_eq_zero, ← neg_sub, ← mask_compl, clm_sub, bound, h.boundary',
      sub_self, neg_zero]
  have := (h.split hb hx).lower_mask hs
  rw [clm_sub, clm_sub, zero, zero_sub, norm_neg] at this
  est [this, hx, h.derivative_residual hb x]

end PastSeed

/-! ## Lattice windows and iteration -/

def scale (m : ℝ) : ℝ := -m/6

lemma step_eq {m : ℝ} (hm : m ≠ 0) (b l s x t r : ℝ) :
    Soft.step m b (scale m*l) (scale m*s) (scale m*x) (scale m*t) =
      scale m*r - m * scale m * hSite m⁻¹ b l s x t r := by
  unfold Soft.step Soft.F hSite scale
  est [mul_inv_cancel₀ hm]

def window (i : ℤ) : L →L[ℝ] Window ℝ :=
  ContinuousLinearMap.pi (Soft.four (ev i) (ev (i+1)) (ev (i+2)) (ev (i+3)))

lemma window_apply (i : ℤ) (u : L) :
    window i u = Soft.four (ev i u) (ev (i+1) u) (ev (i+2) u) (ev (i+3) u) :=
  funext <| Soft.all_four rfl rfl rfl rfl

/-- Phase space representative of a lattice window starting at index `i`. -/
def state (m b : ℝ) (u : L) (i : ℤ) : PC 2 :=
  (Soft.obs m b).symm (scale m • window i u)

variable {m b : ℝ} {u : L}

lemma state_step (hm : m ≠ 0) (i : ℤ) (h : ev (i+2) (H m⁻¹ b u) = 0) :
    Soft.T m b (state m b u i) = state m b u (i+1) := by
  apply (Soft.obs m b).injective
  rw [Soft.obs_T, state, state, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have e (j : ℤ) : i+1+j = i+(1+j) := add_assoc ..
  rw [window_apply, window_apply, e, e, e]
  refine funext <| Soft.all_four rfl rfl rfl ?_
  rw [ev_H, add_sub_cancel_right, show i+2-1=i+1 by omega,
    show i+2+1=i+3 by omega, show i+2+2=i+4 by omega] at h
  apply (step_eq hm b (ev i u) (ev (i+1) u) (ev (i+2) u) (ev (i+3) u) (ev (i+4) u)).trans
  rw [h, mul_zero, sub_zero]
  rfl

lemma cd_obs : ContDiff ℝ ω (fun w : ℝ × ℝ × PC 2 => Soft.obs w.1 w.2.1 w.2.2) :=
  Soft.contDiff_obs contDiff_fst contDiff_snd.fst contDiff_snd.snd

lemma cd_obs_symm : ContDiff ℝ ω
    (fun w : ℝ × ℝ × Window ℝ => (Soft.obs w.1 w.2.1).symm w.2.2) :=
  Soft.contDiff_obs_symm contDiff_fst contDiff_snd.fst contDiff_snd.snd

lemma cd_iter (n : ℕ) :
    ContDiff ℝ ω (fun w : ℝ × ℝ × PC 2 => (Soft.T w.1 w.2.1)^[n] w.2.2) := by
  induction n with
  | zero => exact contDiff_snd.snd
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact Soft.contDiff_T contDiff_fst contDiff_snd.fst ih

lemma cd_state (i : ℤ) :
    ContDiff ℝ ω (fun p : ℝ × ℝ × L => state p.1 p.2.1 p.2.2 i) := by
  unfold state scale
  cd [cd_obs_symm]

lemma state_tail {α : Type} {l : Filter α} {f g : α → ℝ} {x : α → L} {i : α → ℤ}
    (hf : Tendsto f l (𝓝 m)) (hg : Tendsto g l (𝓝 b)) (hx : Tendsto x l (𝓝 u))
    (hi : Tendsto i l cofinite) :
    Tendsto (fun a => state (f a) (g a) (x a) (i a)) l (𝓝 0) := by
  have t (j : ℤ) := ev_tendsto ((Equiv.addRight j).injective.tendsto_cofinite.comp hi) hx
  have w : Tendsto (fun a => window (i a) (x a)) l (𝓝 0) := by
    refine tendsto_pi_nhds.mpr ?_
    exact Soft.all_four (ev_tendsto hi hx) (t 1) (t 2) (t 3)
  have k := (hf.neg.div_const 6).smul w
  rw [smul_zero] at k
  have z : (Soft.obs m b).symm 0 = 0 := by
    apply (Soft.obs m b).injective
    rw [Equiv.apply_symm_apply]
    funext j
    rw [Soft.obs_iterate, show (Soft.T m b)^[j.val] 0 = 0 from
      Function.iterate_fixed (Soft.T_zero ..) _]
    rfl
  rw [← z]
  exact (cd_obs_symm.continuous.continuousAt.tendsto.comp
    (hf.prodMk_nhds (hg.prodMk_nhds k)) : _)

/-! ### The seven-step computation and the cone condition -/

lemma obs_one (b : ℝ) (x : Window ℝ) :
    Soft.obs 8 b (Soft.T 8 b ((Soft.obs 8 b).symm (scale 8 • x))) =
      scale 8 • advance b x := by
  rw [Soft.obs_T, Equiv.apply_symm_apply]
  refine funext <| Soft.all_four rfl rfl rfl ?_
  simp only [advance, Soft.four3, Pi.smul_apply, smul_eq_mul]
  rw [step_eq (by est) _ _ _ _ _ 0]
  est

lemma obs_iter (b : ℝ) (x : Window ℝ) (n : ℕ) :
    Soft.obs 8 b ((Soft.T 8 b)^[n] ((Soft.obs 8 b).symm (scale 8 • x))) =
      scale 8 • (advance b)^[n] x := by
  induction n generalizing x with
  | zero => exact Equiv.apply_symm_apply ..
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih,
      ← obs_one, Equiv.symm_apply_apply]

lemma d_advance {x : ℝ → Window ℝ} {d : Window ℝ} (hx : HasDerivAt x d 0) (b : ℝ) :
    HasDerivAt (fun t => advance b (x t)) (dadvance b (x 0) d) 0 := by
  have h := hasDerivAt_pi.mp hx
  refine hasDerivAt_pi.mpr <| Soft.all_four (h 1) (h 2) (h 3) ?_
  simp only [advance, dadvance, Soft.four3]
  unfold hSite aSite diagSite edgeSite
  cd [hx]
  rw [one_smul]
  est

lemma d_iter {x : ℝ → Window ℝ} {d : Window ℝ} (hx : HasDerivAt x d 0) (b : ℝ) (n : ℕ) :
    (advance b)^[n] (x 0) = ((advanceD b)^[n] (x 0, d)).1 ∧
    HasDerivAt (fun t => (advance b)^[n] (x t)) ((advanceD b)^[n] (x 0, d)).2 0 := by
  induction n generalizing x d with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih => exact (ih (d_advance hx b) : _)

lemma Escape.cone {z} (hz : Escape z) : Soft.Cone (scale 8 • z.1) (scale 8 • z.2) := by
  constructor
  · simp only [scale, Pi.smul_apply, smul_eq_mul]
    est [hz.value.2]
  · simp only [scale, Pi.smul_apply, smul_eq_mul]
    est [hz.velocity.2]
  · intro i hi
    simp only [scale, Pi.smul_apply, smul_eq_mul]
    est [hz.value.2, hz.before i hi]
  · intro i hi
    simp only [scale, Pi.smul_apply, smul_eq_mul]
    est [hz.velocity.2, hz.before i hi]

lemma PastSeed.escape {d : L} (h : PastSeed u d) (hb : |b - b0| ≤ 2e-14)
    {x dx : L} (hx : dist x u ≤ 4e-11) (hd : dist dx d ≤ 2e-7)
    (bound : mask pastᶜ x = (-0.05 : ℝ) • pt 1)
    (bound' : mask pastᶜ dx = -pt 1) :
    Escape ((advanceD b)^[7] (window (-2) x, window (-2) dx)) := by
  have h0 : (0 : ℤ) ∈ pastᶜ := by change ¬ (0 : ℤ) < 0; decide
  have h1 : (1 : ℤ) ∈ pastᶜ := by change ¬ (1 : ℤ) < 0; decide
  have w (y : L) :
      window (-2) y = Soft.four (ev (-2) y) (ev (-1) y)
        (ev 0 (mask pastᶜ y)) (ev 1 (mask pastᶜ y)) := by
    rw [ev_mask_mem h0, ev_mask_mem h1, window_apply]
    rfl
  rw [w, w, bound, bound']
  simp only [clm_smul, clm_neg, ev_pt_self,
    show ev 0 (pt 1) = 0 from (ev_pt ..).trans (ite_eq_right (by decide)),
    neg_zero, mul_zero, smul_eq_mul, mul_one]
  rw [dist_eq_norm] at hx hd
  apply h.forward b _ _ _ _ (by est [hb])
  · rw [← clm_sub]; exact (abs_le_norm ..).trans hx
  · rw [← clm_sub]; exact (abs_le_norm ..).trans hx
  · rw [← clm_sub]; exact (abs_le_norm ..).trans hd
  · rw [← clm_sub]; exact (abs_le_norm ..).trans hd

lemma past_line_derivative {x : ℝ → L} {dx : L} (hx : HasDerivAt x dx 0)
    (bound : ∀ᶠ t in 𝓝 0, mask pastᶜ (x t) = (-0.05-t) • pt 1)
    (zero : ∀ᶠ t in 𝓝 0, mask past (H 8⁻¹ b (x t)) = 0) :
    mask pastᶜ dx = -pt 1 ∧ mask past (A 8⁻¹ b (x 0) dx) = 0 := by
  have h1 := AutoDiff.diffEq ℝ bound 1
  have h2 := AutoDiff.diffEq ℝ zero 1
  fd [hx] at h1
  fd [hx] at h2
  rw [one_smul, neg_one_smul] at h1
  rw [one_smul, zero_smul, zero_smul, add_zero, zero_add] at h2
  exact ⟨h1, h2⟩

/-- The endpoint after `n` forward steps from past line `x`.
For `n = 7`, these are the positions at sites 5,…,8 in `u` units. -/
def endpoint (n : ℕ) (b : ℝ) (x : ℝ → L) (t : ℝ) : Window ℝ :=
  (advance b)^[n] (window (-2) (x t))

/-- Escape test for a differentiable curve, at `t = 0`. -/
def Escapes (y : ℝ → Window ℝ) : Prop :=
  ∃ v, HasDerivAt y v 0 ∧ Escape (y 0, v)

lemma escapes_endpoint {x : ℝ → L} {dx : L} (hx : HasDerivAt x dx 0)
    (n : ℕ) (he : Escape ((advanceD b)^[n] (window (-2) (x 0), window (-2) dx))) :
    Escapes (endpoint n b x) := by
  have d : HasDerivAt (fun t => window (-2) (x t)) (window (-2) dx) 0 := by
    cd [hx]
    rw [one_smul]
  obtain ⟨v, dv⟩ := d_iter d b n
  refine ⟨_, dv, ?_⟩
  rw [endpoint, v]
  exact he

lemma past_cone_iter {x : ℝ → L} {n : ℕ} (he : Escapes (endpoint n b x))
    {y : ℝ → Window ℝ}
    (hy : ∀ᶠ t in 𝓝 0, y t = Soft.obs 8 b ((Soft.T 8 b)^[n] (state 8 b (x t) (-2)))) :
    Soft.Cone (y 0) (deriv y 0) := by
  obtain ⟨v, dv, ev⟩ := he
  have e : y =ᶠ[𝓝 0] (fun t => scale 8 • endpoint n b x t) :=
    hy.mono fun _ ht => ht.trans (obs_iter ..)
  rw [e.self_of_nhds, e.deriv_eq, (dv.fun_const_smul _).deriv]
  exact ev.cone

/-- Validated solution on the past, including the bounds after seven steps. -/
structure PastArc (u d : L) (b : ℝ) (x : ℝ → L) : Prop where
  smooth : ContDiffAt ℝ ω x 0
  boundary : ∀ᶠ t in 𝓝 0, mask pastᶜ (x t) = (-0.05-t) • pt 1
  zero : ∀ᶠ t in 𝓝 0, mask past (H 8⁻¹ b (x t)) = 0
  near : dist (x 0) u < 4e-11
  derivative_near : dist (deriv x 0) d < 2e-7
  escapes : Escapes (endpoint 7 b x)

lemma PastSeed.past_arc {d : L} (h : PastSeed u d) (hb : |b - b0| ≤ 2e-14)
    {x : ℝ → L} (hx : ContDiffAt ℝ ω x 0)
    (near : dist (x 0) u < 4e-11)
    (bound : ∀ᶠ t in 𝓝 0, mask pastᶜ (x t) = (-0.05-t) • pt 1)
    (zero : ∀ᶠ t in 𝓝 0, mask past (H 8⁻¹ b (x t)) = 0) :
    PastArc u d b x := by
  have dx := (hx.differentiableAt (by simp)).hasDerivAt
  obtain ⟨bd, dz⟩ := past_line_derivative dx bound zero
  have nd := h.derivative_err hb near.le bd dz
  have b0 := bound.self_of_nhds
  rw [sub_zero] at b0
  exact ⟨hx, bound, zero, near, nd, escapes_endpoint dx 7 (h.escape hb near.le nd.le b0 bd)⟩

/-! ## The entry graphs

Given nearby parameters `p = (m,b)` and positions `q = (x₀,x₁)`, the
past solve gives a state after seven steps; in the station frame
(i.e., applying `T⁻⁵`) it's a graph over `q`. We mark a fixed straight line
`q = pos t` on the station; the goal is `Soft.Arc` for the corresponding
curve of states.

`At` will be used for `p` varying over a neighborhood of the base (fold
point at `m=8`). Its `tail` is the station convergence condition of
`Transmit` (at `t=0`).
-/

namespace Entry

abbrev Pos := Fin 2 → ℝ
abbrev Input := (ℝ × ℝ) × Pos

def pos (t : ℝ) : Pos := Soft.pair 0 (scale 8 * (-0.05-t))

lemma cd_pos : ContDiff ℝ ω pos :=
  Soft.contDiff_pair contDiff_const (by cd)

def point (v : Input → Pos) (p : ℝ × ℝ) (q : Pos) : PC 2 :=
  (Soft.T p.1 p.2)^[5] (q, v (p, q))

def arc (v : Input → Pos) (p : ℝ × ℝ) (t : ℝ) : PC 2 :=
  point v p (pos t)

structure At (v : Input → Pos) (p : ℝ × ℝ) : Prop where
  smooth : ContDiffAt ℝ ω v (p, pos 0)
  tail : Tendsto (fun z : ℕ × Input =>
    (Soft.T z.2.1.1 z.2.1.2).symm^[z.1] (point v z.2.1 z.2.2))
    (atTop ×ˢ 𝓝 (p, pos 0)) (𝓝 0)
  tested : Soft.Arc p.1 p.2 (arc v p)

def boundary (m : ℝ) (q : Pos) : L :=
  (q 0 / scale m) • pt 0 + (q 1 / scale m) • pt 1

lemma boundary_pos (t : ℝ) : boundary 8 (pos t) = (-0.05-t) • pt 1 := by
  rw [boundary, pos, Soft.pair0, Soft.pair1, zero_div, zero_smul, zero_add,
    mul_div_cancel_left₀ _ (by unfold scale; est)]

lemma mask_boundary (m : ℝ) (q : Pos) : mask pastᶜ (boundary m q) = boundary m q := by
  apply Supported.mask_eq
  intro i hi
  have : i < 0 := not_not.mp hi
  rw [boundary, clm_add, clm_smul, clm_smul, ev_pt, ev_pt, ite_eq_right (by omega),
    ite_eq_right (by omega),
    smul_zero, smul_zero, zero_add]

structure Sol (p : ℝ × ℝ) (q : Pos) (u : L) : Prop where
  bound : mask pastᶜ u = boundary p.1 q
  zero : mask past (H p.1⁻¹ p.2 u) = 0
  ne : p.1 ≠ 0

variable {p : ℝ × ℝ} {q : Pos}

lemma Sol.position (h : Sol p q u) :
    ((Soft.T p.1 p.2)^[2] (state p.1 p.2 u (-2))).1 = q := by
  have ob : Soft.obs p.1 p.2 (state p.1 p.2 u (-2)) = scale p.1 • window (-2) u :=
    Equiv.apply_symm_apply ..
  rw [Soft.obs_apply] at ob
  have a : scale p.1 ≠ 0 := by unfold scale; est [h.ne]
  have h0 : (0 : ℤ) ∈ pastᶜ := by change ¬(0:ℤ) < 0; decide
  have h1 : (1 : ℤ) ∈ pastᶜ := by change ¬(1:ℤ) < 0; decide
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · apply (congrFun ob 2).trans
    change scale p.1 * ev 0 u = _
    rw [← ev_mask_mem h0, h.bound, boundary, clm_add, clm_smul, clm_smul, ev_pt_self, ev_pt,
      ite_eq_right (by decide), smul_zero, add_zero, smul_eq_mul, mul_one, mul_div_cancel₀ _ a]
  · apply (congrFun ob 3).trans
    change scale p.1 * ev 1 u = _
    rw [← ev_mask_mem h1, h.bound, boundary, clm_add, clm_smul, clm_smul, ev_pt_self, ev_pt,
      ite_eq_right (by decide), smul_zero, zero_add, smul_eq_mul, mul_one, mul_div_cancel₀ _ a]

def momentum (x : Input → L) (z : Input) : Pos :=
  ((Soft.T z.1.1 z.1.2)^[2] (state z.1.1 z.1.2 (x z) (-2))).2

variable {x : Input → L}

lemma Sol.point_eq (h : Sol p q (x (p, q))) :
    point (momentum x) p q = (Soft.T p.1 p.2)^[7] (state p.1 p.2 (x (p, q)) (-2)) := by
  rw [point, show 7 = 5 + 2 from rfl, Function.iterate_add_apply]
  apply congrArg ((Soft.T p.1 p.2)^[5])
  exact Prod.ext h.position.symm rfl

lemma Sol.backward (h : Sol p q (x (p, q))) (n : ℕ) (hn : 7 ≤ n) :
    (Soft.T p.1 p.2).symm^[n] (point (momentum x) p q) =
      state p.1 p.2 (x (p, q)) (5-n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [h.point_eq]
    exact (Soft.T p.1 p.2).left_inv.iterate 7 _
  | succ n hn ih =>
    have ht : 5 - (n+1:ℕ) + (2:ℤ) ∈ past := by change 5 - (n+1:ℕ) + (2:ℤ) < 0; omega
    have hs := state_step (u := x (p, q)) (b := p.2) h.ne (5 - (n+1:ℕ))
      (by rw [← ev_mask_mem ht, h.zero, clm_zero])
    rw [show 5 - (n+1:ℕ) + (1:ℤ) = 5 - n by omega] at hs
    rw [Function.iterate_succ_apply', ih, ← hs, Equiv.symm_apply_apply]

lemma smooth_momentum (hx : ContDiffAt ℝ ω x (p, pos 0)) :
    ContDiffAt ℝ ω (momentum x) (p, pos 0) := by
  unfold momentum
  cd [cd_iter 2, cd_state (-2), hx]

lemma at_of_tested (hx : ContDiffAt ℝ ω x (p, pos 0))
    (sol : ∀ᶠ z in 𝓝 (p, pos 0), Sol z.1 z.2 (x z))
    (test : Soft.Cone (Soft.obs p.1 p.2 (arc (momentum x) p 0))
      (deriv (fun t => Soft.obs p.1 p.2 (arc (momentum x) p t)) 0)) :
    At (momentum x) p := by
  have smooth := smooth_momentum hx
  refine ⟨smooth, ?_, ⟨?_, test⟩⟩
  · have t : Tendsto (fun n : ℕ => (5 - n : ℤ)) atTop cofinite := by
      rw [← Nat.cofinite_eq_atTop]
      apply Function.Injective.tendsto_cofinite; intro m n h; dsimp at h; omega
    have g : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 (p, pos 0)) _ := tendsto_snd
    have tail := state_tail g.fst_nhds.fst_nhds g.fst_nhds.snd_nhds
      (hx.continuousAt.tendsto.comp g) (t.comp tendsto_fst)
    refine tail.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop 7), g.eventually sol]
      with z hz hs using (hs.backward z.1 hz).symm
  · unfold arc point
    cd [cd_iter 5, cd_pos, smooth]

def readout (x : Input → L) (p : ℝ × ℝ) (t : ℝ) : Window ℝ :=
  Soft.obs p.1 p.2 (arc (momentum x) p t)

private lemma cone_near {f : ℝ × ℝ → ℝ → Window ℝ}
    (hf : ContDiffAt ℝ ω (Function.uncurry f) (p, 0))
    (test : Soft.Cone (f p 0) (deriv (f p) 0)) :
    ∀ᶠ r in 𝓝 p, Soft.Cone (f r 0) (deriv (f r) 0) := by
  have h : ContDiffAt ℝ ω (fun r => f r 0) p := by cd [hf]
  have d : ContDiffAt ℝ ω (fun r => deriv (f r) 0) p := by cd [hf]
  exact test.eventually h.continuousAt d.continuousAt

lemma eventually_at (hx : ContDiffAt ℝ ω x (p, pos 0))
    (sol : ∀ᶠ z in 𝓝 (p, pos 0), Sol z.1 z.2 (x z))
    (test : Soft.Cone (readout x p 0) (deriv (readout x p) 0)) :
    ∀ᶠ r in 𝓝 p, At (momentum x) r := by
  have c : ContDiffAt ℝ ω (Function.uncurry (readout x)) (p, 0) := by
    unfold readout arc point
    cd [cd_obs, cd_iter 5, cd_pos, smooth_momentum hx]
  have t : Tendsto (fun r => (r, pos 0)) (𝓝 p) _ :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually (hx.eventually (by simp)), t.eventually sol.eventually_nhds,
    cone_near c test] with r hx sol test using at_of_tested hx sol test

end Entry

open Entry

/-- Validation at `m=8` (with `b` in a window about `b0` including the fold
value). And a family of stations with the large-arc test, for `(m,b)`
in a neighborhood. -/
theorem PastSeed.entry {d : L} (h : PastSeed u d) (hb : |b - b0| ≤ 2e-14) :
    (∃ x, PastArc u d b x) ∧ ∃ v, ∀ᶠ p in 𝓝 (8, b), Entry.At v p := by
  have bu : mask pastᶜ u = mask pastᶜ (Entry.boundary 8 (pos 0)) := by
    rw [mask_boundary, boundary_pos, sub_zero, h.boundary]
  obtain ⟨y, near, zero, inv⟩ := h.validate hb bu
  let eqn (p : Input × L) :=
    G past p.1.1.1⁻¹ p.1.1.2 (Entry.boundary p.1.1.1 p.1.2) 0 p.2
  have ce : ContDiffAt ℝ ω eqn (((8, b), pos 0), y) := by
    unfold eqn G Entry.boundary scale
    cd <;> norm_num
  obtain ⟨x, rfl, cx, s, -⟩ := exists_implicit ce (by simp) zero inv
  have sol : ∀ᶠ z in 𝓝 ((8, b), pos 0), Entry.Sol z.1 z.2 (x z) := by
    filter_upwards [s, continuousAt_fst.fst.eventually_ne (show (8:ℝ) ≠ 0 by est)]
      with z he hm
    change G past _ _ _ _ _ = 0 at he
    rw [G_zero, mask_boundary, clm_zero] at he
    exact ⟨he.1, he.2, hm⟩
  have ds : ContDiffAt ℝ ω (fun t => x ((8, b), pos t)) 0 := by cd [cx, cd_pos]
  have ts : ∀ᶠ t in 𝓝 0, Sol (8, b) (pos t) (x ((8, b), pos t)) :=
    ((tendsto_const_nhds.prodMk_nhds (cd_pos.continuous.continuousAt (x := 0))).eventually sol : _)
  have e := h.past_arc hb ds near
    (ts.mono fun t st => st.bound.trans (boundary_pos t))
    (ts.mono fun _ st => st.zero)
  refine ⟨⟨_, e⟩, momentum x, eventually_at cx sol ?_⟩
  exact past_cone_iter e.escapes
    (ts.mono fun _ st => congrArg (Soft.obs 8 b) st.point_eq)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold
