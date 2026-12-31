module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Polynomial maps and Taylor polynomials

Basic algebra of polynomial maps (`IsPoly k`: smooth, derivative of order
`k+1` vanishes), homogeneous polynomials (`IsHom`), and Taylor polynomials
(`taylor`), on real normed spaces. No coordinates needed.

* At a point of class `C^k`, the Taylor polynomial has the correct jet:
  `iteratedFDeriv_taylor`. In fact, differentiation commutes with Taylor
  expansion (`iteratedFDeriv_taylor_eq`). We prove this by a simple recursion
  for the homogeneous terms and Hessian symmetry.
* Taylor polynomials are polynomial, the terms homogeneous. Homogeneity
  itself implies polynomiality (`IsHom.poly`, by scaling). Conversely a
  polynomial is exactly represented by its Taylor polynomial, at any center
  (`IsPoly.taylor_eq`). This gives the usual representation by a sum
  of restrictions of multilinear maps to the diagonal.
* `IsHom.*`, `IsPoly.*`: algebra, composition, differentiation.
* A mean value estimate, `cscaled_of_highest`; used for exactness of Taylor
  expansion of polynomials, and (in `Taylor`) for scaled jets of remainders.
-/

public section
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed

universe u
variable {E : Type u} {F G H ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k j : ℕ} {f f' : E → F} {x : E}

local notation "D" => fderiv ℝ

/-! ## Differentiating a Taylor polynomial -/

theorem hom_zero (f : E → F) (x v : E) : hom 0 f x v = f x := by
  rw [hom, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply]

theorem hom_succ (k : ℕ) (f : E → F) (x v : E) :
    hom (k + 1) f x v = ((k + 1 : ℝ)⁻¹ • hom k (D f) x v v) := by
  rw [hom, hom, smul_apply, smul_smul, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ, mul_inv, iteratedFDeriv_succ_apply_right]
  rfl

theorem hom_one (f : E → F) (x v : E) : hom 1 f x v = D f x v := by
  rw [hom_succ, hom_zero, Nat.cast_zero, zero_add, inv_one, one_smul]

theorem hom_congr (k : ℕ) (h : f =ᶠ[𝓝 x] f') : hom k f x = hom k f' x := by
  funext a
  rw [hom, hom, (h.iteratedFDeriv ℝ k).self_of_nhds]

theorem hom_clm (A : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x) (v : E) :
    hom k (fun y => A (f y)) x v = A (hom k f x v) := by
  change hom k (A ∘ f) x v = _
  rw [hom, hom, A.iteratedFDeriv_comp_left hf le_rfl, map_smul]
  rfl

private theorem pred_diff (hf : ContDiffAt ℝ ↑(k + 1) f x) : ContDiffAt ℝ k (D f) x :=
  hf.fderiv_right (Nat.cast_succ k).ge

private theorem invariant_hom (hf : ContDiffAt ℝ k f x) (v : E) (B : F →L[ℝ] F)
    (h : ∀ᶠ y in 𝓝 x, B (f y) = f y) :
    B (hom k f x v) = hom k f x v := by
  rw [← hom_clm B hf]
  exact congrFun (hom_congr k h) v

private theorem hom_first (a : E) :
    HasFDerivAt (hom 1 f x) (hom 0 (D f) x a) a := by
  rw [hom_zero, show hom 1 f x = D f x from funext (hom_one f x)]
  exact (D f x).hasFDerivAt

private theorem cast_succ_ne (k : ℕ) : (k + 1 : ℝ) ≠ 0 :=
  (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one).ne'

-- Differentiate the recursion
--   H_{k+2}(f)(a) = (k+2)⁻¹ H_{k+1}(Df)(a) a.
-- By induction, differentiating the first factor at a gives H_k(D²f)(a).
-- Hessian symmetry then identifies its application to a with
-- (k+1) H_{k+1}(Df)(a), by the same recursion.
private theorem hom_step (hf : ContDiffAt ℝ ↑(k + 2) f x) (a : E)
    (ih : HasFDerivAt (hom (k + 1) (D f) x) (hom k (D (D f)) x a) a) :
    HasFDerivAt (hom (k + 2) f x) (hom (k + 1) (D f) x a) a := by
  rw [funext (hom_succ (k + 1) f x)]
  refine ((ih.clm_apply (hasFDerivAt_id _)).const_smul _).congr_fderiv ?_
  have he : (hom k (D (D f)) x a).flip = hom k (D (D f)) x a := by
    refine invariant_hom (pred_diff (pred_diff hf)) a
      (ContinuousLinearMap.flipₗᵢ ℝ E E F).toLinearIsometry.toContinuousLinearMap ?_
    have hn : minSmoothness ℝ 2 ≤ (↑(k + 2) : ℕ∞ω) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact Nat.cast_le.mpr (Nat.le_add_left 2 k)
    have hne : (↑(k + 2) : ℕ∞ω) ≠ ∞ := fun e =>
      ENat.natCast_ne_top _ (WithTop.coe_eq_coe.mp e)
    exact (hf.eventually hne).mono fun _ hy =>
      ContinuousLinearMap.ext (fun u => ContinuousLinearMap.ext (fun v =>
        hy.isSymmSndFDerivAt hn v u))
  rw [he, ContinuousLinearMap.comp_id,
    inv_smul_eq_iff₀ (cast_succ_ne _), add_smul, one_smul, add_comm]
  congr 1
  rw [Nat.cast_succ]
  exact (inv_smul_eq_iff₀ (cast_succ_ne _)).mp (hom_succ k (D f) x a).symm

-- The induction changes codomain. First stay in a universe high enough for that.
universe w

private theorem hom_high {F' : Type (max u w)} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {f' : E → F'} (hf : ContDiffAt ℝ ↑(k + 1) f' x) (a : E) :
    HasFDerivAt (hom (k + 1) f' x) (hom k (D f') x a) a := by
  induction k generalizing F' with
  | zero => exact hom_first a
  | succ k ih => exact hom_step hf a (ih (pred_diff hf))

theorem hasFDerivAt_hom (hf : ContDiffAt ℝ ↑(k + 1) f x) (a : E) :
    HasFDerivAt (hom (k + 1) f x) (hom k (D f) x a) a := by
  cases k with
  | zero => exact hom_first a
  | succ k => exact hom_step hf a (hom_high (pred_diff hf) a)

theorem taylor_zero (f : E → F) (x v : E) : taylor 0 f x v = f x := by
  rw [taylor, Finset.sum_range_one, hom_zero]

theorem taylor_succ (k : ℕ) (f : E → F) (x v : E) :
    taylor (k + 1) f x v = taylor k f x v + hom (k + 1) f x v := by
  rw [taylor, Finset.sum_range_succ, taylor]

theorem taylor_one (f : E → F) (x a : E) : taylor 1 f x a = f x + D f x a := by
  rw [taylor_succ, taylor_zero, hom_one]

theorem taylor_at_zero (k : ℕ) (f : E → F) (x : E) : taylor k f x 0 = f x := by
  induction k with
  | zero => exact taylor_zero ..
  | succ k ih => rw [taylor_succ, hom_succ, map_zero, smul_zero, add_zero, ih]

theorem hasFDerivAt_taylor (hf : ContDiffAt ℝ ↑(k + 1) f x) (a : E) :
    HasFDerivAt (taylor (k + 1) f x) (taylor k (D f) x a) a := by
  induction k with
  | zero =>
    rw [funext (taylor_one f x), taylor_zero]
    exact (D f x).hasFDerivAt.const_add _
  | succ k ih =>
    rw [funext (taylor_succ (k + 1) f x), taylor_succ]
    exact (ih (hf.of_le (Nat.cast_le.mpr (Nat.le_succ _)))).add
      (hasFDerivAt_hom hf _)

theorem fderiv_taylor (hf : ContDiffAt ℝ ↑(k + 1) f x) :
    D (taylor (k + 1) f x) = taylor k (D f) x :=
  funext fun a => (hasFDerivAt_taylor hf a).fderiv

theorem taylor_clm (A : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x) (v : E) :
    taylor k (fun y => A (f y)) x v = A (taylor k f x v) := by
  rw [taylor, taylor, map_sum]
  exact Finset.sum_congr rfl fun _ hi => hom_clm A
    (hf.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) v

private theorem taylor_iso (L : F ≃ₗᵢ[ℝ] G) (hf : ContDiffAt ℝ k f x) :
    taylor k (L ∘ f) x = L ∘ taylor k f x :=
  funext (taylor_clm L.toLinearIsometry.toContinuousLinearMap hf)

theorem iteratedFDeriv_taylor_eq (hf : ContDiffAt ℝ k f x) {j : ℕ} (hj : j ≤ k) :
    iteratedFDeriv ℝ j (taylor k f x) =
      taylor (k - j) (iteratedFDeriv ℝ j f) x := by
  induction j with
  | zero =>
    rw [Nat.sub_zero, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
      taylor_iso _ hf]
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have he : k - j = k - (j + 1) + 1 := by omega
    have hc : ContDiffAt ℝ ↑(k - (j + 1) + 1) (iteratedFDeriv ℝ j f) x :=
      hf.iteratedFDeriv_right (by rw [← he, ← Nat.cast_add, Nat.sub_add_cancel hj'])
    rw [iteratedFDeriv_succ_eq_comp_left, ih hj', he, fderiv_taylor hc,
      iteratedFDeriv_succ_eq_comp_left, taylor_iso _ (pred_diff hc)]

local notation "J" => iteratedFDeriv ℝ

theorem iteratedFDeriv_comp_clm {z : G} (A : G →L[ℝ] E)
    (hf : ContDiffAt ℝ k f (A z)) :
    J k (f ∘ A) z =
      (J k f (A z)).compContinuousLinearMap (fun _ => A) := by
  obtain ⟨s, hs, hf'⟩ := hf.contDiffOn le_rfl (fun he =>
    (ENat.natCast_ne_top _ (WithTop.coe_eq_coe.mp he)).elim)
  obtain ⟨u, hu, ho, hz⟩ := mem_nhds_iff.mp hs
  have hopen := ho.preimage A.continuous
  have hz' : z ∈ A ⁻¹' u := hz
  simpa only [iteratedFDerivWithin_of_isOpen k hopen hz',
      iteratedFDerivWithin_of_isOpen k ho hz]
    using A.iteratedFDerivWithin_comp_right (hf'.mono hu)
      ho.uniqueDiffOn hopen.uniqueDiffOn hz le_rfl

theorem hom_comp_clm {z : G} (A : G →L[ℝ] E) (hf : ContDiffAt ℝ k f (A z)) (v : G) :
    hom k (fun y => f (A y)) z v = hom k f (A z) (A v) := by
  change hom k (f ∘ A) z v = _
  rw [hom, hom, iteratedFDeriv_comp_clm A hf]
  rfl

theorem hom_translate (k : ℕ) (f : E → F) (a x : E) :
    hom k (fun y => f (a + y)) x = hom k f (a + x) := by
  funext v
  rw [hom, hom, iteratedFDeriv_comp_add_left]

theorem hom_add (hf : ContDiffAt ℝ k f x) (hf' : ContDiffAt ℝ k f' x) (v : E) :
    hom k (fun y => f y + f' y) x v = hom k f x v + hom k f' x v := by
  change hom k (f + f') x v = _
  rw [hom, hom, hom, iteratedFDeriv_add_apply hf hf', ← smul_add]
  rfl

theorem fderiv_hom (hf : ContDiffAt ℝ ((k + 1 : ℕ) : ℕ∞ω) f x) :
    fderiv ℝ (hom (k + 1) f x) = hom k (fderiv ℝ f) x :=
  funext fun a => (hasFDerivAt_hom hf a).fderiv

private theorem range_diff {i} (hf : ContDiffAt ℝ k f x)
    (hi : i ∈ Finset.range (k + 1)) : ContDiffAt ℝ i f x :=
  hf.of_le (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem taylor_comp_clm {z : G} (A : G →L[ℝ] E) (hf : ContDiffAt ℝ k f (A z)) (v : G) :
    taylor k (fun y => f (A y)) z v = taylor k f (A z) (A v) :=
  Finset.sum_congr rfl fun _ hi => hom_comp_clm A (range_diff hf hi) v

theorem taylor_translate (k : ℕ) (f : E → F) (a x : E) :
    taylor k (fun y => f (a + y)) x = taylor k f (a + x) :=
  funext fun v => Finset.sum_congr rfl fun _ _ =>
    congrFun (hom_translate _ f a x) v

theorem taylor_add (hf : ContDiffAt ℝ k f x) (hf' : ContDiffAt ℝ k f' x) (v : E) :
    taylor k (fun y => f y + f' y) x v = taylor k f x v + taylor k f' x v := by
  rw [taylor, taylor, taylor, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ hi =>
    hom_add (range_diff hf hi) (range_diff hf' hi) v

theorem taylor_congr (k : ℕ) (h : f =ᶠ[𝓝 x] f') : taylor k f x = taylor k f' x :=
  funext fun v => Finset.sum_congr rfl fun _ _ => congrFun (hom_congr _ h) v

theorem iteratedFDeriv_taylor (hf : ContDiffAt ℝ k f x) (hj : j ≤ k) :
    iteratedFDeriv ℝ j (taylor k f x) 0 = iteratedFDeriv ℝ j f x := by
  rw [iteratedFDeriv_taylor_eq hf hj, taylor_at_zero]

/-! ## Homogeneous polynomials -/

/-- Derivatives of a homogeneous polynomial are homogeneous with the
expected degree. Differentiate the scaling law, cancel a power of the
scaling parameter, and extend by continuity. -/
theorem IsHom.iterated {j : ℕ} (h : IsHom k f) (hj : j ≤ k) :
    IsHom (k - j) (iteratedFDeriv ℝ j f) := by
  have hs : ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) :=
    h.smooth.iteratedFDeriv_right (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hs, fun t x => ?_⟩
  have hl : Continuous (fun t : ℝ => iteratedFDeriv ℝ j f (t • x)) :=
    hs.continuous.comp (continuous_id.smul continuous_const)
  have hr : Continuous (fun t : ℝ => t ^ (k - j) • iteratedFDeriv ℝ j f x) :=
    (continuous_pow _).smul continuous_const
  refine congrFun (Continuous.ext_on (dense_compl_singleton 0) hl hr ?_) t
  intro s hs
  have hc : ContDiff ℝ j f := h.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have h' := congrFun (iteratedFDeriv_comp_const_smul s hc) x
  rw [funext (h.map_smul s), iteratedFDeriv_const_smul_apply' hc.contDiffAt] at h'
  apply (smul_right_inj (pow_ne_zero j (show s ≠ 0 from hs))).mp
  rw [← h', smul_smul, ← pow_add, Nat.add_sub_of_le hj]

theorem IsHom.degree_zero (h : IsHom 0 f) (x : E) : f x = f 0 := by
  simpa only [zero_smul, pow_zero, one_smul] using (h.map_smul 0 x).symm

private theorem vanishes_of_const {c}
    (hc : ∀ x, iteratedFDeriv ℝ k f x = c) (x) :
    iteratedFDeriv ℝ (k + 1) f x = 0 := by
  exact ContinuousMultilinearMap.ext fun m => by
    rw [iteratedFDeriv_succ_apply_left, funext hc, fderiv_fun_const]
    rfl

theorem IsHom.poly (h : IsHom k f) : IsPoly k f := by
  have hi := h.iterated le_rfl
  rw [Nat.sub_self] at hi
  exact ⟨h.smooth, vanishes_of_const hi.degree_zero⟩

namespace IsHom

theorem at_zero (h : IsHom k f) (hk : k ≠ 0) : f 0 = 0 := by
  simpa only [zero_smul, zero_pow hk] using h.map_smul 0 0

theorem zero : IsHom k (fun _ : E => (0 : F)) :=
  ⟨contDiff_const, fun _ _ => (smul_zero _).symm⟩

theorem const (c : F) : IsHom 0 (fun _ : E => c) :=
  ⟨contDiff_const, fun _ _ => by rw [pow_zero, one_smul]⟩

protected theorem id : IsHom 1 (fun x : E => x) :=
  ⟨contDiff_id, fun _ _ => by rw [pow_one]⟩

theorem add (h : IsHom k f) (h' : IsHom k f') :
    IsHom k (fun x => f x + f' x) :=
  ⟨h.smooth.add h'.smooth, fun _ _ => by rw [smul_add, h.map_smul, h'.map_smul]⟩

theorem neg (h : IsHom k f) : IsHom k (fun x => -f x) :=
  ⟨h.smooth.neg, fun _ _ => by rw [smul_neg, h.map_smul]⟩

theorem sub (h : IsHom k f) (h' : IsHom k f') :
    IsHom k (fun x => f x - f' x) :=
  ⟨h.smooth.sub h'.smooth, fun _ _ => by rw [smul_sub, h.map_smul, h'.map_smul]⟩

theorem sum {S : Finset ι} {f : ι → E → F} (h : ∀ i ∈ S, IsHom k (f i)) :
    IsHom k (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (k := k) (E := E) (F := F))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem clm (A : F →L[ℝ] G) (h : IsHom k f) :
    IsHom k (fun x => A (f x)) :=
  ⟨A.contDiff.comp h.smooth, fun _ _ => by rw [h.map_smul, _root_.map_smul]⟩

theorem linear (A : E →L[ℝ] F) : IsHom 1 A := IsHom.id.clm A

theorem prodMk {g : E → G} (h : IsHom k f) (h' : IsHom k g) :
    IsHom k (fun x => (f x, g x)) :=
  ⟨h.smooth.prodMk h'.smooth, fun _ _ => Prod.ext (h.map_smul ..) (h'.map_smul ..)⟩

theorem pi [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {f : E → (i : ι) → V i} (h : ∀ i, IsHom k (fun x => f x i)) :
    IsHom k f :=
  ⟨contDiff_pi.mpr (fun i => (h i).smooth), fun _ _ => funext fun i => (h i).map_smul ..⟩

theorem const_smul (c : ℝ) (h : IsHom k f) :
    IsHom k (fun x => c • f x) := h.clm (c • ContinuousLinearMap.id ℝ F)

theorem comp {g : F → G} (h : IsHom k g) (h' : IsHom j f) :
    IsHom (k * j) (fun x => g (f x)) :=
  ⟨h.smooth.comp h'.smooth, fun _ _ => by
    rw [h'.map_smul, h.map_smul, Nat.mul_comm k, pow_mul]⟩

theorem comp_clm (h : IsHom k f) (A : G →L[ℝ] E) :
    IsHom k (fun x => f (A x)) := by
  simpa only [mul_one] using h.comp (linear A)

theorem bilin {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : IsHom k f) (h' : IsHom j g) :
    IsHom (k + j) (fun x => B (f x) (g x)) := by
  refine ⟨(h.clm B).smooth.clm_apply h'.smooth, fun _ _ => ?_⟩
  rw [h.map_smul, h'.map_smul, _root_.map_smul B, smul_apply, _root_.map_smul,
    smul_smul, pow_add]

theorem clm_apply {A : E → F →L[ℝ] G} (h : IsHom k A) (h' : IsHom j f) :
    IsHom (k + j) (fun x => A x (f x)) :=
  bilin (F := F →L[ℝ] G) (G := F) (H := G) (.id ℝ _) h h'

theorem smul {g : E → ℝ} (h : IsHom k g) (h' : IsHom j f) :
    IsHom (k + j) (fun x => g x • f x) := bilin (ContinuousLinearMap.lsmul ℝ ℝ) h h'

theorem smul_const {g : E → ℝ} (h : IsHom k g) (c : F) :
    IsHom k (fun x => g x • c) := h.smul (const c)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : E → R}

theorem mul (h : IsHom k f) (h' : IsHom j g) :
    IsHom (k + j) (fun x => f x * g x) := bilin (ContinuousLinearMap.mul ℝ R) h h'

theorem pow (h : IsHom k f) (n : ℕ) :
    IsHom (k * n) (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_zero]
    exact const _
  | succ n ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul h

end

theorem multilinear [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (B : ContinuousMultilinearMap ℝ V F)
    {f : ∀ i, E → V i} {n : ι → ℕ} (h : ∀ i, IsHom (n i) (f i)) :
    IsHom (∑ i, n i) (fun x => B (fun i => f i x)) := by
  refine ⟨B.contDiff.comp (contDiff_pi.mpr fun i => (h i).smooth), fun t x => ?_⟩
  simp only [(h _).map_smul, B.map_smul_univ, Finset.prod_pow_eq_pow_sum]

private theorem diag (B : E [×k]→L[ℝ] F) : IsHom k (fun x => B (fun _ => x)) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.cast_id, mul_one] using multilinear B (fun _ => IsHom.id)

end IsHom

private theorem smooth_hom (k : ℕ) (f : E → F) (x : E) {m : ℕ∞ω} :
    ContDiff ℝ m (hom k f x) :=
  ((J k f x).contDiff.comp (contDiff_pi.mpr fun _ => contDiff_id)).const_smul _

theorem hom_isHom (k : ℕ) (f : E → F) (x : E) : IsHom k (hom k f x) :=
  (IsHom.diag (J k f x)).const_smul _

/-! ## Linear operations on polynomials -/

namespace IsPoly

theorem mono (h : IsPoly k f) (hk : k ≤ j) : IsPoly j f := by
  induction j, hk using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ⟨h.smooth, vanishes_of_const ih.vanishes⟩

theorem vanishes_of_lt (h : IsPoly k f) (hj : k < j) (x : E) :
    iteratedFDeriv ℝ j f x = 0 := by
  cases j with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ j => exact (h.mono (Nat.le_of_lt_succ hj)).vanishes x

theorem zero : IsPoly k (fun _ : E => (0 : F)) := IsHom.zero.poly

theorem const (c : F) : IsPoly k (fun _ : E => c) := (IsHom.const c).poly.mono (Nat.zero_le _)

protected theorem id : IsPoly 1 (fun x : E => x) := IsHom.id.poly

private theorem finite (h : IsPoly k f) (x : E) (i : ℕ) : ContDiffAt ℝ i f x :=
  h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

theorem add (h : IsPoly k f) (h' : IsPoly k f') :
    IsPoly k (fun x => f x + f' x) := by
  refine ⟨h.smooth.add h'.smooth, fun x => ?_⟩
  change J (k + 1) (f + f') x = 0
  rw [iteratedFDeriv_add_apply (h.finite _ _) (h'.finite _ _), h.vanishes, h'.vanishes, add_zero]

theorem clm (A : F →L[ℝ] G) (h : IsPoly k f) :
    IsPoly k (fun x => A (f x)) := by
  refine ⟨A.contDiff.comp h.smooth, fun x => ?_⟩
  change J (k + 1) (A ∘ f) x = 0
  rw [A.iteratedFDeriv_comp_left (h.finite _ _) le_rfl, h.vanishes]
  ext v
  exact map_zero A

theorem linear (A : E →L[ℝ] F) : IsPoly 1 A := (IsHom.linear A).poly

theorem neg (h : IsPoly k f) : IsPoly k (fun x => -f x) := h.clm (-ContinuousLinearMap.id ℝ F)

theorem const_smul (c : ℝ) (h : IsPoly k f) :
    IsPoly k (fun x => c • f x) := h.clm (c • ContinuousLinearMap.id ℝ F)

theorem sub (h : IsPoly k f) (h' : IsPoly k f') :
    IsPoly k (fun x => f x - f' x) := by
  simp only [sub_eq_add_neg]
  exact h.add h'.neg

theorem sum {S : Finset ι} {f : ι → E → F} (h : ∀ i ∈ S, IsPoly k (f i)) :
    IsPoly k (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (k := k) (E := E) (F := F))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem congr (h : IsPoly k f) (he : ∀ x, f x = f' x) : IsPoly k f' :=
  funext he ▸ h

theorem prodMk {g : E → G} (h : IsPoly k f) (h' : IsPoly k g) :
    IsPoly k (fun x => (f x, g x)) :=
  ((h.clm (.inl ℝ F G)).add (h'.clm (.inr ℝ F G))).congr fun _ =>
    Prod.ext (add_zero _) (zero_add _)

theorem pi [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {f : E → (i : ι) → V i} (h : ∀ i, IsPoly k (fun x => f x i)) :
    IsPoly k f := by
  classical
  exact (sum (S := Finset.univ) (fun i _ => (h i).clm (.single ℝ V i))).congr fun x =>
    Finset.univ_sum_single (f x)

theorem translate (h : IsPoly k f) (a : E) :
    IsPoly k (fun x => f (a + x)) := by
  refine ⟨h.smooth.comp (contDiff_const.add contDiff_id), fun x => ?_⟩
  rw [iteratedFDeriv_comp_add_left, h.vanishes]

private theorem succ_vanishes :
    J (j + 1) f x = 0 ↔ J j (D f) x = 0 := by
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    LinearIsometryEquiv.map_eq_zero_iff]

theorem of_fderiv (h : IsPoly k (fderiv ℝ f)) (hf : Differentiable ℝ f) :
    IsPoly (k + 1) f := by
  refine ⟨contDiff_infty_iff_fderiv.mpr ⟨hf, h.smooth⟩, fun x => ?_⟩
  exact succ_vanishes.mpr (h.vanishes x)

protected theorem fderiv (h : IsPoly k f) : IsPoly (k - 1) (fderiv ℝ f) := by
  refine ⟨(contDiff_infty_iff_fderiv.mp h.smooth).2, fun x => ?_⟩
  have hv := h.vanishes_of_lt (show k < k - 1 + 1 + 1 by omega) x
  exact succ_vanishes.mp hv

end IsPoly

theorem taylor_isPoly (k : ℕ) (f : E → F) (x : E) :
    IsPoly k (taylor k f x) :=
  IsPoly.sum fun i hi => (hom_isHom i f x).poly.mono
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem contDiff_taylor (k : ℕ) (f : E → F) (x : E) {m : ℕ∞ω} :
    ContDiff ℝ m (taylor k f x) := by
  induction k with
  | zero =>
    rw [funext (taylor_zero f x)]
    exact contDiff_const
  | succ k ih =>
    rw [funext (taylor_succ k f x)]
    exact ih.add (smooth_hom ..)

/-! ## Mean value estimate -/

private theorem increment {r M : ℝ} {s : Set E} (hs : Convex ℝ s) {y}
    (hx : x ∈ s) (hy : y ∈ s) (hr : ‖y - x‖ ≤ r)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ s, ‖D f z‖ * r ^ (k + 1) ≤ M) :
    ‖f y‖ * r ^ k ≤ M + ‖f x‖ * r ^ k := by
  have hp := (norm_nonneg _).trans hr
  have hm : 0 ≤ M := (mul_nonneg (norm_nonneg _) (pow_nonneg hp _)).trans (hb x hx)
  rcases hp.eq_or_lt with h0 | h0
  · have he := sub_eq_zero.mp (norm_le_zero_iff.mp (hr.trans_eq h0.symm))
    subst y
    exact le_add_of_nonneg_left hm
  have hi := hs.norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz => (le_div_iff₀ (pow_pos h0 _)).mpr (hb z hz)) hx hy
  have hil := hi.trans (mul_le_mul_of_nonneg_left hr (div_nonneg hm (pow_nonneg hp _)))
  rw [pow_succ, ← div_div, div_mul_cancel₀ _ h0.ne'] at hil
  rw [← le_div_iff₀ (pow_pos h0 _), add_div, mul_div_cancel_right₀ _ (pow_pos h0 k).ne']
  exact (norm_le_norm_sub_add _ (f x)).trans (add_le_add_left hil _)

/-- Control a scaled jet by its lower part at the base point and a bound
on the highest derivative along the segment. Descend one order at a time
by the mean value theorem. -/
theorem cscaled_of_highest {r M B : ℝ} {y : E} (hr : ‖y - x‖ ≤ r) (hB : 0 ≤ B)
    (hc : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ k f z)
    (hb : ∀ i < k, ‖J i f x‖ * r ^ i ≤ B)
    (ht : ∀ z ∈ segment ℝ x y, ‖J k f z‖ * r ^ k ≤ M) :
    CScaled k r f y (M + k * B) := by
  have hy := right_mem_segment ℝ x y
  refine ⟨hc y hy, fun j hj => ?_⟩
  suffices ∀ z ∈ segment ℝ x y, ‖J j f z‖ * r ^ j ≤ M + ↑(k - j) * B by
    rw [abs_of_nonneg ((norm_nonneg _).trans hr)]
    exact (this y hy).trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le k j)) hB) _)
  induction hj using Nat.decreasingInduction with
  | self =>
    simpa only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero] using ht
  | of_succ j hj ih =>
    intro z hz
    have hz' : ‖z - x‖ ≤ r := by
      rw [← dist_eq_norm]
      exact le_trans (segment_subset_closedBall_left x y hz) (by rwa [dist_comm, dist_eq_norm])
    have he : k - j = k - (j + 1) + 1 := by omega
    rw [he, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (increment (convex_segment x y) (left_mem_segment ℝ x y) hz hz'
      (fun a ha => (hc a ha).differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hj))
      (fun a ha => by rw [norm_fderiv_iteratedFDeriv]; exact ih a ha)).trans
      (add_le_add_right (hb j hj) _)

theorem cscaled_of_flat {r M : ℝ} {y : E} (hr : ‖y - x‖ ≤ r)
    (hc : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ k f z)
    (hb : ∀ i < k, J i f x = 0)
    (ht : ∀ z ∈ segment ℝ x y, ‖J k f z‖ * r ^ k ≤ M) :
    CScaled k r f y M := by
  simpa only [mul_zero, add_zero] using cscaled_of_highest hr le_rfl hc
    (fun i hi => by rw [hb i hi, norm_zero, zero_mul]) ht

/-! ## Exact Taylor expansion of polynomials -/

theorem IsPoly.ext (h : IsPoly k f) (h' : IsPoly k f')
    (he : ∀ j ≤ k, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j f' x) :
    f = f' := by
  have hg := h.sub h'
  funext y
  have hflat := cscaled_of_flat (k := k + 1) (x := x) (y := y) (M := 0) le_rfl
    (fun z _ => hg.finite z _)
    (fun i hi => by
      change J i (f - f') x = 0
      rw [iteratedFDeriv_sub_apply (h.finite _ _) (h'.finite _ _),
        he i (Nat.le_of_lt_succ hi), sub_self])
    (fun z _ => by rw [hg.vanishes, norm_zero, zero_mul])
  have hb := hflat.bound 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, norm_le_zero_iff] at hb
  exact sub_eq_zero.mp hb

theorem IsPoly.taylor_eq (h : IsPoly k f) (x v : E) :
    taylor k f x v = f (x + v) := by
  refine congrFun ((taylor_isPoly k f x).ext (x := 0) (h.translate x) ?_) v
  intro j hj
  rw [iteratedFDeriv_taylor (h.finite _ _) hj, iteratedFDeriv_comp_add_left, add_zero]

theorem IsPoly.taylor_at_zero (h : IsPoly k f) :
    taylor k f 0 = f := by
  funext v
  rw [h.taylor_eq, zero_add]

theorem IsHom.vanishes_of_ne (h : IsHom k f) (hj : j ≠ k) :
    iteratedFDeriv ℝ j f 0 = 0 := by
  rcases lt_or_gt_of_ne hj with hl | hl
  · exact (h.iterated hl.le).at_zero (Nat.sub_pos_of_lt hl).ne'
  · exact h.poly.vanishes_of_lt hl _

theorem IsHom.hom_of_ne (h : IsHom k f) (hj : j ≠ k) :
    hom j f 0 = 0 := by
  funext v
  rw [hom, h.vanishes_of_ne hj, zero_apply, smul_zero, Pi.zero_apply]

theorem IsHom.hom_eq (h : IsHom k f) : hom k f 0 = f := by
  refine Eq.trans ?_ h.poly.taylor_at_zero
  funext v
  exact (Finset.sum_eq_single_of_mem _ (Finset.self_mem_range_succ k)
    (fun i _ hi => congrFun (h.hom_of_ne hi) v)).symm

namespace IsPoly

theorem eq_const (h : IsPoly 0 f) (x y : E) : f x = f y := by
  rw [← h.taylor_at_zero]
  rw [taylor_zero, taylor_zero]

theorem contDiff (h : IsPoly k f) {m : ℕ∞ω} : ContDiff ℝ m f :=
  h.taylor_at_zero ▸ contDiff_taylor k f 0

theorem analyticAt (h : IsPoly k f) (x : E) : AnalyticAt ℝ f x := h.contDiff.contDiffAt.analyticAt

end IsPoly

namespace IsHom

theorem contDiff (h : IsHom k f) {m : ℕ∞ω} : ContDiff ℝ m f := h.poly.contDiff

theorem analyticAt (h : IsHom k f) (x : E) : AnalyticAt ℝ f x := h.poly.analyticAt x

private theorem deriv_zero (h : IsHom 0 f) : D f = fun _ => 0 := by
  rw [funext h.degree_zero, fderiv_fun_const]
  rfl

private theorem deriv_pos (h : IsHom (k + 1) f) :
    D f = hom k (D f) 0 :=
  (congrArg D h.hom_eq).symm.trans (fderiv_hom h.contDiff.contDiffAt)

protected theorem fderiv (h : IsHom k f) : IsHom (k - 1) (fderiv ℝ f) := by
  cases k with
  | zero =>
    rw [h.deriv_zero]
    exact zero
  | succ k =>
    rw [h.deriv_pos]
    exact hom_isHom k _ _

theorem euler (h : IsHom k f) (x : E) : fderiv ℝ f x x = (k : ℝ) • f x := by
  cases k with
  | zero =>
    rw [h.deriv_zero, Nat.cast_zero, zero_smul, zero_apply]
  | succ k =>
    rw [h.deriv_pos, Nat.cast_succ, ← inv_smul_eq_iff₀ (cast_succ_ne k),
      ← hom_succ, h.hom_eq]

end IsHom

namespace IsPoly

/-! ## Products and composition -/

/-- To prove a statement on polynomials of degree at most k, when closed
under addition, treat a homogeneous polynomial. -/
theorem induction (h : IsPoly k f) {P : (E → F) → Prop}
    (add : ∀ {p q : E → F}, P p → P q → P (fun x => p x + q x))
    (homogeneous : ∀ {p : E → F} {j : ℕ}, IsHom j p → j ≤ k → P p) :
    P f := by
  rw [← h.taylor_at_zero]
  suffices ∀ i ≤ k, P (taylor i f 0) from this k le_rfl
  intro i hi
  induction i with
  | zero =>
    rw [funext (taylor_zero f 0)]
    exact homogeneous (IsHom.const _) hi
  | succ i ih =>
    rw [funext (taylor_succ i f 0)]
    exact add (ih ((Nat.le_succ _).trans hi)) (homogeneous (hom_isHom ..) hi)

theorem bilin {g : E → G} (B : F →L[ℝ] G →L[ℝ] H)
    (h : IsPoly k f) (h' : IsPoly j g) :
    IsPoly (k + j) (fun x => B (f x) (g x)) := by
  refine h.induction (P := fun p => IsPoly (k + j) (fun x => B (p x) (g x))) ?_ ?_
  · intro p q hp hq
    exact (hp.add hq).congr fun x => by rw [map_add, add_apply]
  · intro p i hp hi
    refine h'.induction (P := fun q => IsPoly (k + j) (fun x => B (p x) (q x))) ?_ ?_
    · intro q r hq hr
      exact (hq.add hr).congr fun x => (map_add _ _ _).symm
    · exact fun hq hl => (IsHom.bilin B hp hq).poly.mono (Nat.add_le_add hi hl)

theorem clm_apply {A : E → F →L[ℝ] G} (h : IsPoly k A) (h' : IsPoly j f) :
    IsPoly (k + j) (fun x => A x (f x)) :=
  bilin (F := F →L[ℝ] G) (G := F) (H := G) (.id ℝ _) h h'

theorem smul {g : E → ℝ} (h : IsPoly k g) (h' : IsPoly j f) :
    IsPoly (k + j) (fun x => g x • f x) := bilin (ContinuousLinearMap.lsmul ℝ ℝ) h h'

theorem smul_const {g : E → ℝ} (h : IsPoly k g) (c : F) :
    IsPoly k (fun x => g x • c) := h.smul (const (k := 0) c)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : E → R}

theorem mul (h : IsPoly k f) (h' : IsPoly j g) :
    IsPoly (k + j) (fun x => f x * g x) := bilin (ContinuousLinearMap.mul ℝ R) h h'

theorem pow (h : IsPoly k f) (n : ℕ) :
    IsPoly (k * n) (fun x => f x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero, mul_zero]
    exact const _
  | succ n ih =>
    simp only [pow_succ, Nat.mul_succ]
    exact ih.mul h

end

theorem multilinear [Fintype ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (B : ContinuousMultilinearMap ℝ V F)
    {f : ∀ i, E → V i} {n : ι → ℕ} (h : ∀ i, IsPoly (n i) (f i)) :
    IsPoly (∑ i, n i) (fun x => B (fun i => f i x)) := by
  classical
  let M (i : ι) (k : ℕ) := hom k (f i) 0
  let S i := Finset.range (n i + 1)
  have hterm (r) (hr : r ∈ Fintype.piFinset S) :
      IsPoly (∑ i, n i) (fun x => B (fun i => M i (r i) x)) :=
    (IsHom.multilinear B (fun i => hom_isHom (r i) (f i) 0)).poly.mono
      (Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp hr i)))
  refine (sum hterm).congr fun x => ?_
  rw [← B.map_sum_finset (fun i k => M i k x)]
  exact congrArg B (funext fun i => congrFun (h i).taylor_at_zero x)

theorem comp {g : F → G} (h : IsPoly k g) (h' : IsPoly j f) :
    IsPoly (k * j) (fun x => g (f x)) := by
  have term (i) (hi : i ∈ Finset.range (k + 1)) :
      IsPoly (k * j) (fun x => hom i g 0 (f x)) := by
    have hn : (∑ _ : Fin i, j) ≤ k * j := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact ((multilinear (J i g 0) (fun _ => h')).mono hn).const_smul _
  exact (sum term).congr fun x => congrFun h.taylor_at_zero (f x)

theorem comp_clm (h : IsPoly k f) (A : G →L[ℝ] E) :
    IsPoly k (fun x => f (A x)) := by
  simpa only [mul_one] using h.comp (linear A)

end IsPoly
end OAI.MathematicalPhysics.NewtonianGravity
