module
public import Mathlib.Analysis.Calculus.MeanValue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Tactic.Module

/-!
# Compact: matrices, conjugation and exponentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology MeasureTheory
open scoped Matrix.Norms.Frobenius Matrix

namespace BSD.P7.MON.Compact

variable {n : Type} [Fintype n] [DecidableEq n]

lemma embed : IsEmbedding (Units.val : G n → M n) :=
  Units.isOpenEmbedding_val.isEmbedding

scoped instance : SecondCountableTopology (M n) :=
  inferInstanceAs (SecondCountableTopology (n → n → ℂ))

scoped instance : SecondCountableTopology (G n) :=
  embed.secondCountableTopology

lemma hs_sq (x : M n) : Matrix.trace (star x * x) = ‖x‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Complex.ofReal_pow, Real.sq_sqrt]
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply,
      RCLike.star_def, Complex.conj_mul']
    push_cast
    rw [Finset.sum_comm]
    norm_num
  · positivity

omit [DecidableEq n] in
lemma trace_star (x : M n) : Matrix.trace (star x) = star (Matrix.trace x) :=
  Matrix.trace_conjTranspose x

lemma trace_lie (x y z : M n) : Matrix.trace (⁅x, y⁆ * z) = Matrix.trace (x * ⁅y, z⁆) := by
  rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket, sub_mul,
    mul_sub, Matrix.trace_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc,
    Matrix.trace_mul_cycle x z]

lemma star_lie (x y : M n) : star ⁅x, y⁆ = ⁅star y, star x⁆ := by
  simp only [LieRing.of_associative_ring_bracket, star_sub, star_mul]

def U (n : Type) [Fintype n] [DecidableEq n] : Subgroup (G n) where
  carrier := {u | u.val ∈ unitary (M n)}
  one_mem' := (unitary _).one_mem
  mul_mem' := (unitary _).mul_mem
  inv_mem' := by
    rintro u ⟨l, r⟩
    change u⁻¹.val ∈ unitary _
    rw [Units.inv_eq_of_mul_eq_one_left l]
    exact ⟨by rwa [star_star], by rwa [star_star]⟩

lemma isU_iff {K : Subgroup (G n)} : IsU K ↔ K ≤ U n :=
  Iff.rfl

lemma star_val {u : G n} (hu : u ∈ U n) : star u.val = u⁻¹.val :=
  (Units.inv_eq_of_mul_eq_one_left hu.1).symm

instance : CompactSpace (U n) := by
  change CompactSpace ↥(U n : Set (G n))
  rw [← isCompact_iff_compactSpace, embed.isCompact_iff]
  have set : Units.val '' (U n : Set (G n)) =
      {x | star x * x = 1} ∩ {x | x * star x = 1} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · rintro ⟨l, r⟩
      exact ⟨⟨x, star x, r, l⟩, ⟨l, r⟩, rfl⟩
  rw [set]
  refine (isCompact_closedBall (0 : M n) ‖(1 : M n)‖).of_isClosed_subset
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro x ⟨(h : star _ * _ = _), -⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply le_of_eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, Complex.ofReal_pow, ← hs_sq, ← hs_sq, h, star_one, one_mul]

section
variable {A : Type*} [AddCommGroup A] [StarAddMonoid A]

def Skew (x : A) : Prop := star x = -x

lemma Skew.neg {x : A} (hx : Skew x) : Skew (-x) := by
  rw [Skew, star_neg, hx]

lemma Skew.add {x y : A} (hx : Skew x) (hy : Skew y) : Skew (x + y) := by
  rw [Skew, star_add, hx, hy, neg_add]

lemma Skew.real_smul [Module ℝ A] [StarModule ℝ A] {x : A} (hx : Skew x) (t : ℝ) :
    Skew (t • x) := by
  rw [Skew, star_smul, star_trivial, hx, smul_neg]

lemma skew_sub_star (x : A) : Skew (x - star x) := by
  rw [Skew, star_sub, star_star, neg_sub]

variable [Module ℂ A]

def sk (x : A) : A := (2 : ℂ)⁻¹ • (x - star x)

lemma Skew.sk_eq {x : A} (hx : Skew x) : sk x = x := by
  rw [sk, hx]
  module

lemma skew_sk [StarModule ℂ A] (x : A) : Skew (sk x) := by
  rw [Skew, sk, star_smul, skew_sub_star, smul_neg]
  simp

lemma sk_split [StarModule ℂ A] (x : A) :
    sk x - Complex.I • sk (Complex.I • x) = x := by
  simp only [sk, star_smul, Complex.star_def, Complex.conj_I]
  match_scalars <;> linear_combination -Complex.I_sq / 2
end

def adj (u : G n) : M n ≃ₐ[ℂ] M n :=
  MulSemiringAction.toAlgEquiv _ _ (ConjAct.toConjAct u)

lemma adj_apply (u : G n) (x : M n) : adj u x = u.val * x * u⁻¹.val := rfl

def act (u : G n) : G n ≃ₜ* G n :=
  ⟨MulAut.conj u, continuous_mul_const _ |>.comp (continuous_const_mul _),
    continuous_mul_const _ |>.comp (continuous_const_mul _)⟩

lemma act_apply (u v : G n) : act u v = u * v * u⁻¹ := rfl

lemma act_val (u v : G n) : (act u v).val = adj u v.val := rfl

lemma adj_mul (u v : G n) (x : M n) : adj (u * v) x = adj u (adj v x) := by
  rw [adj_apply, adj_apply, adj_apply, mul_inv_rev]
  simp only [Units.val_mul, mul_assoc]

lemma act_mul (u v w : G n) : act (u * v) w = act u (act v w) :=
  Units.ext (adj_mul ..)

@[simp] lemma adj_one (x : M n) : adj 1 x = x := by simp [adj_apply]
@[simp] lemma act_one (u : G n) : act 1 u = u := by simp [act_apply]

@[simp] lemma adj_inv_adj (u : G n) (x : M n) : adj u⁻¹ (adj u x) = x := by
  rw [← adj_mul, inv_mul_cancel, adj_one]
@[simp] lemma adj_adj_inv (u : G n) (x : M n) : adj u (adj u⁻¹ x) = x := by
  rw [← adj_mul, mul_inv_cancel, adj_one]
@[simp] lemma act_inv_act (u v : G n) : act u⁻¹ (act u v) = v :=
  Units.ext (adj_inv_adj ..)
@[simp] lemma act_act_inv (u v : G n) : act u (act u⁻¹ v) = v :=
  Units.ext (adj_adj_inv ..)

@[fun_prop] lemma continuous_adj {T : Type*} [TopologicalSpace T]
    {u : T → G n} {x : T → M n} (hu : Continuous u) (hx : Continuous x) :
    Continuous (fun t => adj (u t) (x t)) :=
  ((Units.continuous_val.comp hu).mul hx).mul (Units.continuous_val.comp hu.inv)

@[fun_prop] lemma continuous_act {T : Type*} [TopologicalSpace T]
    {u v : T → G n} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => act (u t) (v t)) :=
  (hu.mul hv).mul hu.inv

lemma adj_lie (u : G n) (x y : M n) : adj u ⁅x, y⁆ = ⁅adj u x, adj u y⁆ := by
  rw [LieRing.of_associative_ring_bracket, map_sub, map_mul, map_mul,
    LieRing.of_associative_ring_bracket]

lemma adj_star {u : G n} (hu : u ∈ U n) (x : M n) :
    adj u (star x) = star (adj u x) := by
  rw [adj_apply, adj_apply, star_mul, star_mul, star_val hu,
    star_val ((U n).inv_mem hu), inv_inv, mul_assoc]

lemma Skew.adj_mem {u : G n} {x : M n} (hx : Skew x) (hu : u ∈ U n) :
    Skew (adj u x) := by
  rw [Skew, ← adj_star hu, hx, map_neg]

lemma adj_real (u : G n) (t : ℝ) (x : M n) : adj u (t • x) = t • adj u x := by
  rw [adj_apply, adj_apply, mul_smul_comm, smul_mul_assoc]

lemma trace_adj (u : G n) (x : M n) : Matrix.trace (adj u x) = Matrix.trace x := by
  rw [adj_apply, Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

lemma adj_eq {u : G n} {x y : M n} : adj u x = y ↔ u.val * x = y * u.val := by
  rw [adj_apply, Units.mul_inv_eq_iff_eq_mul]

def ex (x : M n) : G n := (Matrix.isUnit_exp x).unit

lemma ex_val (x : M n) : (ex x).val = NormedSpace.exp x := rfl

@[simp] lemma ex_zero : ex (0 : M n) = 1 := Units.ext NormedSpace.exp_zero

lemma ex_add {x y : M n} (h : Commute x y) : ex (x + y) = ex x * ex y :=
  Units.ext (Matrix.exp_add_of_commute _ _ h)

@[simp] lemma ex_neg (x : M n) : ex (-x) = (ex x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ex_add (Commute.refl x).neg_left, neg_add_cancel, ex_zero]

lemma ex_adj (u : G n) (x : M n) : ex (adj u x) = act u (ex x) :=
  Units.ext (Matrix.exp_units_conj u x)

lemma star_ex (x : M n) : star (ex x).val = (ex (star x)).val :=
  NormedSpace.star_exp _

lemma Skew.ex_mem {x : M n} (hx : Skew x) : ex x ∈ U n := by
  constructor
  · rw [star_ex, hx, ex_neg, Units.inv_mul]
  · rw [star_ex, hx, ex_neg, Units.mul_inv]

@[fun_prop] lemma continuous_ex : Continuous (ex : M n → G n) :=
  embed.continuous_iff.mpr NormedSpace.exp_continuous

lemma ex_commute {x y : M n} (h : Commute x y) : Commute (ex x).val y :=
  h.exp_left

lemma deriv_ex (x : M n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (ex (s • x)).val) ((ex (t • x)).val * x) t :=
  hasDerivAt_exp_smul_const x t

lemma deriv_ex' (x : M n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (ex (s • x)).val) (x * (ex (t • x)).val) t :=
  hasDerivAt_exp_smul_const' x t

lemma deriv_ex_zero (x : M n) :
    HasDerivAt (fun s : ℝ => (ex (s • x)).val) x 0 := by simpa using deriv_ex x 0

lemma deriv_ex_inv (x : M n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (ex (s • x))⁻¹.val) ((ex (t • x))⁻¹.val * -x) t := by
  simpa only [smul_neg, ex_neg] using deriv_ex (-x) t

lemma deriv_ex_inv_zero (x : M n) :
    HasDerivAt (fun s : ℝ => (ex (s • x))⁻¹.val) (-x) 0 := by
  simpa using deriv_ex_inv x 0

lemma deriv_adj (x y : M n) :
    HasDerivAt (fun s : ℝ => adj (ex (s • x)) y) ⁅x, y⁆ 0 := by
  refine (((deriv_ex_zero x).mul_const y).mul (deriv_ex_inv_zero x)).congr_deriv ?_
  simp [LieRing.of_associative_ring_bracket, sub_eq_add_neg]

lemma static {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

lemma adj_flow (x : M n) (v : ℝ → M n)
    (h : ∀ t, HasDerivAt v ⁅x, v t⁆ t) (t : ℝ) :
    adj (ex (t • x)) (v 0) = v t := by
  have h' (s : ℝ) : HasDerivAt (fun r => adj (ex (r • x))⁻¹ (v r)) 0 s := by
    simp only [adj_apply, inv_inv]
    refine (((deriv_ex_inv x s).mul (h s)).mul (deriv_ex' x s)).congr_deriv ?_
    simp only [Pi.mul_apply, LieRing.of_associative_ring_bracket, mul_assoc, neg_mul,
      mul_neg, mul_sub, add_mul, sub_mul]
    abel
  have e := static h' t
  rw [zero_smul, ex_zero, inv_one, adj_one] at e
  rw [← e, adj_adj_inv]

attribute [scoped instance 100] LieRing.ofAssociativeRing

private lemma flow_exists {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (a : W →L[ℝ] W) (y : W) :
    ∃ v : ℝ → W, v 0 = y ∧ ∀ s, HasDerivAt v (a (v s)) s := by
  refine ⟨fun s => NormedSpace.exp (s • a) y, by simp, fun s => ?_⟩
  refine ((hasDerivAt_exp_smul_const' a s).clm_apply (hasDerivAt_const s y)).congr_deriv ?_
  rw [mul_apply_eq_comp, map_zero, add_zero]

lemma adj_preserve (L : Submodule ℝ (M n)) {x y : M n}
    (h : ∀ z ∈ L, ⁅x, z⁆ ∈ L) (hy : y ∈ L) : adj (ex x) y ∈ L := by
  let a : L →L[ℝ] L := ((LieAlgebra.ad ℝ (M n) x).restrict h).toContinuousLinearMap
  obtain ⟨v, hv, dv⟩ := flow_exists a ⟨y, hy⟩
  have e := adj_flow x (fun s => (v s).val)
    (fun s => L.subtypeL.hasFDerivAt.comp_hasDerivAt _ (dv s)) 1
  have v0 : (v 0).val = y := by simp [hv]
  rw [one_smul, v0] at e
  rw [e]
  exact (v 1).property

lemma compact (K : Subgroup (G n)) [h : CompactSpace K] : IsCompact (K : Set (G n)) :=
  isCompact_iff_compactSpace.mpr h

lemma closed (K : Subgroup (G n)) [CompactSpace K] : IsClosed (K : Set (G n)) :=
  (compact K).isClosed

lemma compact_of_unitary {K : Subgroup (G n)} (h : K ≤ U n)
    (hc : IsClosed (K : Set (G n))) : CompactSpace K :=
  isCompact_iff_compactSpace.mp ((compact (U n)).of_isClosed_subset hc h)

/-- Conjugation restricted to specified subgroups. -/
def actOn {K L : Subgroup (G n)} (u : G n) (h : ∀ k, act u k ∈ L ↔ k ∈ K) :
    K ≃ₜ* L where
  toFun k := ⟨act u k, (h _).mpr k.property⟩
  invFun l := ⟨act u⁻¹ l, (h _).mp (by rw [act_act_inv]; exact l.property)⟩
  left_inv _ := Subtype.ext (act_inv_act ..)
  right_inv _ := Subtype.ext (act_act_inv ..)
  map_mul' _ _ := Subtype.ext (map_mul (act u) _ _)

@[fun_prop] lemma continuous_val {T : Type*} [TopologicalSpace T] {u : T → G n}
    (hu : Continuous u) : Continuous (fun t => (u t).val) :=
  Units.continuous_val.comp hu

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Compact
