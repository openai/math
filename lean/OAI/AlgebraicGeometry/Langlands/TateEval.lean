module

public import OAI.AlgebraicGeometry.Langlands.TateAlg.Tate
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.UniformRing

/-!
# Evaluation in strict Tate algebras
-/

@[expose] public section

noncomputable section

open Topology Filter

namespace OAI.AlgebraicGeometry.Langlands

/-- Power-bounded in a seminormed ring. -/
def PowerBounded {A : Type*} [SeminormedRing A] (a : A) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ‖a ^ n‖ ≤ C

namespace TateAlg

instance {σ A : Type*} [NormedCommRing A] [IsUltrametricDist A] :
    ContinuousSMul A (TateAlg σ A) := by
  have : Isometry (algebraMap A (TateAlg σ A)) :=
    Isometry.of_dist_eq (by simp [dist_eq_norm_sub, ← map_sub])
  constructor
  simp only [Algebra.smul_def]
  exact (this.continuous.comp continuous_fst).mul continuous_snd

variable {σ A B : Type*} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing B]

omit [IsUltrametricDist A] in
private lemma exists_extend [CompleteSpace B] {R : Type*} [Ring R]
    (i : R →+* A) (hi : DenseRange i) (f : R →+* B)
    (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖i x‖) :
    ∃ g : A →+* B, Continuous g ∧ ∀ x, g (i x) = f x := by
  let := PseudoMetricSpace.induced i inferInstance
  have hui : IsUniformInducing i := ⟨rfl⟩
  obtain ⟨C, hC⟩ := hf
  have hu : UniformContinuous f := by
    suffices LipschitzWith C.toNNReal f from this.uniformContinuous
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist _ _ ≤ _ * dist (i x) (i y)
    simp only [dist_eq_norm_sub, ← map_sub]
    exact (hC _).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  exact ⟨IsDenseInducing.extendRingHom hui hi hu,
    (uniformContinuous_uniformly_extend hui hi hu).continuous,
    (hui.isDenseInducing hi).extend_eq hu.continuous⟩

lemma ofPoly_C (a : A) :
    ofPoly (MvPolynomial.C a) = algebraMap A (TateAlg σ A) a :=
  ofPoly.commutes _

variable {R : Type*} [CommSemiring R] [Algebra R A] [Algebra R B]

lemma algHom_ext {f g : TateAlg σ A →ₐ[R] B} (hf : Continuous f) (hg : Continuous g)
    (hC : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a)) (hX : ∀ i, f (X i) = g (X i)) :
    f = g := by
  have : f.toRingHom.comp ofPoly.toRingHom = g.toRingHom.comp ofPoly.toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simpa [ofPoly_C] using hC a) hX
  exact DFunLike.coe_injective
    (denseRange_ofPoly.equalizer hf hg (congrArg DFunLike.coe this))

private lemma mul_prod_le {ι : Type*} (b : B) (x : ι → B) (s : Finset ι) :
    ‖b * ∏ i ∈ s, x i‖ ≤ ‖b‖ * ∏ i ∈ s, ‖x i‖ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_left_comm, mul_left_comm ‖b‖]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

variable [IsUltrametricDist B] (f : A →ₐ[R] B) (x : σ → B)

private lemma eval₂Hom_bound (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (a : A) (d : σ →₀ ℕ),
      ‖f a * (d.prod fun i k => x i ^ k)‖ ≤ C * ‖a‖)
    (p : MvPolynomial σ A) :
    ‖MvPolynomial.eval₂Hom f.toRingHom x p‖ ≤ C * ‖ofPoly p‖ := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hC (norm_nonneg _)) fun d _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  exact (h _ _).trans (mul_le_mul_of_nonneg_left ((ofPoly p).norm_coeff_le d) hC)

variable (hf : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C * ‖a‖) (hx : ∀ i, PowerBounded (x i))
          [Finite σ] [CompleteSpace B]

include hf hx in
lemma exists_aeval :
    ∃ g : TateAlg σ A →ₐ[R] B, Continuous g ∧
      ∀ p, g (ofPoly p) = MvPolynomial.eval₂Hom f.toRingHom x p := by
  have hb : ∃ C : ℝ, ∀ p, ‖MvPolynomial.eval₂Hom f.toRingHom x p‖ ≤ C * ‖ofPoly p‖ := by
    let := Fintype.ofFinite σ
    obtain ⟨C, hC⟩ := hf
    choose D hD using hx
    have hD0 (i : σ) : 0 ≤ D i := (norm_nonneg _).trans (hD i 0)
    refine ⟨max C 0 * ∏ i, D i, eval₂Hom_bound _ _ _
      (mul_nonneg (le_max_right ..) (Finset.prod_nonneg (fun i _ => hD0 i))) ?_⟩
    intro a d
    rw [Finsupp.prod_fintype _ _ (by simp), mul_right_comm (max C 0)]
    refine (mul_prod_le ..).trans <| mul_le_mul ?_
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hD i _))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      (mul_nonneg (le_max_right ..) (norm_nonneg _))
    exact (hC a).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  obtain ⟨g, hg, h⟩ := exists_extend ofPoly.toRingHom denseRange_ofPoly _ hb
  change ∀ p, g (ofPoly p) = _ at h
  refine ⟨{ g with commutes' := ?_ }, hg, h⟩
  intro r
  change g _ = _
  rw [IsScalarTower.algebraMap_apply R A, ← ofPoly_C, h, MvPolynomial.eval₂Hom_C]
  exact f.commutes _

/-- Evaluation of strict series given bounded coefficients map and a finite
family of power-bounded elements as images of variables. -/
def aeval : TateAlg σ A →ₐ[R] B := (exists_aeval f x hf hx).choose

@[fun_prop]
lemma continuous_aeval : Continuous (aeval f x hf hx) :=
  (exists_aeval f x hf hx).choose_spec.1

lemma aeval_ofPoly (p : MvPolynomial σ A) :
    aeval f x hf hx (ofPoly p) = MvPolynomial.eval₂Hom f.toRingHom x p :=
  (exists_aeval f x hf hx).choose_spec.2 p

@[simp]
lemma aeval_algebraMap (a : A) : aeval f x hf hx (algebraMap A _ a) = f a := by
  rw [← ofPoly_C, aeval_ofPoly, MvPolynomial.eval₂Hom_C]; rfl

@[simp]
lemma aeval_X (i : σ) : aeval f x hf hx (X i) = x i := by
  rw [X, aeval_ofPoly]
  simp

lemma norm_aeval_bound (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ a, ‖f a‖ ≤ C * ‖a‖) (h : ∀ i, ‖x i‖ ≤ 1) (g : TateAlg σ A) :
    ‖aeval f x hf hx g‖ ≤ C * ‖g‖ := by
  refine denseRange_ofPoly.induction_on g
    (isClosed_le (continuous_aeval ..).norm (continuous_const.mul continuous_norm)) ?_
  intro p
  rw [aeval_ofPoly]
  refine eval₂Hom_bound _ _ _ hC ?_ _
  intro a d
  refine (mul_prod_le ..).trans <| (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hc a)
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
  exact (norm_pow_le' _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).trans
    (pow_le_one₀ (norm_nonneg _) (h i))

end TateAlg

namespace PowerBounded

lemma of_norm_le_one {A : Type*} [SeminormedRing A] {a : A} (h : ‖a‖ ≤ 1) : PowerBounded a := by
  refine ⟨max 1 ‖(1 : A)‖, fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  exact (norm_pow_le' _ hn).trans ((pow_le_one₀ (norm_nonneg _) h).trans (le_max_left ..))

lemma map {A B : Type*} [SeminormedRing A] [SeminormedRing B]
    {a : A} (ha : PowerBounded a)
    {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F)
    (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖) : PowerBounded (f a) := by
  obtain ⟨D, hD⟩ := ha
  obtain ⟨C, hC⟩ := hf
  refine ⟨max C 0 * D, fun n => ?_⟩
  rw [← map_pow]
  exact (hC _).trans (mul_le_mul (le_max_left ..) (hD n) (norm_nonneg _) (le_max_right ..))

end PowerBounded

namespace TateAlg

variable {σ A : Type*} [NormedCommRing A] [IsUltrametricDist A]

lemma X_pow_eq_monomial (i : σ) (n : ℕ) :
    X (A := A) i ^ n = monomial (Finsupp.single i n) 1 := by
  rw [X, ← map_pow, MvPolynomial.X_pow_eq_monomial, ofPoly_monomial]

lemma powerBounded_X (i : σ) : PowerBounded (X (A := A) i) :=
  ⟨‖(1 : A)‖, fun _ => by rw [X_pow_eq_monomial, norm_monomial]⟩

lemma bound_algebraMap :
    ∃ C : ℝ, ∀ a, ‖algebraMap A (TateAlg σ A) a‖ ≤ C * ‖a‖ :=
  ⟨1, fun a => by simp⟩

variable (K : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra K A] [Finite σ] [CompleteSpace A]
    (x : σ → A) (hx : ∀ i, PowerBounded (x i))

/-- Evaluation of strict series over a field. -/
def eval : TateAlg σ K →ₐ[K] A :=
  aeval (Algebra.ofId K A) x ⟨‖(1 : A)‖, fun c => by
    rw [Algebra.ofId_apply, _root_.norm_algebraMap, mul_comm]⟩ hx

@[simp] lemma eval_X (i : σ) : eval K x hx (X i) = x i := aeval_X ..

@[fun_prop]
lemma continuous_eval : Continuous (eval K x hx) := continuous_aeval ..

lemma norm_eval_le [NormOneClass A] (h : ∀ i, ‖x i‖ ≤ 1) (g : TateAlg σ K) :
    ‖eval K x hx g‖ ≤ ‖g‖ := by
  exact (norm_aeval_bound _ _ _ _ 1 zero_le_one (by simp) h g).trans (one_mul _).le

end TateAlg
end OAI.AlgebraicGeometry.Langlands
