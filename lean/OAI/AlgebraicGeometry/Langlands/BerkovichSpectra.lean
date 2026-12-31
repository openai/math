module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Berkovich spectra

We distinguish the bounded spectrum `Berk A` of a seminormed ring from
`Analyt K A`, the (possibly unbounded) analytification of an affine
scheme over a normed field. Both use multiplicative seminorms, with
the topology of pointwise convergence.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace OAI.AlgebraicGeometry.Langlands

open Langlands

namespace Berk

variable {A B : Type*}

/-- Pull back a multiplicative seminorm. -/
def _root_.OAI.AlgebraicGeometry.Langlands.MulRingSeminorm.pull [CommRing A] [CommRing B]
    {F : Type*} [FunLike F A B] [RingHomClass F A B] (x : MulRingSeminorm B) (f : F) :
    MulRingSeminorm A where
  toFun a := x (f a)
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by simp
  add_le' := by simpa using fun a b => map_add_le_add x (f a) (f b)
  neg' := by simp

@[simp]
theorem _root_.OAI.AlgebraicGeometry.Langlands.MulRingSeminorm.pull_apply [CommRing A] [CommRing B]
    {F : Type*} [FunLike F A B] [RingHomClass F A B] (x : MulRingSeminorm B) (f : F) (a : A) :
    x.pull f a = x (f a) := rfl

private theorem closed_seminorms [CommRing A] :
    IsClosed (range (DFunLike.coe : MulRingSeminorm A → (A → ℝ))) := by
  have : range (DFunLike.coe : MulRingSeminorm A → (A → ℝ)) =
      {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ a b, f (a * b) = f a * f b) ∧
        (∀ a b, f (a + b) ≤ f a + f b) ∧ (∀ a, f (-a) = f a)} := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨map_zero x, map_one x, map_mul x, map_add_le_add x, map_neg_eq_map x⟩
    · rintro ⟨hz, ho, hm, ha, hn⟩
      exact ⟨{ toFun := f, map_zero' := hz, map_one' := ho, map_mul' := hm, add_le' := ha,
               neg' := hn }, rfl⟩
  rw [this]
  simp only [ofPred_and, ofPred_forall]
  repeat' apply IsClosed.inter
  all_goals repeat' refine isClosed_iInter (fun _ => ?_)
  all_goals first | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

end Berk

/-- Bounded multiplicative seminorms on `A`. -/
structure Berk (A : Type*) [SeminormedCommRing A] extends MulRingSeminorm A where
  le_norm' (a : A) : toMulRingSeminorm a ≤ ‖a‖

namespace Berk

variable {A : Type*} [SeminormedCommRing A]

instance : FunLike (Berk A) A ℝ where
  coe x := x.toMulRingSeminorm
  coe_injective x y h := by
    have h' : x.toMulRingSeminorm = y.toMulRingSeminorm := DFunLike.coe_injective h
    cases x; cases y; cases h'; rfl

instance : MulRingSeminormClass (Berk A) A ℝ where
  map_zero x := x.map_zero'
  map_one x := x.map_one'
  map_mul x := x.map_mul'
  map_add_le_add x := x.add_le'
  map_neg_eq_map x := x.neg'

lemma le_norm (x : Berk A) (a : A) : x a ≤ ‖a‖ := x.le_norm' a

@[ext]
lemma ext {x y : Berk A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h

@[simp]
lemma toMulRingSeminorm_apply (x : Berk A) (a : A) : x.toMulRingSeminorm a = x a := rfl

instance : TopologicalSpace (Berk A) := .induced DFunLike.coe inferInstance

lemma isClosedEmbedding_coe :
    IsClosedEmbedding (DFunLike.coe : Berk A → (A → ℝ)) where
  eq_induced := rfl
  injective := DFunLike.coe_injective
  isClosed_range := by
    have : range (DFunLike.coe : Berk A → (A → ℝ)) =
        range (DFunLike.coe : MulRingSeminorm A → (A → ℝ)) ∩ {f | ∀ a, f a ≤ ‖a‖} := by
      ext f
      constructor
      · rintro ⟨⟨x, h⟩, rfl⟩
        exact ⟨⟨x, rfl⟩, h⟩
      · rintro ⟨⟨x, rfl⟩, h⟩
        exact ⟨⟨x, h⟩, rfl⟩
    rw [this, ofPred_forall]
    exact closed_seminorms.inter
      (isClosed_iInter fun _ => isClosed_le (continuous_apply _) continuous_const)

instance : T2Space (Berk A) := isClosedEmbedding_coe.isEmbedding.t2Space

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Berk A} :
    Continuous f ↔ ∀ a, Continuous (fun x => f x a) :=
  isClosedEmbedding_coe.isInducing.continuous_iff.trans continuous_pi_iff

@[fun_prop]
lemma continuous_eval (a : A) : Continuous (fun x : Berk A => x a) :=
  continuous_iff.mp continuous_id a

instance : CompactSpace (Berk A) where
  isCompact_univ := by
    have : (univ : Set (Berk A)) = DFunLike.coe ⁻¹' {f | ∀ a, f a ∈ Icc 0 ‖a‖} := by
      ext x
      exact iff_of_true (mem_univ x) (fun a => ⟨apply_nonneg x a, x.le_norm a⟩)
    rw [this]
    exact isClosedEmbedding_coe.isCompact_preimage (isCompact_pi_infinite fun _ => isCompact_Icc)

end Berk

/-- Analytification of Spec(`A`) over `K`. -/
structure Analyt (K A : Type*) [NormedField K] [CommRing A] [Algebra K A]
    extends MulRingSeminorm A where
  apply_algebraMap' (a : K) : toMulRingSeminorm (algebraMap K A a) = ‖a‖

namespace Analyt

variable {K A : Type*} [NormedField K] [CommRing A] [Algebra K A]

instance : FunLike (Analyt K A) A ℝ where
  coe x := x.toMulRingSeminorm
  coe_injective x y h := by
    have h' : x.toMulRingSeminorm = y.toMulRingSeminorm := DFunLike.coe_injective h
    cases x; cases y; cases h'; rfl

instance : MulRingSeminormClass (Analyt K A) A ℝ where
  map_zero x := x.map_zero'
  map_one x := x.map_one'
  map_mul x := x.map_mul'
  map_add_le_add x := x.add_le'
  map_neg_eq_map x := x.neg'

@[simp]
lemma apply_algebraMap (x : Analyt K A) (a : K) : x (algebraMap K A a) = ‖a‖ :=
  x.apply_algebraMap' a

@[ext]
lemma ext {x y : Analyt K A} (h : ∀ a, x a = y a) : x = y := DFunLike.ext _ _ h

@[simp]
lemma toMulRingSeminorm_apply (x : Analyt K A) (a : A) : x.toMulRingSeminorm a = x a := rfl

instance : TopologicalSpace (Analyt K A) := .induced DFunLike.coe inferInstance

lemma isClosedEmbedding_coe :
    IsClosedEmbedding (DFunLike.coe : Analyt K A → (A → ℝ)) where
  eq_induced := rfl
  injective := DFunLike.coe_injective
  isClosed_range := by
    have : range (DFunLike.coe : Analyt K A → (A → ℝ)) =
        range (DFunLike.coe : MulRingSeminorm A → (A → ℝ)) ∩
          {f | ∀ a, f (algebraMap K A a) = ‖a‖} := by
      ext f
      constructor
      · rintro ⟨⟨x, h⟩, rfl⟩
        exact ⟨⟨x, rfl⟩, h⟩
      · rintro ⟨⟨x, rfl⟩, h⟩
        exact ⟨⟨x, h⟩, rfl⟩
    rw [this, ofPred_forall]
    exact Berk.closed_seminorms.inter
      (isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const)

instance : T2Space (Analyt K A) := isClosedEmbedding_coe.isEmbedding.t2Space

lemma continuous_iff {X : Type*} [TopologicalSpace X] {f : X → Analyt K A} :
    Continuous f ↔ ∀ a, Continuous (fun x => f x a) :=
  isClosedEmbedding_coe.isInducing.continuous_iff.trans continuous_pi_iff

@[fun_prop]
lemma continuous_eval (a : A) : Continuous (fun x : Analyt K A => x a) :=
  continuous_iff.mp continuous_id a

variable {B : Type*} [CommRing B] [Algebra K B]

/-- Contravariant functoriality of analytification. -/
def pull (f : A →ₐ[K] B) (x : Analyt K B) : Analyt K A where
  toMulRingSeminorm := x.toMulRingSeminorm.pull f
  apply_algebraMap' := by simp

@[simp] lemma pull_apply (f : A →ₐ[K] B) (x : Analyt K B) (a : A) : pull f x a = x (f a) := rfl

@[fun_prop]
lemma continuous_pull (f : A →ₐ[K] B) : Continuous (pull f) :=
  continuous_iff.mpr fun a => continuous_eval (f a)

/-- The point induced by a `K`-rational point. -/
def pt (f : A →ₐ[K] K) : Analyt K A where
  toFun a := ‖f a‖
  map_zero' := by simp
  map_one' := by simp
  map_mul' := by simp
  add_le' := by simpa using fun a b => norm_add_le (f a) (f b)
  neg' := by simp
  apply_algebraMap' := by
    intro a
    change ‖f (algebraMap K A a)‖ = _
    simp

@[simp] lemma pt_apply (f : A →ₐ[K] K) (a : A) : pt f a = ‖f a‖ := rfl

end Analyt

namespace Berk

lemma le_of_pow_bound {r s : ℝ} (hs : 0 ≤ s) (c : ℝ)
    (h : ∀ n : ℕ, 0 < n → r ^ n ≤ c * s ^ n) : r ≤ s := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst s
    simpa using h 1 (by decide)
  by_contra! hr
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max c 1) ((one_lt_div hpos).mpr hr)
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  rw [div_pow] at hn
  exact not_lt.mpr (h n (Nat.pos_of_ne_zero hn0))
    ((lt_div_iff₀ (pow_pos hpos _)).mp ((le_max_left ..).trans_lt hn))

variable {A B : Type*} [SeminormedCommRing A] [SeminormedCommRing B]

lemma lipschitz (x : Berk A) : LipschitzWith 1 x := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  simpa [Real.dist_eq, dist_eq_norm_sub] using (abs_sub_map_le_sub x a b).trans (x.le_norm _)

/-- It suffices that the seminorm be bounded up to constant. -/
def ofBounded (x : MulRingSeminorm A) (h : ∃ C : ℝ, ∀ a, x a ≤ C * ‖a‖) : Berk A where
  toMulRingSeminorm := x
  le_norm' a := by
    obtain ⟨C, hC⟩ := h
    apply le_of_pow_bound (norm_nonneg _) (max C 0)
    intro n hn
    rw [← map_pow]
    exact (hC _).trans (mul_le_mul (le_max_left ..) (norm_pow_le' a hn)
      (norm_nonneg _) (le_max_right ..))

/-- Contravariant functoriality of bounded spectrum. -/
def pull {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F)
    (h : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C * ‖a‖) (x : Berk B) : Berk A :=
  ofBounded (x.toMulRingSeminorm.pull f) (h.imp fun _ hc a => (x.le_norm _).trans (hc a))

section
variable {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F)
  (h : ∃ C : ℝ, ∀ a, ‖f a‖ ≤ C * ‖a‖)

@[simp]
lemma pull_apply (x : Berk B) (a : A) : pull f h x a = x (f a) := rfl

@[fun_prop]
lemma continuous_pull : Continuous (pull f h) :=
  continuous_iff.mpr fun a => continuous_eval (f a)

lemma pull_injective (hd : DenseRange f) : Function.Injective (pull f h) := by
  intro x y he
  apply DFunLike.coe_injective
  apply hd.equalizer x.lipschitz.continuous y.lipschitz.continuous
  exact congrArg DFunLike.coe he

end

section
variable (K : Type*) [NormedField K]

/-- The field norm defines the unique point. -/
def ofField : Berk K where
  toFun := norm
  map_zero' := norm_zero
  map_one' := norm_one
  map_mul' := norm_mul
  add_le' := norm_add_le
  neg' := norm_neg
  le_norm' _ := le_rfl

lemma eq_norm (x : Berk K) (a : K) : x a = ‖a‖ := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  refine le_antisymm (x.le_norm a) ?_
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have : 1 ≤ x a * ‖a⁻¹‖ := calc
    _ = x a * x a⁻¹ := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (x.le_norm _) (apply_nonneg x a)
  rwa [norm_inv, ← div_eq_mul_inv, one_le_div hp] at this

instance : Unique (Berk K) := ⟨⟨ofField K⟩, fun x => ext (eq_norm K x)⟩

variable [NormedAlgebra K A]

@[simp]
lemma apply_algebraMap (x : Berk A) (a : K) : x (algebraMap K A a) = ‖a‖ := by
  have hb : ∃ C : ℝ, ∀ a, ‖algebraMap K A a‖ ≤ C * ‖a‖ :=
    ⟨‖(1 : A)‖, fun a => by rw [norm_algebraMap, mul_comm]⟩
  exact eq_norm K (pull _ hb x) a

/-- Map to analytification, forgetting boundedness on `A`. -/
def analyt (x : Berk A) : Analyt K A := ⟨x.toMulRingSeminorm, x.apply_algebraMap K⟩

@[simp] lemma analyt_apply (x : Berk A) (a : A) : x.analyt K a = x a := rfl

@[fun_prop] lemma continuous_analyt : Continuous (analyt K (A := A)) :=
  Analyt.continuous_iff.mpr continuous_eval

lemma isClosedEmbedding_analyt : IsClosedEmbedding (analyt K (A := A)) :=
  (continuous_analyt K).isClosedEmbedding fun _ _ h =>
    DFunLike.coe_injective (congrArg (DFunLike.coe (F := Analyt K A)) h)

end

end Berk
end OAI.AlgebraicGeometry.Langlands
