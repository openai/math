module

public import OAI.NumberTheory.Langlands.GField
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Field amplification, integer matrices

Integral inclusions of coordinates times basis elements. Their inverse
up to an integer denominator.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open NumberField Module
open scoped nonZeroDivisors

variable {F K : GField}

abbrev incl (h : F ≤ K) : 𝓞 F →+* 𝓞 K :=
  RingOfIntegers.mapRingHom (GField.incl h)

/-- Inclusion, amplified by a. -/
def tooth (h : F ≤ K) (a : 𝓞 K) : 𝓞 F →+ 𝓞 K :=
  AddMonoidHom.mk' (fun x => incl h x * a) (by simp [add_mul])

lemma tooth_mul (h : F ≤ K) (a : 𝓞 K) (x y : 𝓞 F) :
    tooth h a (x*y) = incl h x * tooth h a y := by
  change incl h (x*y) * a = _
  rw [map_mul,mul_assoc]
  rfl

structure Comb (h : F ≤ K) where
  I : Type
  [finite : Fintype I]
  card : F.d * Nat.card I = K.d
  d : ℕ
  pos : 0 < d
  a : I → 𝓞 K
  b : I → (𝓞 K →+ 𝓞 F)
  diag (i x) : b i (tooth h (a i) x) = d • x
  off {i j} : i ≠ j → ∀ x, b i (tooth h (a j) x) = 0
  total (x) : ∑ i, tooth h (a i) (b i x) = d • x

attribute [instance] Comb.finite

private lemma dent {I : Type} [_root_.Finite I] (y : I → F) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, IsIntegral ℤ (d • y i) := by
  obtain ⟨⟨-,z,hz,rfl⟩,hy⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Algebra.algebraMapSubmonoid (𝓞 F) ℤ⁰) y
  refine ⟨z.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz), fun i => ?_⟩
  obtain ⟨x,hx⟩ := hy i
  have hz : IsIntegral ℤ (z • y i) := by
    change algebraMap (𝓞 F) F x = algebraMap ℤ (𝓞 F) z • y i at hx
    rw [algebraMap_smul] at hx
    rw [← hx]
    exact x.prop
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases abs_choice z with e|e
  · rwa [e]
  rw [e,neg_smul]
  exact hz.neg

private lemma dent_hom {I : Type} [_root_.Finite I] (f : I → (𝓞 K →+ F)) :
    ∃ (d : ℕ) (b : I → (𝓞 K →+ 𝓞 F)), 0 < d ∧ ∀ i x,
      algebraMap (𝓞 F) F (b i x) = d • f i x := by
  let e := RingOfIntegers.basis K
  obtain ⟨d,pos,hy⟩ := dent (Function.uncurry fun i j => f i (e j))
  have h (i x) : IsIntegral ℤ ((d • f i) x) := by
    rw [← e.sum_repr x,map_sum]
    apply IsIntegral.sum
    intro j _
    rw [map_zsmul]
    exact IsIntegral.zsmul (hy (i,j)) _
  exact ⟨d,fun i => RingOfIntegers.restrict_addMonoidHom (d • f i) (h i),
    pos,fun _ _ => rfl⟩

lemma nonempty_comb (h : F ≤ K) : Nonempty (Comb h) := by
  let := (GField.incl h).toAlgebra
  let e := finBasis F K
  obtain ⟨p,hp,ha⟩ := dent (fun i => e i)
  let a i : 𝓞 K := ⟨p • e i,ha i⟩
  let f i : 𝓞 K →+ F :=
    (e.coord i).toAddMonoidHom.comp (algebraMap _ _).toAddMonoidHom
  obtain ⟨q,b,hq,hb⟩ := dent_hom f
  change ∀ i x, algebraMap (𝓞 F) F (b i x) =
    q • e.coord i (algebraMap (𝓞 K) K x) at hb
  have ht (i x) : algebraMap (𝓞 K) K (tooth h (a i) x) =
      p • ((algebraMap (𝓞 F) F x) • e i) := by
    rw [smul_comm,Algebra.smul_def]; rfl
  refine ⟨⟨Fin (finrank F K), by rw [Nat.card_fin]; exact finrank_mul_finrank ..,
    q*p, mul_pos hq hp, a,b, ?_, ?_, ?_⟩⟩
  · intro i x
    apply IsFractionRing.injective (𝓞 F) F
    rw [hb,ht,map_nsmul,map_smul,map_nsmul,mul_smul]
    simp
  · intro i j hij x
    apply IsFractionRing.injective (𝓞 F) F
    rw [hb,ht,map_nsmul,map_smul,map_zero]
    simp [hij.symm]
  intro x
  apply IsFractionRing.injective (𝓞 K) K
  rw [map_sum,map_nsmul,mul_comm q,mul_smul]
  simp_rw [ht,hb,smul_assoc]
  rw [← Finset.smul_sum,← Finset.smul_sum]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
