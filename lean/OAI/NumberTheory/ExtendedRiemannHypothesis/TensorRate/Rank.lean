module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Spectrum
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Bounding by rank

Uses `Raw.format` of the tensor price shared-label calculus.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X : Type} [Field K]

open TensorClass

namespace Point

variable (φ : Point K S)

lemma res {x y} (h : x.Res y) : φ y ≤ φ x := φ.2.res h

def toMonoid : Obj K S →*₀ ℝ where
  toFun := φ
  map_mul' := φ.2.mul
  map_zero' := φ.2.zero
  map_one' := φ.2.one

lemma mul (x y) : φ (x*y) = φ x * φ y := φ.2.mul x y

lemma pow (x) (n : ℕ) : φ (x^n) = φ x ^ n := map_pow φ.toMonoid x n

lemma nonneg (x) : 0 ≤ φ x := φ.2.nonneg x

lemma one_le {x} (h : x ≠ 0) : 1 ≤ φ x := by rw [← φ.2.one]; exact φ.res (.one h)

lemma pos {x} (h : x ≠ 0) : 0 < φ x := lt_of_lt_of_le zero_lt_one (φ.one_le h)

variable [Finite S] [Nonempty S]

lemma exists_value : ∃ f : TensorClass K S →+* ℝ, (∀ x, f (tensorClass x) = φ x) := by
  obtain ⟨g,h,_⟩ := (point_iff TensorClass.ops _).mp φ.2
  exact ⟨NNReal.toRealHom.comp g, fun x => (h x).symm⟩

def value : TensorClass K S →+* ℝ := φ.exists_value.choose

lemma value_tensorClass (x) : φ.value (tensorClass x) = φ x := φ.exists_value.choose_spec _

lemma monotone : Monotone φ.value := by
  intro x y
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨y,rfl⟩ := tensorClass_onto y
  rw [value_tensorClass,value_tensorClass,tensorClass_le]
  exact φ.res

lemma diag (X : Type) [Fintype X] :
    φ (Raw.label K id X).obj = Fintype.card X := by
  rw [← value_tensorClass,TensorClass.diag,map_natCast]

lemma bit : φ (coin K S) = 2 := by
  rw [coin, φ.diag]; norm_num

end Point

variable [Finite S] [Nonempty S]

lemma tensorClass_le_sum [Finite X] (L : Layout S X) (t : X → K) [Fintype J] (x : J → TensorClass K S) :
    tensorClass (Raw.of L t).obj ≤ ∑ j, x j ↔
      ∃ u : J → X → K, t = ∑ j, u j ∧ ∀ j, tensorClass (Raw.of L (u j)).obj ≤ x j := by
  open scoped Pointwise in
    change t ∈ down L (∑ j, x j) ↔ _
  rw [down_sum, Set.mem_fintype_sum]
  exact exists_congr fun u => by rw [exists_prop, and_comm, eq_comm]; rfl

lemma tensorClass_le_card {x : TensorClass K S} (m n : ℕ) (h : m ≤ n) (hx : x ≤ m) : x ≤ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.cast_add]
  exact le_trans hx (le_add_of_nonneg_right (TensorClass.nonneg _))

lemma exists_nat_bound (x : TensorClass K S) : ∃ n : ℕ, x ≤ n := by
  obtain ⟨x,rfl⟩ := tensorClass_onto x
  obtain ⟨r,rfl⟩ := x.exists_rep
  by_cases z : r.obj = 0
  · exact ⟨0, by rw [z, tensorClass_zero,Nat.cast_zero]⟩
  let := Fintype.ofFinite r.X
  have : Nonempty r.X := (Raw.exists_ne z).nonempty
  refine ⟨Fintype.card r.X, ?_⟩
  rw [← diag,tensorClass_le]
  exact r.format id (by simp)

lemma rank_iff (x : Obj K S) (n : ℕ) : tensorRank x ≤ n ↔ tensorClass x ≤ n := by
  simp only [tensorRank,← tensorClass_le,diag_fin]
  have ne : {n : ℕ | tensorClass x ≤ n}.Nonempty := exists_nat_bound (tensorClass x)
  exact ⟨fun h => tensorClass_le_card _ _ h (Nat.sInf_mem ne), fun h => Nat.sInf_le h⟩

lemma Point.le_rank (φ : Point K S) (x) : φ x ≤ tensorRank x := by
  simpa only [Point.value_tensorClass,map_natCast] using φ.monotone ((rank_iff x _).mp le_rfl)

theorem rankBounds : RankBounds := by
  intro K S _ _ _
  exact {
    zero := Nat.eq_zero_of_le_zero ((rank_iff ..).mpr (by rw [tensorClass_zero,Nat.cast_zero]))
    res := fun x n => by rw [rank_iff,← tensorClass_le,diag_fin]
    decomp := by
      intro X _ L t n
      simpa only [rank_iff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_one, pure_iff] using tensorClass_le_sum L t (fun _ : Fin n => 1)
    bounds := fun φ x => ⟨φ.one_le,φ.le_rank x⟩
    pure := by
      intro φ X _ L t ht hne
      rw [← Point.value_tensorClass, pure_tensorClass L t ht hne,map_one]
  }

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
