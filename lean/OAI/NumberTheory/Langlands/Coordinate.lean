module

public import OAI.NumberTheory.Langlands.QuotientPoint

/-! # Coordinate quotient bundles -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands
open Module Submodule

variable {R S : Type} [CommRing R] [CommRing S]
variable {M N I : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

lemma mem_span_basis {b : Basis I R M} {K : Set I} {v : M} :
    v ∈ span R (b '' K) ↔ ∀ i, i ∉ K → b.repr v i = 0 := by
  rw [b.mem_span_image]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff]
  exact forall_congr' fun _ => not_imp_comm

lemma spanMap_span_image {σ : R →+* S} {f : M →ₛₗ[σ] N}
    {b : I → M} {c : I → N} (h : ∀ i, f (b i) = c i) (K : Set I) :
    spanMap f (span R (b '' K)) = span S (c '' K) := by
  apply le_antisymm
  · rw [spanMap_le, span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, mem_comap, h]
    exact subset_span ⟨_, hi, rfl⟩
  · rw [span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [← h, SetLike.mem_coe]
    exact mem_spanMap (subset_span ⟨_, hi, rfl⟩)

variable [Finite I] (b : Basis I R M) (K : Set I)

/-- Coordinates complementary to K. -/
def coordQuot :
    (M ⧸ span R (b '' K)) ≃ₗ[R] ({i // i ∉ K} → R) := by
  let f := LinearMap.pi (fun i : {i // i ∉ K} => b.coord i)
  refine (quotEquivOfEq _ _ ?_).trans (f.quotKerEquivOfSurjective ?_)
  · ext v
    rw [mem_span_basis, LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  · intro y
    obtain ⟨v, hv⟩ := b.equivFun.surjective (Function.extend Subtype.val y 0)
    refine ⟨v, funext fun i => ?_⟩
    exact (congrFun hv i.val).trans (Subtype.val_injective.extend_apply ..)

lemma coordQuot_mk (v : M) (i : {i // i ∉ K}) :
    coordQuot b K (Submodule.Quotient.mk v) i = b.repr v i := rfl

lemma hasRank_quot_span_basis :
    HasRank R (M ⧸ span R (b '' K)) (Nat.card {i // i ∉ K}) :=
  (HasRank.pi ..).equiv (coordQuot b K).symm

/-- Coordinate quotient, keeping coordinates outside K. -/
def QuotientPoint.coordinate : QuotientPoint R M (Nat.card {i // i ∉ K}) :=
  ⟨_, hasRank_quot_span_basis b K⟩

lemma QuotientPoint.map_coordinate {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (hf : IsBC f) (c : Basis I S N) (h : ∀ i, f (b i) = c i) :
    map hf (coordinate b K) = coordinate c K :=
  QuotientPoint.ext (spanMap_span_image h K)

end OAI.NumberTheory.Langlands
