module

public import OAI.NumberTheory.Langlands.FlagPoint.AlgebraBasic
public import OAI.NumberTheory.Langlands.FlagShape.Level
public import OAI.NumberTheory.Langlands.Coordinate

/-! # Split flags -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FlagPoint
open Module Submodule FlagShape

variable {R S : Type} [CommRing R] [CommRing S]
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
variable {m : ℕ} {w : Fin m → ℕ} {J : Type} [Fintype J]

variable (b : Basis J R M) (l : Level w J)

/-- Coordinate flag in basis b. -/
def split : FlagPoint R M w where
  F v := span R (b '' {j | v.val ≤ (l.level j).val})
  anti _ _ h := span_mono (Set.image_mono (fun _ hj => Nat.le_trans h hj))
  zero := by simp [b.span_eq]
  last := by
    ext v
    simp [show {j | m ≤ (l.level j).val} = (∅ : Set J) by ext j; simp]
  hasRank v := by
    have h := hasRank_quot_span_basis b {j | v.val ≤ (l.level j).val}
    simpa [Nat.card_eq_fintype_card, l.card_lt] using h

lemma map_split {σ : R →+* S} {f : M →ₛₗ[σ] N}
    (hf : IsBC f) (c : Basis J S N) (h : ∀ j, f (b j) = c j) :
    map hf (split b l) = split c l :=
  FlagPoint.ext <| funext fun _ => spanMap_span_image h _

lemma split_mem {v : Fin (m+1)} {u : M} :
    u ∈ (split b l).F v ↔ ∀ j, (l.level j).val < v.val → b.repr u j = 0 := by
  unfold split
  simp [mem_span_basis]

lemma split_basis_mem {v : Fin (m+1)} {j : J} (h : v.val ≤ (l.level j).val) :
    b j ∈ (split b l).F v :=
  subset_span ⟨j,h,rfl⟩

lemma split_basis_mem_iff [Nontrivial R] {v : Fin (m+1)} {j : J} :
    b j ∈ (split b l).F v ↔ v.val ≤ (l.level j).val :=
  b.self_mem_span_image

lemma split_injective [Nontrivial R] : Function.Injective (split (w := w) b) := by
  intro l l' h
  ext j
  apply le_antisymm
  · exact (split_basis_mem_iff b l' (v := (l.level j).castSucc)).mp
      (h ▸ split_basis_mem _ _ le_rfl)
  · exact (split_basis_mem_iff b l (v := (l'.level j).castSucc)).mp
      (h.symm ▸ split_basis_mem _ _ le_rfl)

end OAI.NumberTheory.Langlands.FlagPoint
