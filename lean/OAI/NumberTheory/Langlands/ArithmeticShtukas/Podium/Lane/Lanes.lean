module

public import Mathlib.Data.Set.Finite.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Layout

/-!
# Lanes

Stationary routing plan. Regular seed/test lane convention of the global
warehouse. The first squeeze fills the regular seed bank; the second is
for passing through the cache (where both seed and tester regions fit
inside the regular seed bank). Joint seeds can use a gap; the core singleton
lane remains available as a bank even under iteration.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open Galley

namespace Lane
open Set

def seed : Set ℕ := {n | n % 3 = 0}
def test : Set ℕ := {n | n % 3 = 1}
def M : ℕ ↪ ℕ := ⟨fun n => 3*n, fun n m (h : 3*n = 3*m) => by omega⟩
def core : Set ℕ := {0}

lemma core_nonempty : core.Nonempty := ⟨0, rfl⟩
lemma fixed : EqOn M id core := fun n (h : n = 0) => h ▸ rfl

abbrev boost := M.trans M
abbrev hold := M '' seed
abbrev cacheSeed := boost '' seed
abbrev cacheTest := boost '' test
abbrev gap := M '' test
abbrev gapX := M '' ((seed ∪ test)ᶜ)

lemma range_M : range M = seed := by
  ext n
  change (∃ i, 3*i = n) ↔ n % 3 = 0
  exact ⟨by rintro ⟨i,rfl⟩; omega, fun h => ⟨n/3, by omega⟩⟩

lemma range_boost : range boost = hold := by
  change range (M ∘ M) = M '' seed
  rw [range_comp, range_M]

lemma seed_infinite : seed.Infinite := range_M ▸ infinite_range_of_injective M.injective

lemma test_infinite : test.Infinite :=
  (infinite_range_of_injective (f := fun n : ℕ => 3*n+1)
    (fun _ _ (h : 3*_+1 = 3*_+1) => by omega)).mono (by rintro _ ⟨n, rfl⟩; change (3*n+1)%3=1; omega)

lemma room_infinite : Set.Infinite ((seed ∪ test)ᶜ) :=
  (infinite_range_of_injective (f := fun n : ℕ => 3*n+2)
    (fun _ _ (h : 3*_+2 = 3*_+2) => by omega)).mono (by
      rintro _ ⟨n, rfl⟩
      change ¬((3*n+2)%3=0 ∨ (3*n+2)%3=1)
      omega)

lemma disjoint : Disjoint seed test :=
  disjoint_left.mpr fun n (a : n % 3 = 0) (b : n % 3 = 1) => by omega

lemma cacheSeed_infinite : cacheSeed.Infinite := seed_infinite.image boost.injective.injOn
lemma cacheTest_infinite : cacheTest.Infinite := test_infinite.image boost.injective.injOn
lemma hold_infinite : hold.Infinite := seed_infinite.image M.injective.injOn
lemma gap_infinite : gap.Infinite := test_infinite.image M.injective.injOn
lemma gapX_infinite : gapX.Infinite := room_infinite.image M.injective.injOn

lemma cacheSeed_hold : cacheSeed ⊆ hold := (image_subset_range ..).trans (le_of_eq range_boost)
lemma cacheTest_hold : cacheTest ⊆ hold := (image_subset_range ..).trans (le_of_eq range_boost)
lemma hold_seed : hold ⊆ seed := (image_subset_range ..).trans (le_of_eq range_M)
lemma gap_seed : gap ⊆ seed := (image_subset_range ..).trans (le_of_eq range_M)
lemma gapX_seed : gapX ⊆ seed := (image_subset_range ..).trans (le_of_eq range_M)

lemma cache_disjoint : Disjoint cacheSeed cacheTest := disjoint_image_of_injective boost.injective disjoint
lemma hold_gap : Disjoint hold gap := disjoint_image_of_injective M.injective disjoint
lemma hold_gapX : Disjoint hold gapX :=
  disjoint_image_of_injective M.injective (disjoint_compl_right.mono_left subset_union_left)
lemma gap_gapX : Disjoint gap gapX :=
  disjoint_image_of_injective M.injective (disjoint_compl_right.mono_left subset_union_right)

lemma within_room {a b : Set ℕ} (ha : a ⊆ seed) (hb : b ⊆ seed) : Set.Infinite ((a ∪ b)ᶜ) :=
  test_infinite.mono fun _ hn h => disjoint_left.mp disjoint (union_subset ha hb h) hn

end Lane
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
