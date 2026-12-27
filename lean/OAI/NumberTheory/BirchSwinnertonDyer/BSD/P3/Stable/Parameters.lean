module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible

/-!
# Common parameters in the stable argument
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Raw P4 Common

/-- In the stable range for degree k. (Some uses could allow a smaller block.) -/
structure Room (C : Context) (J : Finset ℝ) (k : ℤ) : Prop where
  live : (J : Set ℝ) ⊆ C.model.axes
  ten : 10 ≤ J.card
  le : k + 3 ≤ J.card

/-- Standing primary coefficient hypothesis. -/
structure PrimaryAt (p : Nat.Primes) {S : Finset Nat.Primes} (M : FRep (GalS ℚ S)) : Prop where
  mem : p ∈ S
  two : ⟨2,Nat.prime_two⟩ ∈ S
  primary : Admissible {p} M.obj


variable {C : Context} {J K : Finset ℝ} {i j : ℤ}

lemma Room.lower (h : Room C J i) (e : j ≤ i) : Room C J j :=
  ⟨h.live,h.ten,(by have := h.le; omega)⟩

lemma Room.low (h : Room C J i) (e : j ≤ 7) : Room C J j :=
  ⟨h.live,h.ten,(by have := h.ten; omega)⟩

lemma Room.mono (h : Room C J i) (e : J ⊆ K) (k : (K : Set ℝ) ⊆ C.model.axes) :
    Room C K i :=
  have le := Finset.card_le_card e
  ⟨k,h.ten.trans le,h.le.trans (by omega)⟩

lemma Room.union (h : Room C J i) (k : (K : Set ℝ) ⊆ C.model.axes) :
    Room C (J ∪ K) i :=
  h.mono Finset.subset_union_left (by simpa using Set.union_subset h.live k)

section

variable (C)

lemma fresh_axes (J : Finset ℝ) (n : ℕ) :
    ∃ K : Finset ℝ, (K : Set ℝ) ⊆ C.model.axes ∧ Disjoint J K ∧ K.card = n := by
  obtain ⟨K,k,e⟩ := (C.model.infinite_axes.sdiff J.finite_toSet).exists_subset_card_eq n
  exact ⟨K,fun _ h => (k h).1, Finset.disjoint_left.mpr fun _ j h => (k h).2 j,e⟩

lemma fresh_room (J : Finset ℝ) (i : ℤ) : ∃ K, Room C K i ∧ Disjoint J K :=
  let ⟨K,k,d,e⟩ := fresh_axes C J (max 10 (i+3).toNat)
  ⟨K,⟨k,by omega,by omega⟩,d⟩

lemma exists_room (i : ℤ) : ∃ J, Room C J i :=
  let ⟨K,h,_⟩ := fresh_room C ∅ i
  ⟨K,h⟩

def bulk (i : ℤ) : Finset ℝ := (exists_room C i).choose

lemma room_bulk (i : ℤ) : Room C (bulk C i) i :=
  (exists_room C i).choose_spec

end

variable {p : Nat.Primes} {S T U : Finset Nat.Primes}

abbrev inflateRep (h : S ⊆ T) (M : FRep (GalS ℚ S)) : FRep (GalS ℚ T) :=
  M.res (GalS.transition ℚ h)

lemma inflateRep_refl (M : FRep (GalS ℚ S)) :
    inflateRep (Finset.Subset.refl S) M = M := by
  unfold inflateRep GalS.transition
  rw [GalRam.transition_refl]
  rfl

lemma inflateRep_trans (h : S ⊆ T) (g : T ⊆ U) (M : FRep (GalS ℚ S)) :
    inflateRep g (inflateRep h M) = inflateRep (h.trans g) M := by
  have e : (GalS.transition ℚ (h.trans g)) = (GalS.transition ℚ h).comp (GalS.transition ℚ g) :=
    GalRam.transition_trans ℚ h g
  unfold inflateRep
  rw [e]
  rfl

lemma PrimaryAt.inflate {M : FRep (GalS ℚ S)} (h : PrimaryAt p M) (e : S ⊆ T) :
    PrimaryAt p (inflateRep e M) :=
  ⟨e h.mem,e h.two,h.primary⟩

lemma PrimaryAt.admissible {M : FRep (GalS ℚ S)} (h : PrimaryAt p M) :
    Admissible S M.obj :=
  h.primary.mono (Finset.singleton_subset_iff.mpr h.mem)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
