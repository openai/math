module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.View
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename

/-!
# Reading finite stages

Prefix exposures for a star system after realization and before completion.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open CategoryTheory Limits P3.Stars P4.Rope

variable {ι : Type} {k : Schedule ι} {P : Config}

namespace Track

variable (t : Track k) {I : Finset ℕ}

def place (A : Test P) (n : ℕ) : Venue k where
  toAster := A.val.rename t.seq
  live := t.live A.val.face
  n := n

lemma place_le (A B : Test P) (m n : ℕ) :
    (t.place A m).toAster ≤ (t.place B n).toAster ↔ A ≤ B :=
  Aster.rename_le_rename ..

lemma here (hs : k.span = 5 * P.T) (A : Test P) (n) (e : A.val.face = I) :
    t.At I (t.place A n) := by
  subst I
  refine ⟨rfl, ?_, fun i => A.val.rename_wind_of_notMem t.seq⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := A.val.exists_of_rename_leaf t.seq hi
  change ShortWind _ ((A.val.rename t.seq).wind (t.seq j))
  rw [Aster.rename_wind,hs]
  exact A.property.2 j hj

lemma tiny_place (A : Test P) (n) (h : Tiny A.val) :
    Tiny (t.place A n).toAster := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := A.val.exists_of_rename_leaf t.seq hi
  change ShortWind _ ((A.val.rename t.seq).wind (t.seq j))
  rw [Aster.rename_wind]
  exact h j hj

lemma place_inj {A B : Test P} {m n} (e : t.place A m = t.place B n) :
    A = B ∧ m = n := by
  have e' : A.val.rename t.seq = B.val.rename t.seq := congrArg Venue.toAster e
  refine ⟨Subtype.ext (Aster.ext (Finset.map_injective t.seq (congrArg Aster.face e'))
    (t.seq.injective (congrArg Aster.root e')) ?_), congrArg Venue.n e⟩
  funext i
  rw [← A.val.rename_wind t.seq i,← B.val.rename_wind t.seq i,e']

lemma exists_place (hs : k.span = 5 * P.T) {S} (a : t.At I S) :
    ∃ (A : Test P) (n : ℕ), A.val.face = I ∧ t.place A n = S := by
  have sub : (S.face : Set ι) ⊆ Set.range t.seq := by
    rw [a.face]
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact ⟨j,rfl⟩
  let B := S.toAster.pull t.seq sub
  have mask : B.rename t.seq = S.toAster := by
    refine Aster.ext (S.map_pull_face t.seq sub) (S.pull_root t.seq sub) ?_
    funext i
    by_cases h : i ∈ Set.range t.seq
    · obtain ⟨j,rfl⟩ := h
      exact B.rename_wind _ _
    · exact (B.rename_wind_of_notMem t.seq h).trans (a.junk _ h).symm
  have p : short P B := by
    refine ⟨⟨Set.subset_univ _,fun i => ⟨B.wind i (),rfl⟩⟩,fun i hi => ?_⟩
    rw [← hs, ← B.rename_wind t.seq, mask]
    apply a.short
    rw [← mask, Aster.rename_leaf]
    exact hi
  refine ⟨⟨B,p⟩, S.n, Finset.map_injective t.seq ((S.map_pull_face _ sub).trans a.face), ?_⟩
  suffices ∀ S T : Venue k, S.toAster = T.toAster → S.n = T.n → S = T from this _ _ mask rfl
  rintro ⟨⟩ ⟨⟩ rfl rfl; rfl

lemma often {C : Type*} [Category* C]
    (L : Ledger k C) (hs : k.span = 5 * P.T) {A B : Test P} (e : A ≤ B) (n) :
    ∀ᶠ m in Filter.atTop, L.admits (t.place A m) (t.place B n) :=
  L.often ((t.here hs A 0 rfl).turn (t.here hs B n rfl) ((t.place_le ..).mpr e))

end Track

variable {t : Track k}
variable {D E : Type*} [Category* D] [Category* E]

/-- Prefix read-write pairs on a star system. -/
structure Exposure (L : Ledger k D) (t : Track k) (X : Test P ⥤ D) where
  span : k.span = 5 * P.T
  read (A n) : X.obj A ⟶ L.star (t.place A n)
  write (A n) : L.star (t.place A n) ⟶ X.obj A
  split (A n) : write A n ≫ read A n = 𝟙 _
  square {A B} (f : A ⟶ B) {m n}
      (r : L.admits (t.place A m) (t.place B n)) :
    read A m ≫ L.step r = X.map f ≫ read B n

namespace Exposure

attribute [reassoc] split square

section
variable {L : Ledger k D} {X : Test P ⥤ D} (x : Exposure L t X)

def mark (A) (n : ℕ) : X.obj A ⟶ X.obj A :=
  x.read A n ≫ x.write A n

def Compatible (α : L.Operator) (β : X ⟶ X) : Prop :=
  ∀ (A n), β.app A ≫ x.read A n = x.read A n ≫ α.star (t.place A n)

def map (F : D ⥤ E) : Exposure (L.map F) t (X ⋙ F) where
  span := x.span
  read A n := F.map (x.read A n)
  write A n := F.map (x.write A n)
  split A n := by simpa only [F.map_comp, F.map_id] using! congrArg F.map (x.split A n)
  square f _ _ r := by simpa only [F.map_comp] using! congrArg F.map (x.square f r)

lemma mark_map (F : D ⥤ E) (A n) : (x.map F).mark A n = F.map (x.mark A n) :=
  (F.map_comp ..).symm

lemma Compatible.map {α β} (h : x.Compatible α β) (F : D ⥤ E) :
    (x.map F).Compatible (α.map F) (Functor.whiskerRight β F) := by
  intro A n
  simpa only [F.map_comp] using! congrArg F.map (h A n)

end

end Exposure

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
