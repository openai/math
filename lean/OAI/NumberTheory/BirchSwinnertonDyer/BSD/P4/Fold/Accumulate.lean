module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Step

/-!
# Injection duality on folded pairs

If we also have injections dual to the projections, Steps squares
commute with them. An actual coproduct may emerge only after
application of a functor. This file includes the corresponding
bookkeeping for the injections into folded slots.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Fold
open P3.Paired

variable {C D : Type*} [Category C] [Preadditive C] [Category D]
  {X Y : ℤ → C} {X₂ Y₂ : ZMod 2 → C}

abbrev Feed (X : ℤ → C) (X₂ : ZMod 2 → C) :=
  ∀ (n : ℤ) i, (n : ZMod 2) = i → (X n ⟶ X₂ i)

structure Duality (π : Shuttle X X₂) (ι : Feed X X₂) : Prop where
  same (n i h) : ι n i h ≫ π n i h = 𝟙 _
  diff (n m i h h') (ne : n ≠ m) : ι n i h ≫ π m i h' = 0

namespace Feed

variable (F : C ⥤ D)

/-- The injections become a coproduct. -/
def Generates (ι : Feed X X₂) : Prop :=
  ∀ i, Nonempty (IsColimit (Cofan.mk (F.obj (X₂ i)) (fun n : Slice i => F.map (ι n i n.2))))

def reindex (ι : Feed X X₂) (k : Offset) : Feed (fun n => X (k.l n)) (fun i => X₂ (k.p i)) :=
  fun _ _ h => ι _ _ (k.follows h)

variable {F}

omit [Preadditive C] in
lemma Generates.reindex {ι : Feed X X₂} (h : ι.Generates F) (k : Offset) :
    (ι.reindex k).Generates F := fun i =>
  ⟨(h (k.p i)).some.whiskerEquivalence (Discrete.equivalence (k.slice i))⟩

def bin (ι : Feed X X₂) (κ : Feed Y Y₂) (s : ∀ n, BinSum (X n) (Y n))
    (t : ∀ i, BinSum (X₂ i) (Y₂ i)) : Feed (fun n => (s n).pt) (fun i => (t i).pt) :=
  fun n i h => (s n).map (t i) (ι n i h) (κ n i h)

def terms (ι : Feed X X₂) (s : Sums X) (t : Sums X₂) :=
  (ι.reindex .pred).bin ι s t

/-! Combining coproducts -/

variable [Preadditive D]

private lemma bin_aux {J : Type*} {A B : J → D} {U V : D}
    {p : ∀ j, A j ⟶ U} {q : ∀ j, B j ⟶ V}
    (hp : IsColimit (Cofan.mk U p)) (hq : IsColimit (Cofan.mk V q))
    (s : ∀ j, BinSum (A j) (B j)) (t : BinSum U V) :
    Nonempty (IsColimit (Cofan.mk t.pt fun j => (s j).map t (p j) (q j))) := by
  let left (c : Cofan (fun j => (s j).pt)) := Cofan.mk c.pt fun j => (s j).inl ≫ c.inj j
  let right (c : Cofan (fun j => (s j).pt)) := Cofan.mk c.pt fun j => (s j).inr ≫ c.inj j
  refine ⟨Cofan.IsColimit.mk _ (fun c => t.desc (hp.desc (left c)) (hq.desc (right c))) ?_ ?_⟩
  · intro c j
    apply (s j).hom_ext'
    · erw [BinSum.inl_map_assoc, BinSum.inl_desc]
      exact hp.fac _ ⟨j⟩
    · erw [BinSum.inr_map_assoc, BinSum.inr_desc]
      exact hq.fac _ ⟨j⟩
  · intro c m h
    apply t.hom_ext'
    · rw [BinSum.inl_desc]
      refine hp.uniq (left c) _ ?_
      rintro ⟨j⟩
      change _ = (s j).inl ≫ c.inj j
      erw [← h j, BinSum.inl_map_assoc]
      rfl
    · rw [BinSum.inr_desc]
      refine hq.uniq (right c) _ ?_
      rintro ⟨j⟩
      change _ = (s j).inr ≫ c.inj j
      erw [← h j, BinSum.inr_map_assoc]
      rfl

lemma Generates.bin [F.Additive] {ι : Feed X X₂} {κ : Feed Y Y₂}
    (h : ι.Generates F) (h' : κ.Generates F) (s : ∀ n, BinSum (X n) (Y n))
    (t : ∀ i, BinSum (X₂ i) (Y₂ i)) :
    (ι.bin κ s t).Generates F := by
  intro i
  simp_rw [Feed.bin, BinSum.image_map]
  exact bin_aux (h i).some (h' i).some (fun n => (s n).image F) ((t i).image F)

lemma Generates.terms [F.Additive] {ι : Feed X X₂} (h : ι.Generates F) (s : Sums X) (t : Sums X₂) :
    (ι.terms s t).Generates F :=
  (h.reindex .pred).bin h s t

end Feed

namespace Duality

variable {π : Shuttle X X₂} {ρ : Shuttle Y Y₂} {ι : Feed X X₂} {κ : Feed Y Y₂}

lemma reindex (h : Duality π ι) (k : Offset) : Duality (π.reindex k) (ι.reindex k) where
  same _ _ _ := h.same ..
  diff n m _ _ _ ne := h.diff _ _ _ _ _ (by
    rw [k.l_eq n, k.l_eq m]
    exact fun e => ne (add_right_cancel e))

lemma bin (h : Duality π ι) (h' : Duality ρ κ)
    (s : ∀ n, BinSum (X n) (Y n)) (t : ∀ i, BinSum (X₂ i) (Y₂ i)) :
    Duality (π.bin ρ s t) (ι.bin κ s t) where
  same := by simp [Shuttle.bin, Feed.bin, BinSum.map_map, h.same, h'.same]
  diff _ _ _ _ _ ne := by
    rw [Shuttle.bin, Feed.bin, BinSum.map_map, h.diff _ _ _ _ _ ne, h'.diff _ _ _ _ _ ne,
      BinSum.map_zero]

lemma terms (h : Duality π ι) (s : Sums X) (t : Sums X₂) :
    Duality (π.terms s t) (ι.terms s t) :=
  (h.reindex .pred).bin h ..

lemma comm (h : Duality π ι) (h' : Duality ρ κ) (j : Joint ρ)
    {k : Offset} {a b} (hs : Step π ρ k a b) (n : ℤ) (i : ZMod 2) (e : (n : ZMod 2) = i) :
    ι n i e ≫ b i = a n ≫ κ _ _ (k.follows e) := by
  refine j.reindex k i fun m e' => ?_
  rw [Shuttle.reindex, Category.assoc, Category.assoc, hs.comm m i e', ← Category.assoc]
  by_cases ne : n = m
  · subst m
    rw [h.same, h'.same, Category.id_comp, Category.comp_id]
  · have hz := (h'.reindex k).diff _ _ i e e' ne
    erw [h.diff _ _ i e e' ne, hz, zero_comp, comp_zero]

end Duality

end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
