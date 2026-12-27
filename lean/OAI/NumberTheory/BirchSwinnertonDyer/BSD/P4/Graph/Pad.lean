module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Blocks

/-!
# Padded pairs, augmentation

Negative lanes zero; lane zero appears in degrees zero and one. To treat a
would-be positive complex, we pad with the degree zero term with zero outgoing
differential. For volume computations we then fill in this differential (by a
marked cycle using a choice of basis isomorphism).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Graph

noncomputable section

variable {C : Type*} [Category C] [Preadditive C] {R : ℤ → C}

/-- Lanes trivial in negative degrees. -/
def Nonneg (R : ℤ → C) : Prop := ∀ i, i < 0 → IsZero (R i)

/-- Padded differential. -/
structure Padded (x : Blocks R) : Prop where
  nonneg : Nonneg R
  p : x.p 0 = 0
  c : x.c 0 = 0

namespace Nonneg

variable (h : Nonneg R) (s : Sums R)

include h

lemma zero (i : ℤ) (hi : i < 0) : IsZero (s i).pt := by
  rw [IsZero.iff_id_eq_zero]
  apply (s i).hom_ext
  · exact (h (i-1) (by omega)).eq_of_tgt _ _
  · exact (h i hi).eq_of_tgt _ _

/-- The zero-th lane "head" is the whole degree zero term up to
the trivial negative lane. -/
def iso : (s 0).pt ≅ R 0 where
  hom := (s 0).snd
  inv := (s 0).inr
  hom_inv_id := by
    apply (s 0).hom_ext
    · exact (h _ (by decide)).eq_of_tgt _ _
    · simp
  inv_hom_id := by simp

end Nonneg

abbrev slotOne (s : Sums R) : BinSum (R 0) (R (0+1)) := s 1

lemma d_zero (x : Blocks R) (h : Nonneg R) (s : Sums R) :
    x.d s 0 = (s 0).snd ≫ (slotOne s).lift (x.p 0) (x.c 0) := by
  apply (s 0).hom_ext'
  · exact (h _ (by decide)).eq_of_src _ _
  · simp [Blocks.d, Blocks.block']

private lemma snd_lift_eq_zero {A B D : C} (s : BinSum A B) (t : BinSum B D)
    (p : B ⟶ B) (c : B ⟶ D) :
    s.snd ≫ t.lift p c = 0 ↔ p = 0 ∧ c = 0 := by
  constructor
  · intro h
    have hh := s.inr ≫= h
    exact ⟨by simpa using hh =≫ t.fst, by simpa using hh =≫ t.snd⟩
  · rintro ⟨rfl,rfl⟩
    simp

lemma padded_iff (x : Blocks R) (s : Sums R) :
    Padded x ↔ Nonneg R ∧ x.d s 0 = 0 := by
  constructor
  · intro h
    refine ⟨h.nonneg, ?_⟩
    rw [d_zero _ h.nonneg]
    exact (snd_lift_eq_zero (s 0) (slotOne s) (x.p 0) (x.c 0)).mpr ⟨h.p,h.c⟩
  · rintro ⟨h, h0⟩
    rw [d_zero _ h] at h0
    have hh := (snd_lift_eq_zero (s 0) (slotOne s) (x.p 0) (x.c 0)).mp h0
    exact ⟨h, hh.1, hh.2⟩

lemma Padded.d {x : Blocks R} (h : Padded x) (s : Sums R) :
    x.d s 0 = 0 := ((padded_iff x s).mp h).2

variable (x : Blocks R) (s : Sums R) (m : R 0 ⟶ (s 1).pt)

/-- Augment (or replace) the differential going out from the head
of lane zero. -/
def augment : Blocks R where
  a := x.a
  b := x.b
  c := Function.update x.c 0 (m ≫ (slotOne s).snd)
  p := Function.update x.p 0 (m ≫ (slotOne s).fst)

lemma augment_d_zero (h : Nonneg R) :
    (augment x s m).d s 0 = (s 0).snd ≫ m := by
  rw [d_zero _ h]
  have : (slotOne s).lift ((augment x s m).p 0) ((augment x s m).c 0) = m := by
    dsimp only [augment]
    rw [Function.update_self, Function.update_self]
    exact (slotOne s).lift_fst_snd m
  erw [this]

lemma augment_d_ne (i : ℤ) (hi : i ≠ 0) :
    (augment x s m).d s i = x.d s i := by
  simp only [Blocks.d, Blocks.block', augment, Function.update_of_ne hi]

lemma augment_isDiff (hd : IsDiff x) (h : Nonneg R) (hm : m ≫ x.d s 1 = 0) :
    IsDiff (augment x s m) := by
  rw [isDiff_iff _ s]
  intro i
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · exact (h.zero s i hi).eq_of_src _ _
  · rw [augment_d_zero _ _ _ h, augment_d_ne _ _ _ _ (by decide)]
    change ((s 0).snd ≫ m) ≫ x.d s 1 = 0
    rw [Category.assoc, hm, comp_zero]
  · rw [augment_d_ne _ _ _ _ hi.ne', augment_d_ne _ _ _ _ (by omega)]
    exact hd.d_sq s i

lemma ext_d {x y : Blocks R} (w : ∀ i, x.d s i = y.d s i) : x = y := by
  have h : Inter x y (fun _ => 𝟙 _) := by
    rw [inter_iff _ _ _ s s]
    simp [w]
  ext i
  · simpa using (h.a i).symm
  · simpa using (h.b i).symm
  · simpa using (h.c i).symm
  · simpa using (h.p i).symm

lemma eq_augment (y : Blocks R) (h : Nonneg R)
    (hz : y.d s 0 = (s 0).snd ≫ m)
    (hp : ∀ i, 0 < i → y.d s i = x.d s i) :
    y = augment x s m := by
  apply ext_d s
  intro i
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · exact (h.zero s i hi).eq_of_src _ _
  · rw [augment_d_zero _ _ _ h, hz]
  · rw [augment_d_ne _ _ _ _ hi.ne', hp i hi]

section

variable {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]

lemma Nonneg.map (h : Nonneg R) : Nonneg (fun i => F.obj (R i)) :=
  fun i hi => F.map_isZero (h i hi)

lemma Padded.map {x : Blocks R} (h : Padded x) :
    Padded (x.map F) where
  nonneg := h.nonneg.map F
  p := by change F.map (x.p 0) = _; rw [h.p, F.map_zero]
  c := by change F.map (x.c 0) = _; rw [h.c, F.map_zero]

lemma map_augment (h : Nonneg R) :
    (augment x s m).map F =
      augment (x.map F) (fun i => (s i).image F) (F.map m) := by
  apply eq_augment _ _ _ _ (h.map F)
  · rw [← Blocks.map_d, augment_d_zero _ _ _ h]
    exact F.map_comp (s 0).snd m
  · intro i hi
    rw [← Blocks.map_d, ← Blocks.map_d, augment_d_ne _ _ _ _ hi.ne']

end

end

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
