module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.PlaceAPI
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Extension and amplification as changes of tape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open Arith
open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {L : ℝ}

variable {t : Tape P L}

/-! ### Extension -/

section Extension

variable {m : Map R S}

def Reduct.map {v : R.Place} {w : S.Place} (h : m.place v = w) :
    Reduct m.toAddMap v w where
  iso := m.reduceAI h

def Change.map (h : m.Matches P Q t.uses) :
    Change m.toAddMap 1 t (t.map m Q) where
  scales := m.dilates
  uses := rfl
  mult := (one_mul _).symm
  i _ := .refl _
  j _ _ := .refl _
  ev := AF.carries_map ..
  res := AF.carries_map ..
  radT := AF.carries_map ..
  radS := AF.carries_map ..
  red hp := Reduct.map (h.eq hp)
  cross := by
    intros
    rw [Reduct.cmp_refl, Reduct.cmp_refl]
    exact AF.carries ..


variable (h : m.Matches P Q t.uses)

lemma Change.slot_map : (Change.map h).slot = fun _ _ => m.g.sub := by
  ext B w X : 3
  change m.g.subVia (m.cmp _ (m.bundle (t.S B w)) (.refl _)) X = _
  rw [AddMap.cmp_refl, AF.subVia_refl]

lemma Change.src_map : (Change.map h).src = fun _ => m.g.sub := by
  ext w X : 2
  change m.g.subVia (m.cmp _ (m.bundle (t.T w)) (.refl _)) X = _
  rw [AddMap.cmp_refl, AF.subVia_refl]

end Extension

/-! ### Amplification -/

section Amplification

def Reduct.amplify (A : R.Bundle) (v : R.Place) : Reduct A.tensorLeft v v where
  iso _ _ := ⟨fun _ => (tAssoc ..).symm, by intro _ _ f; exact tAssoc_inv_nat _ f _⟩

def Change.amplify (t : Tape P L) {A : R.Bundle} (hn : A.Neutral) (hp : 0 < A.rank) :
    Change A.tensorLeft A.rank t (t.amplify A) where
  scales := A.dilates_tensorLeft hn hp
  uses := rfl
  mult := rfl
  i _ := .refl _
  j _ _ := .refl _
  ev := AF.carries_map ..
  res := AF.carries_map ..
  radT := AF.carries_map ..
  radS := AF.carries_map ..
  red _ := Reduct.amplify A _
  cross := by
    intros
    rw [Reduct.cmp_refl, Reduct.cmp_refl]
    exact AF.carries ..


variable (t) {A : R.Bundle} (hn : A.Neutral) (hp : 0 < A.rank)

lemma Change.slot_amplify : (Change.amplify t hn hp).slot = fun _ _ => (tLeft A.gen).sub := by
  ext B w X : 3
  change A.tensorLeft.g.subVia (A.tensorLeft.cmp _ (A.tensor (t.S B w)) (.refl _)) X = _
  rw [Bundle.cmp_tensorLeft, AF.subVia_refl]
  rfl

lemma Change.src_amplify : (Change.amplify t hn hp).src = fun _ => (tLeft A.gen).sub := by
  ext w X : 2
  change A.tensorLeft.g.subVia (A.tensorLeft.cmp _ (A.tensor (t.T w)) (.refl _)) X = _
  rw [Bundle.cmp_tensorLeft, AF.subVia_refl]
  rfl

include hn hp in
lemma valid_amplify [NeutralTensor R] (ht : t.Valid) :
    (t.amplify A).Valid := by
  refine ⟨((Change.amplify t hn hp).laws_iff ?_).mpr ht.toLaws, ht.places⟩
  intro B hB
  exact (hn.tensor hB).of_iso (.refl _)

end Amplification


namespace Reduct

variable {v : R.Place} {w : S.Place}

/-- Compatibility with slides of the local windows. -/
def Slides {m : AddMap R S} (e : Reduct m v w) : Prop :=
  ∀ a b c d X, m.c.Carries ((e.iso a b).app X) ((e.iso c d).app X)
    (v.slide a b c d X) (w.slide a b c d (m.c X))

lemma slides_map {m : Map R S} (h : m.place v = w) : (map h).Slides :=
  m.carries_slide h

lemma slides_amplify (A : R.Bundle) (v : R.Place) : (amplify A v).Slides := by
  intro a b c d X
  have h := tAssoc_inv_nat (aid A.obj) (aid X) (v.windowSlide a b c d)
  rw [tMap_aid] at h
  exact h

lemma Slides.carries {m : AddMap R S} {e : Reduct m v w} (h : e.Slides)
    (a b c d : ℝ) {X X'} (i : IsoA (m.c X) X') :
    m.c.Carries (e.cmp a b i) (e.cmp c d i) (v.slide a b c d X) (w.slide a b c d X') := by
  change _ ≫ₐ ((e.iso c d).app X).hom ≫ₐ i.hom ▷ₐ _ =
    (((e.iso a b).app X).hom ≫ₐ i.hom ▷ₐ _) ≫ₐ _
  rw [← Mor.seq_assoc, (h ..).comm, Mor.seq_assoc, Mor.seq_assoc]
  unfold Place.slide
  rw [tMap_seq_tMap, tMap_seq_tMap, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid, Mor.seq_aid]

end Reduct

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
