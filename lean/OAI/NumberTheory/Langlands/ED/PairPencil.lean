module

public import OAI.NumberTheory.Langlands.ED.Pencil
import OAI.NumberTheory.Langlands.ED.Target.TargetBasic
import OAI.NumberTheory.Langlands.ShortExactA.Three
import OAI.NumberTheory.Langlands.AFExact

/-! # Direct sum of pencils -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac
open bip
variable {C : Ac} {T : Target C} {X Y Z X' Y' Z' : C}

lemma Target.Effective.short_pair (h : T.Effective)
    {i : Mor X Y} {p : Mor Y Z} {i' : Mor X' Y'} {p' : Mor Y' Z'}
    (s : T.short i p) (s' : T.short i' p') :
    T.short (map i i') (map p p') := by
  obtain ⟨r⟩ := h.realization
  rw [r.short_iff] at s s' ⊢
  refine (s.bip s').of_iso (r.j.bipIso _ _).symm (r.j.bipIso _ _).symm
    (r.j.bipIso _ _).symm ?_ ?_
  all_goals apply ext_out <;> simp <;> rw [← r.j.map_seq, ← r.j.map_seq] <;> simp

private def shuffle (X Y : C) : IsoA (bip (bip X X) (bip Y Y)) (bip (bip X Y) (bip X Y)) where
  hom := lift (map fst fst) (map snd snd)
  inv := lift (map fst fst) (map snd snd)
  hom_inv := by apply ext_in <;> apply ext_in <;> simp
  inv_hom := by apply ext_in <;> apply ext_in <;> simp

private lemma shuffle_desc :
    (shuffle X Y).hom = desc (map inl inl) (map inr inr) := by
  apply ext_out <;> apply ext_out <;> apply ext_in <;> apply ext_in <;> simp [shuffle]

private lemma pencil_short (h : T.Effective)
    {i j : Mor X Y} {p q : Mor Y Z} {i' j' : Mor X' Y'} {p' q' : Mor Y' Z'}
    (s : T.short (lift i j) (desc (-p) q)) (s' : T.short (lift i' j') (desc (-p') q')) :
    T.short (lift (map i i') (map j j')) (desc (-map p p') (map q q')) := by
  apply h.iso (h.short_pair s s') (.refl _) (shuffle Y Y') (.refl _)
  · apply ext_in <;> simp [shuffle,map_seq_map]
  · rw [shuffle_desc]
    apply ext_out <;> apply ext_out <;> simp

variable [Division] {d : Type} [Fintype d] {D : Set (Width d)}

/-- Direct sum. -/
@[implicit_reducible]
def Diagram.direct (A B : Diagram d C) : Diagram d C where
  obj W := bip (A W) (B W)
  map f := bip.map (A.map f) (B.map f)

lemma IsPencil.direct {A B : Diagram d C} (a : IsPencil T D A) (b : IsPencil T D B)
    (h : T.Effective) :
    IsPencil T D (A.direct B) where
  domain := a.domain
  id W hw := by simp [Diagram.direct,a.id W hw,b.id W hw]
  comp _ _ _ u v w _ _ := by
    simp [Diagram.direct,map_seq_map,a.comp u v w,b.comp u v w]
  add _ _ u v _ _ := by
    simp only [Diagram.direct,a.add u v,b.add u v]
    apply ext_in <;> simp [Mor.add_seq,Mor.seq_add]
  scalar W hw r := by
    simp only [Diagram.direct,a.scalar W hw,b.scalar W hw]
    apply ext_in <;> simp [h.natural]
  pencil W hw i := pencil_short h (a.pencil W hw i) (b.pencil W hw i)

end OAI.NumberTheory.Langlands.ED
