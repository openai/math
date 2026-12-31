module

public import OAI.NumberTheory.Langlands.AG.QuasiAffine
public import OAI.NumberTheory.Langlands.AG.MorphismsFpqc

/-!
# FPQC descent of relative ampleness
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open QC Space

class AmpleDescent : Prop where
  of_fLocal {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} {L : Line X} :
    RelFpqc f →
    (∀ ⦃A⦄ (y : Y A), FLocal A fun φ =>
      RelAmple (pb.snd f (ofPoint (Y.map φ y))) (L.pull (pb.fst f (ofPoint (Y.map φ y))))) →
    RelAmple f L

alias RelAmple.of_fLocal := AmpleDescent.of_fLocal

variable {k : Type} [CommRing k] {W X Y Z : Space k} {L : Line X} {f : X ⟶ Y}

lemma RelAmple.factor {T U : Space k} {g : Z ⟶ Y} {a : W ⟶ X} {b : W ⟶ Z}
    (sq : IsPullback a b f g) (h : RelAmple b (L.pull a))
    {g' : T ⟶ Y} {a' : U ⟶ X} {b' : U ⟶ T} (sq' : IsPullback a' b' f g')
    (i : T ⟶ Z) (e : i ≫ g = g') :
    RelAmple b' (L.pull a') := by
  subst g'
  obtain ⟨l, rfl, hl⟩ := sq.exists_lift a' (b' ≫ i) (by rw [Category.assoc, sq'.w])
  exact h.base (.of_right sq' hl sq)

variable [AmpleDescent]

lemma RelAmple.of_fpqcJoint {ι : Type*} {Z : ι → Space k} {a : ∀ i, Z i ⟶ Y}
    (hz : RelFpqc f) (ha : FpqcJoint a)
    (h : ∀ i, RelAmple (pb.snd f (a i)) (L.pull (pb.fst f (a i)))) :
    RelAmple f L := by
  refine .of_fLocal hz fun _ y => (ha y).mono ?_
  rintro _ φ ⟨i, z, e⟩
  exact .factor (pb.isPullback ..) (h i) (pb.isPullback ..) (ofPoint z)
    (by rw [ofPoint_comp, e])

lemma RelAmple.of_fpqcSurj {a : Z ⟶ Y}
    (hz : RelFpqc f) (ha : FpqcSurj a)
    (h : RelAmple (pb.snd f a) (L.pull (pb.fst f a))) :
    RelAmple f L :=
  .of_fpqcJoint hz ha.joint (fun _ => h)

instance : FpqcLocal (k := k) QuasiAffine where
  mk_local hz h := RelAmple.of_fLocal hz h

end OAI.NumberTheory.Langlands.AG
