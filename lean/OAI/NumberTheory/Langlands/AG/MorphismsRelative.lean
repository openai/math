module

public import OAI.NumberTheory.Langlands.AG.Limits

/-!
# Relative properties

We generally define morphism properties by pulling back to the spectrum
of any algebra and testing there. This includes arbitrary spaces, not only
schemes. Technically we quantify over *all* pullback squares, avoiding
transport along comparison isomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

variable (k) in
/-- Type of properties of spaces over an affine. -/
abbrev RelProperty :=
  ∀ {A : CommAlgCat.{0} k} {X : Space k}, (X ⟶ Spec A) → Prop

/-- A morphism has property `P` relatively if `P` holds for every base
change to an affine. -/
def Relative (P : RelProperty k) (f : X ⟶ Y) : Prop :=
  ∀ ⦃A T⦄ ⦃i : T ⟶ X⦄ ⦃f' : T ⟶ Spec A⦄ ⦃j : Spec A ⟶ Y⦄, IsPullback i f' f j → P f'

namespace Relative

variable {P Q : RelProperty k} {f : X ⟶ Y} {A : CommAlgCat.{0} k}

lemma base (h : Relative P f)
    {i : W ⟶ X} {f' : W ⟶ Z} {j : Z ⟶ Y} (sq : IsPullback i f' f j) :
    Relative P f' :=
  fun _ _ _ _ _ sq' => h (sq'.paste_horiz sq)

lemma pb_snd (h : Relative P f) (j : Z ⟶ Y) : Relative P (pb.snd f j) :=
  h.base (pb.isPullback f j)


lemma pb_fst (h : Relative P f) (j : Z ⟶ Y) : Relative P (pb.fst j f) :=
  h.base (pb.isPullback j f).flip

lemma test (h : Relative P f) (j : Spec A ⟶ Y) : P (pb.snd f j) :=
  h (pb.isPullback _ _)

lemma here {g : X ⟶ Spec A} (h : Relative P g) : P g :=
  h .of_id_fst

lemma imp (h : Relative P f) (hi : ∀ {A T} (g : T ⟶ Spec A), P g → Q g) :
    Relative Q f :=
  fun _ _ _ _ _ sq => hi _ (h sq)

lemma of_pb (h : ∀ {A} (j : Spec A ⟶ Y), Relative P (pb.snd f j)) :
    Relative P f := by
  intro A T i f' j sq
  let e := pb.lift i f' sq.w
  exact h j (show IsPullback e f' (pb.snd f j) (𝟙 _) from
    .of_right (by exact sq) rfl (pb.isPullback f j))

lemma of_points (h : ∀ {A} (y : Y A), Relative P (pb.snd f (ofPoint y))) :
    Relative P f :=
  of_pb fun {_} j => by rw [← ofPoint_app_id j]; exact h _

end Relative

end OAI.NumberTheory.Langlands.AG
