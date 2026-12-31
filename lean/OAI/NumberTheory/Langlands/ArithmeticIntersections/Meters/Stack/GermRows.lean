module

public import OAI.NumberTheory.Langlands.LabelCat.LabelIncl
public import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.GermSG
public import OAI.NumberTheory.Langlands.LabelRows

/-!
# Rows to germ rows

A labelled row over a germ SG is interpreted at each level by the
corresponding *atomic* labelled row (same base, label levelwise). Strict
preservation of sums might be problematic because of the arbitrary linkage
gates; we need no such strictness since we have preservation of all
same-grade arrows, and additivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack

open Filter LabelCat
open scoped Ac SG

variable {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} {U : UFrame I} {G : I → SG.{0,0}}
variable {L : LabelCat C (sg U G)} [L.Law]
  (K : ∀ i, LabelCat C (G i)) [∀ i, (K i).Law]
variable (A B D E : Row L.cat)

@[instance_reducible]
def down (i : I) : Row (K i).cat :=
  (K i).rMk A.lBase (A.lLab i)

variable {A B} in
theorem same (h : A.Same B) : ∀ᶠ i in U.f, (down K A i).Same (down K B i) :=
  (cl_iff.mp h.lLab).mono fun _ hi => Row.label_same_iff.mpr ⟨h.lBase, hi⟩

def gate (i : I) (x : GA (A.lLab i) (B.lLab i)) :
    Mor A.lBase.obj B.lBase.obj →+
      Mor (down K A i).obj (down K B i).obj :=
  (K i).single (down K A i).pure (down K B i).pure x

/-- Levelwise additive map. -/
def dm (i : I) :
    Mor A.obj B.obj →+ Mor (down K A i).obj (down K B i).obj :=
  L.lift A.pure B.pure fun g => Option.elim (Ticket.run g i) 0 (gate K A B i)


theorem dm_single {i : I} {x : GA A.lLab B.lLab} {a} (h : Shows i x a)
    (f : Mor A.lBase.obj B.lBase.obj) :
    dm K A B i (L.single A.pure B.pure x f) =
      (K i).single (down K A i).pure (down K B i).pure a f := by
  rw [dm, L.lift_single, h]
  rfl

theorem dm_aid :
    ∀ᶠ i in U.f, dm K A A i (aid _) = aid _ := by
  filter_upwards [showid A.lLab] with i h
  erw [aid_eq A.pure, dm_single K A A h]
  exact (aid_eq (down K A i).pure).symm

theorem dm_seq (f : Mor A.obj B.obj) (g : Mor B.obj D.obj) :
    ∀ᶠ i in U.f,
      dm K A D i (f ≫ₐ g) = dm K A B i f ≫ₐ dm K B D i g := by
  induction f using L.mor_induction A.pure B.pure with
  | zero => filter_upwards; simp
  | add _ _ h k =>
    filter_upwards [h,k] with i hi ki
    simp only [Mor.add_seq, map_add, hi, ki]
  | single x f =>
    induction g using L.mor_induction B.pure D.pure with
    | zero => filter_upwards; simp
    | add _ _ h k =>
      filter_upwards [h,k] with i hi ki
      simp only [Mor.seq_add, map_add, hi, ki]
    | single y g =>
      filter_upwards [show_some x, show_some y, showseq x y] with i ⟨a, ha⟩ ⟨b, hb⟩ h
      rw [single_seq, dm_single K A D (h a b ha hb), dm_single K A B ha,
          dm_single K B D hb, single_seq]


def downMul (i : I) :
    Row.Iso (down K A i * down K B i) (down K (A * B) i) :=
  Row.lIso _ _ (.id _) (.refl _)

def downUnit (i : I) (L : LabelCat C (sg U G)) [L.Law] :
    Row.Iso 1 (down K (1 : Row L.cat) i) :=
  Row.lIso _ _ (.id _) (.refl _)

lemma downMul_hom (i : I) :
    (downMul K A B i).hom =
      (K i).single ((down K A i).pure.mul (down K B i).pure)
        (down K (A * B) i).pure
        (.id ((K i).lab _)) (aid ((K i).base _)) := rfl

lemma downUnit_hom (i : I) :
    (downUnit K i L).hom =
      (K i).single (K i).pure_unit (down K (1 : Row L.cat) i).pure
        (.id ((G i).one)) (aid (tUnit C)) := rfl


lemma dm_tensor (f : Mor A.obj B.obj) (g : Mor D.obj E.obj) :
    ∀ᶠ i in U.f,
      dm K A B i f ⊗ₐ dm K D E i g ≫ₐ (downMul K B E i).hom =
        (downMul K A D i).hom ≫ₐ dm K (A * D) (B * E) i (f ⊗ₐ g) := by
  induction f using L.mor_induction A.pure B.pure with
  | zero => filter_upwards; simp
  | add _ _ h k =>
    filter_upwards [h,k] with i hi ki
    simp only [add_tMap, map_add, Mor.add_seq, Mor.seq_add, hi, ki]
  | single x f =>
    induction g using L.mor_induction D.pure E.pure with
    | zero => filter_upwards; simp
    | add _ _ h k =>
      filter_upwards [h,k] with i hi ki
      simp only [tMap_add, map_add, Mor.add_seq, Mor.seq_add, hi, ki]
    | single y g =>
      filter_upwards [show_some x, show_some y, showtensor x y] with i ⟨a, ha⟩ ⟨b, hb⟩ h
      erw [single_tensor, dm_single K (A * D) (B * E) (h a b ha hb), dm_single K A B ha,
          dm_single K D E hb]
      simp only [downMul_hom, single_tensor, single_seq]

      erw [GA.seq_id, GA.id_seq, Mor.seq_aid, Mor.aid_seq]

lemma dm_assoc :
    ∀ᶠ i in U.f,
      (downMul K A B i).hom ⊗ₐ aid (down K D i).obj ≫ₐ
        (downMul K (A * B) D i).hom ≫ₐ
        dm K ((A * B) * D) (A * (B * D)) i (tAssoc _ _ _).hom =
      (tAssoc _ _ _).hom ≫ₐ
        aid (down K A i).obj ⊗ₐ (downMul K B D i).hom ≫ₐ
        (downMul K A (B * D) i).hom := by
  filter_upwards [showassoc A.lLab B.lLab D.lLab] with i h
  erw [assoc_eq A.pure B.pure D.pure,
    assoc_eq (down K A i).pure (down K B i).pure (down K D i).pure,
    aid_eq (down K D i).pure, aid_eq (down K A i).pure,
    dm_single K ((A * B) * D) (A * (B * D)) h]
  simp only [downMul_hom, single_tensor, single_seq]
  apply single_congr
  · erw [GA.tensor_id, GA.tensor_id, GA.id_seq, GA.id_seq, GA.id_seq, GA.seq_id]
    rfl
  · erw [tMap_aid, tMap_aid, Mor.aid_seq, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]
    rfl

lemma dm_braid :
    ∀ᶠ i in U.f,
      (downMul K A B i).hom ≫ₐ dm K (A * B) (B * A) i (tBraid _ _).hom =
      (tBraid _ _).hom ≫ₐ (downMul K B A i).hom := by
  filter_upwards [showbraid A.lLab B.lLab] with i h
  erw [braid_eq A.pure B.pure, braid_eq (down K A i).pure (down K B i).pure,
    dm_single K (A * B) (B * A) h]
  simp only [downMul_hom, single_seq]
  apply single_congr
  · erw [GA.id_seq, GA.seq_id]
    rfl
  · erw [Mor.aid_seq, Mor.seq_aid]
    rfl

lemma dm_lunit :
    ∀ᶠ i in U.f,
      (downUnit K i L).hom ⊗ₐ aid (down K A i).obj ≫ₐ
        (downMul K 1 A i).hom ≫ₐ dm K (1 * A) A i (tLUnit _).hom =
      (tLUnit _).hom := by
  filter_upwards [showlUnit A.lLab] with i h
  erw [lunit_eq A.pure, lunit_eq (down K A i).pure,
    aid_eq (down K A i).pure, dm_single K (1 * A) A h]
  simp only [downUnit_hom, downMul_hom, single_tensor, single_seq]
  apply single_congr
  · erw [GA.tensor_id, GA.id_seq, GA.id_seq]
    rfl
  · erw [tMap_aid, Mor.aid_seq, Mor.aid_seq]
    rfl

lemma dm_runit :
    ∀ᶠ i in U.f,
      aid (down K A i).obj ⊗ₐ (downUnit K i L).hom ≫ₐ
        (downMul K A 1 i).hom ≫ₐ dm K (A * 1) A i (tRUnit _).hom =
      (tRUnit _).hom := by
  filter_upwards [showrUnit A.lLab] with i h
  erw [runit_eq A.pure, runit_eq (down K A i).pure,
    aid_eq (down K A i).pure, dm_single K (A * 1) A h]
  simp only [downUnit_hom, downMul_hom, single_tensor, single_seq]
  apply single_congr
  · erw [GA.tensor_id, GA.id_seq, GA.id_seq]
    rfl
  · erw [tMap_aid, Mor.aid_seq, Mor.aid_seq]
    rfl


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack
