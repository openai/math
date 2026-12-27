module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PairDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Basic API

Functoriality of kernels and passage to an ambient model `W.model D`.
If `W.HasLengths r`, the model has the law locally below `D`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat

namespace RectModel

variable {L : Type*}

lemma testOn_swap [SemilatticeSup L] (w : RectModel L) (D : Pole × Pole)
    (X Y : Pole) : w.swap.testOn D X Y = w.testOn D.swap Y X := sup_comm ..

lemma test_swap [SemilatticeSup L] (w : RectModel L) (D : Pole × Pole)
    (x y : Tick) : w.swap.test D x y = w.test D.swap y x :=
  w.testOn_swap ..

variable [CompleteLattice L] (w : RectModel L) (D : Pole × Pole)

lemma vanish_swap (p : Profile) : w.swap.vanish D p = w.vanish D.swap p.transpose := by
  apply eq_of_forall_le_iff
  intro A
  rw [le_vanish, le_vanish]
  simp only [test_swap, Profile.qual_transpose, swap_apply]
  rw [forall_comm]

lemma kernel_swap (P : Rx) : w.swap.kernel D P = w.kernel D.swap P.transpose := by
  rw [kernel, kernel, vanish_swap]
  rfl

lemma vanish_antitone : Antitone (w.vanish D) :=
  fun _ _ le => le_vanish.mpr ⟨w.vanish_le .., fun _ _ h => w.vanish_le_test D _ (h.mono le)⟩

end RectModel

namespace PairSheet
attribute [local instance 2000] Preorder.smallCategory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (W : PairSheet C) {D D' E : Pole × Pole}

lemma model_mono (D : Pole × Pole) : Monotone (W.model D) :=
  fun _ _ le => W.cut_mono (inf_le_inf_right _ le) inf_le_right

lemma model_push (h : E ≤ D) (le : D ≤ D') :
    (W.model D E).push (W.incl le) = W.model D' E := by
  rw [W.model_eq_cut h, W.model_eq_cut (h.trans le), Sheet.cut_eq_image,
    Sheet.cut_eq_image, ← Subobject.image_comp, W.incl_trans]

lemma model_meet (D E F : Pole × Pole) :
    W.model D E ⊓ W.model D F = W.model D (E ⊓ F) :=
  (W.meet inf_le_right inf_le_right).trans (W.cut_congr _ _ (by ac_rfl))

lemma model_push_any (E) (le : D ≤ D') :
    (W.model D E).push (W.incl le) = W.model D' (E ⊓ D) := by
  rw [← W.model_push inf_le_right le, ← W.model_meet, W.model_self, inf_top_eq]

lemma model_pull (E) (le : D ≤ D') :
    (W.model D' E).pull (W.incl le) = W.model D E := by
  apply Subobject.push_injective (W.incl le)
  rw [Subobject.push_pull, W.model_push_any, ← W.model_meet, W.model_eq_cut le,
    Sheet.cut_eq_image, inf_comm]


lemma lower_swap (D A : Pole × Pole) :
    W.swap.lower D A = W.lower D.swap A.swap := rfl

lemma lower_antitone (D) : Antitone (W.lower D) :=
  fun _ _ h => W.model_mono _ (sub_le_sub_left h _)

lemma lower_sup (D A B) :
    W.lower D (A ⊔ B) = W.lower D A ⊓ W.lower D B := by
  simp [lower, W.model_meet, sub_sup]

lemma lower_push_le (A) (le : D ≤ D') :
    (W.lower D A).push (W.incl le) ≤ W.lower D' A := by
  rw [lower, lower, W.model_push_any]
  exact W.model_mono D' (inf_le_of_left_le (sub_le_sub_right le A))

lemma lower_push (A) (le : D ≤ D') (h : 0 ≤ A) :
    (W.lower D A).push (W.incl le) = W.lower D' (A + (D'-D)) := by
  rw [lower, lower, W.model_push (sub_le_self _ h),
    show D'-(A+(D'-D)) = D-A by abel]

lemma testOn_swap (D X Y) :
    W.swap.testOn D X Y = W.testOn D.swap Y X := sup_comm ..

lemma test_swap (D x y) : W.swap.test D x y = W.test D.swap y x :=
  W.testOn_swap ..

lemma testOn_mono (D) {X Y A B} (hx : X ≤ A) (hy : Y ≤ B) :
    W.testOn D A B ≤ W.testOn D X Y :=
  sup_le_sup (W.lower_antitone D ⟨hx,le_rfl⟩) (W.lower_antitone D ⟨le_rfl,hy⟩)

lemma testOn_push_le (X Y) (le : D ≤ D') :
    (W.testOn D X Y).push (W.incl le) ≤ W.testOn D' X Y := by
  rw [testOn, Subobject.push_sup]
  exact sup_le_sup (W.lower_push_le _ _) (W.lower_push_le _ _)


lemma test_push_le (x y) (le : D ≤ D') :
    (W.test D x y).push (W.incl le) ≤ W.test D' x y :=
  W.testOn_push_le ..

lemma testOn_push (le : D ≤ D') {X Y} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    (W.testOn D X Y).push (W.incl le) = (W.model D').testOn D X Y := by
  rw [testOn, Subobject.push_sup, lower, lower]
  exact congrArg₂ (· ⊔ ·)
    (W.model_push (show D-(X,0) ≤ D from sub_le_self _ ⟨hx,le_rfl⟩) le)
    (W.model_push (show D-(0,Y) ≤ D from sub_le_self _ ⟨le_rfl,hy⟩) le)

lemma test_push (le : D ≤ D') (x y) :
    (W.test D x y).push (W.incl le) = (W.model D').test D x y :=
  W.testOn_push _ x.nonneg y.nonneg

section Kernels

variable [SubobjectComplete C]

lemma vanish_swap (D p) :
    W.swap.vanish D p = W.vanish D.swap p.transpose :=
  (W.model D.swap).vanish_swap _ _

lemma kernel_swap (D P) :
    W.swap.kernel D P = W.kernel D.swap P.transpose :=
  (W.model D.swap).kernel_swap _ _

lemma vanish_antitone (D) : Antitone (W.vanish D) :=
  (W.model D).vanish_antitone D

lemma kernel_antitone (D) : Antitone (W.kernel D) :=
  fun _ _ h => inf_le_inf (W.vanish_antitone D h.1) (W.lower_antitone D h.2)

lemma kernel_le_vanish (D P) : W.kernel D P ≤ W.vanish D P.seam := inf_le_left
lemma kernel_le_lower (D P) : W.kernel D P ≤ W.lower D P.pins := inf_le_right


lemma vanish_push_le (le : D ≤ D') (p) :
    (W.vanish D p).push (W.incl le) ≤ W.vanish D' p :=
  le_vanish.mpr fun _ _ h =>
    (Subobject.push_mono _ (W.vanish_le_test D h)).trans (W.test_push_le ..)

lemma kernel_push_le (le : D ≤ D') (P) :
    (W.kernel D P).push (W.incl le) ≤ W.kernel D' P := by
  rw [W.kernel_eq, Subobject.push_inf]
  exact inf_le_inf (W.vanish_push_le ..) (W.lower_push_le ..)

lemma vanish_push (le : D ≤ D') (p) :
    (W.vanish D p).push (W.incl le) = (W.model D').vanish D p := by
  have h : (W.model D').vanish D p ≤ (CategoryTheory.Limits.imageSubobject (W.incl le)) := by
    have h := (W.model D').vanish_le D p
    rwa [W.model_eq_cut le] at h
  rw [← Subobject.push_pull_of_le h]
  congr 1
  simp only [RectModel.vanish, Subobject.pull_inf, model_pull, model_self, top_inf_eq,
    Subobject.pull_iInf, ← W.test_push le, Subobject.pull_push_of_mono]
  exact W.vanish_eq ..

lemma kernel_push (le : D ≤ D') (P) :
    (W.kernel D P).push (W.incl le) = (W.model D').kernel D P := by
  rw [kernel_eq, Subobject.push_inf, vanish_push, lower, model_push_any, ← model_meet,
    inf_comm (W.model D' _), ← inf_assoc,
    inf_eq_left.mpr ((W.model D').vanish_le D P.seam)]
  rfl


@[simp] lemma kernel_ofPins (D A) :
    W.kernel D (Rx.ofPins A) = W.lower D A := by simp [kernel_eq]

@[simp] lemma kernel_ofX (D X) :
    W.kernel D (Rx.ofX X) = W.lower D (X,0) := W.kernel_ofPins D (X,0)

@[simp] lemma kernel_ofY (D Y) :
    W.kernel D (Rx.ofY Y) = W.lower D (0,Y) := W.kernel_ofPins D (0,Y)

end Kernels

section Lengths

variable [Length C] {r : ℝ}

lemma size_model (D E) : size (W.model D E) = len (W.obj (E ⊓ D)) := by
  change size (W.cut (show E ⊓ D ≤ D from inf_le_right)) = _
  rw [W.cut_eq_mk, size_mk]

lemma size_lower (D A) (h : 0 ≤ A) :
    size (W.lower D A) = len (W.obj (D-A)) := by
  rw [W.lower_eq_cut D A h, W.cut_eq_mk, size_mk]

variable {W}

lemma HasLengthsBelow.mono (h : W.HasLengthsBelow r D') (le : D ≤ D') :
    W.HasLengthsBelow r D := fun E hE => h E (hE.trans le)

lemma HasLengthsBelow.swap (h : W.HasLengthsBelow r D) :
    W.swap.HasLengthsBelow r D.swap := by
  intro E le
  rw [swap_obj, h _ ⟨le.2,le.1⟩, mul_comm E.1.width⁺]
  rfl

lemma HasLengths.nonneg (h : W.HasLengths r) : 0 ≤ r := by
  have hh := len_nonneg (W.obj (Pole.H,Pole.H))
  simpa [h _] using hh


lemma HasLengthsBelow.law (h : W.HasLengthsBelow r D) (hr : 0 ≤ r) :
    (W.model D).HasLawBelow r D where
  nonneg := hr
  lengths he := by rw [W.size_model, inf_eq_left.mpr he, h _ he]
  meet _ _ := W.model_meet ..

lemma HasLengths.law (h : W.HasLengths r) (D) :
    (W.model D).HasLawBelow r D :=
  (h.below D).law h.nonneg

variable (W) [SubobjectComplete C]


lemma size_model_vanish (le : D ≤ D') (p) :
    size ((W.model D').vanish D p) = size (W.vanish D p) := by
  rw [← W.vanish_push le]
  exact rk_of_mono ((W.vanish D p).arrow ≫ W.incl le)

lemma size_model_kernel (le : D ≤ D') (P) :
    size ((W.model D').kernel D P) = size (W.kernel D P) := by
  rw [← W.kernel_push le]
  exact rk_of_mono ((W.kernel D P).arrow ≫ W.incl le)

end Lengths

end PairSheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
