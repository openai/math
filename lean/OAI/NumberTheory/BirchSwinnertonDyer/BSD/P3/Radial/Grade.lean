module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Mix
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import Mathlib.Topology.Instances.ENNReal.Lemmas


@[expose] public section
noncomputable section
universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits
open SharedCat FM Filter
open scoped ENNReal

variable {C : Type u} [Category.{v} C] [Abelian C] {L : C} {ι : Type} [Fintype ι]

/-!
# Taking diagonal blocks along a finite list of total thresholds

On operators triangular for total this preserves products and cannot increase rank.
For a high/low decomposition, pinching one such operator to diagonal blocks amounts
to the sum (high→all) + (all→low).
-/

section

namespace Cuts

variable (S : Cuts ι L) {m n : L ⟶ L}

local notation "HH" a:max => high total a

/-- Pinch to diagonal blocks at a single threshold (formula valid on triangular
operators). -/
def pinchOne (a : ℝ) (m : L ⟶ L) : L ⟶ L :=
  (S.P (HH a) ≫ m) + (m ≫ S.P (HH a)ᶜ)

/-- Take diagonal blocks. -/
def pinch : List ℝ → (L ⟶ L) → (L ⟶ L)
  | [], m => m
  | a :: l, m => S.pinchOne a (pinch l m)

section
variable {f : Form ι}

omit [Fintype ι] in
lemma raises_cut (s : Zone ι) : S.Raises (S.P s) f :=
  fun _ _ => S.ev_cut _

variable {S}

omit [Fintype ι] in
lemma Raises.comp_pin (hm : S.Raises m f) (hn : S.Raises n f) :
    S.Raises (m ≫ n) f := by
  intro u a h
  rw [ap_comp]
  exact hn (hm h)

omit [Fintype ι] in
lemma Raises.add_pin (hm : S.Raises m f) (hn : S.Raises n f) :
    S.Raises (m + n) f := by
  intro u a h
  rw [ap_add]
  exact S.ev_add (hm h) (hn h)

lemma Raises.pinchOne (hm : S.Raises m f) (a) : S.Raises (S.pinchOne a m) f :=
  ((S.raises_cut _).comp_pin hm).add_pin (hm.crop _)

lemma Raises.pinch (hm : S.Raises m f) (l) : S.Raises (S.pinch l m) f := by
  induction l with
  | nil => exact hm
  | cons a _ ih => exact ih.pinchOne a

end

lemma pinchOne_add (a) (m n) : S.pinchOne a (m + n) = S.pinchOne a m + S.pinchOne a n := by
  simp only [pinchOne, Preadditive.comp_add, Preadditive.add_comp]
  exact add_add_add_comm ..

lemma pinch_add (l) (m n) : S.pinch l (m + n) = S.pinch l m + S.pinch l n := by
  induction l with
  | nil => rfl
  | cons a _ ih => simp only [pinch, ih, pinchOne_add]

lemma pinchOne_fixed (a) (hm : S.P (HH a) ≫ m = m ≫ S.P (HH a)) : S.pinchOne a m = m := by
  rw [pinchOne, hm, S.compl, Preadditive.comp_sub, Category.comp_id, add_sub_cancel]

lemma pinch_P (l) (s) : S.pinch l (S.P s) = S.P s := by
  induction l with
  | nil => rfl
  | cons a _ ih => rw [pinch, ih, S.pinchOne_fixed a (S.comm ..)]

lemma pinchOne_left (a) (hm : S.Raises m total) :
    S.P (HH a) ≫ S.pinchOne a m = S.P (HH a) ≫ m := by
  rw [pinchOne, Preadditive.comp_add, ← Category.assoc, S.idempotent, S.compl,
    Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, raises_iff.mp hm, sub_self,
    add_zero]

lemma pinchOne_right (a) (hm : S.Raises m total) :
    S.pinchOne a m ≫ S.P (HH a) = S.P (HH a) ≫ m := by
  rw [pinchOne, Preadditive.add_comp, Category.assoc, raises_iff.mp hm, Category.assoc, S.comp]
  simp

lemma pinchOne_lo (a) (hm : S.Raises m total) :
    S.P (HH a)ᶜ ≫ S.pinchOne a m = m ≫ S.P (HH a)ᶜ := by
  rw [S.compl, Preadditive.sub_comp, S.pinchOne_left a hm, Category.id_comp, pinchOne,
    add_sub_cancel_left, S.compl]

lemma pinchOne_comp (a) (hm : S.Raises m total) (hn : S.Raises n total) :
    S.pinchOne a (m ≫ n) = S.pinchOne a m ≫ S.pinchOne a n := by
  rw [pinchOne, pinchOne, Preadditive.add_comp]
  congr 1
  · rw [← Category.assoc, ← raises_iff.mp hm a, Category.assoc, Category.assoc m,
      Category.assoc, Category.assoc m, S.pinchOne_left a hn]
  · rw [Category.assoc, Category.assoc, S.pinchOne_lo a hn]

lemma pinch_comp (l) (hm : S.Raises m total) (hn : S.Raises n total) :
    S.pinch l (m ≫ n) = S.pinch l m ≫ S.pinch l n := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pinch, pinch, pinch, ih, S.pinchOne_comp a (hm.pinch l) (hn.pinch l)]

lemma pinch_comm (l) (hm : S.Raises m total) {a : ℝ} (h : a ∈ l) :
    S.pinch l m ≫ S.P (HH a) = S.P (HH a) ≫ S.pinch l m := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    have k := hm.pinch l
    rw [pinch]
    rcases List.mem_cons.mp h with rfl|h'
    · rw [S.pinchOne_right a k, S.pinchOne_left a k]
    rw [← S.pinchOne_fixed b (S.comm (HH b) (HH a)),
      ← S.pinchOne_comp b k (S.raises_cut _), ← S.pinchOne_comp b (S.raises_cut _) k,
      ih h']

variable [LengthInf C]

lemma erk_pinchOne (a) (hm : S.Raises m total) :
    erk (S.pinchOne a m) ≤ erk m := by
  apply (erk_add_le ..).trans
  rw [← esize_inf_add_erk_comp m (S.P (HH a)ᶜ)]
  apply add_le_add_left
  rw [← esize_imageSubobject]
  apply esize_mono
  rw [FM.le_iff]
  intro u hu
  obtain ⟨v, rfl⟩ := (FM.mem_imageSubobject ..).mp hu
  rw [ap_comp, FM.mem_inf]
  constructor
  · exact (FM.mem_imageSubobject ..).mpr ⟨_, rfl⟩
  · rw [FM.mem_kernelSubobject, S.ap_compl, S.high_iff.mp (hm (S.cut_high ..)), sub_self]

lemma erk_pinch (l) (hm : S.Raises m total) :
    erk (S.pinch l m) ≤ erk m := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact (S.erk_pinchOne a (hm.pinch l)).trans ih

end Cuts

end

/-!
# Fine grading

Taking a rank ultralimit after pinching along finite lists. We encapsulate
the rank ultralimit API in `Lens`. Gives a graded system. The crucial rank
comparison when changing grading used for the rescaled-pair argument
is here too.
-/

section

open scoped Topology

universe v' u'
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [LengthInf C] [LengthInf D]

/-- Rank ultralimit into a second category. -/
structure Lens (C : Type u) [Category.{v} C] [Abelian C] [LengthInf C]
    (D : Type u') [Category.{v'} D] [Abelian D] [LengthInf D] where
  obj : C → D
  glass {X Y : C} : (Finset ℝ → (X ⟶ Y)) →+ (obj X ⟶ obj Y)
  id {X} : glass (fun _ => 𝟙 X) = 𝟙 (obj X)
  comp {X Y Z} (m : _ → (X ⟶ Y)) (n : _ → (Y ⟶ Z)) :
    glass (fun i => m i ≫ n i) = glass m ≫ glass n
  filter : Ultrafilter (Finset ℝ)
  finer : (filter : Filter (Finset ℝ)) ≤ atTop
  tends {X Y} (m : _ → (X ⟶ Y)) : Tendsto (fun i => erk (m i)) filter (𝓝 (erk (glass m)))

namespace Lens
variable (A : Lens C D)

variable {X Y Z : C}

lemma congr {m n : _ → (X ⟶ Y)} (h : ∀ᶠ i in (A.filter : Filter _), m i = n i) :
    A.glass m = A.glass n := by
  rw [← sub_eq_zero, ← map_sub, ← erk_eq_zero]
  apply tendsto_nhds_unique (A.tends _)
  exact tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi])

def lift : (X ⟶ Y) →+ (A.obj X ⟶ A.obj Y) where
  toFun m := A.glass fun _ => m
  map_zero' := map_zero A.glass
  map_add' _ _ := map_add A.glass (fun _ => _) (fun _ => _)

lemma lift_id : A.lift (𝟙 L) = 𝟙 (A.obj L) := A.id
lemma lift_comp (m : X ⟶ Y) (n : Y ⟶ Z) :
    A.lift (m ≫ n) = A.lift m ≫ A.lift n := A.comp (fun _ => _) (fun _ => _)
lemma erk_lift (m : X ⟶ Y) : erk (A.lift m) = erk m :=
  tendsto_nhds_unique (A.tends (fun _ => m)) tendsto_const_nhds

include A in
lemma isIso_nsmul (p : ℕ) (h : IsIso (p • 𝟙 L)) : IsIso (p • 𝟙 (A.obj L)) := by
  rw [← A.lift_id, ← map_nsmul]
  exact ⟨A.lift (inv (p • 𝟙 L)),
    by rw [← A.lift_comp, IsIso.hom_inv_id, A.lift_id],
    by rw [← A.lift_comp, IsIso.inv_hom_id, A.lift_id]⟩

end Lens

namespace Cuts

variable (S : Cuts ι L) (A : Lens C D) {m n : L ⟶ L}

omit [Fintype ι] in
def grade : Cuts ι (A.obj L) where
  P s := A.lift (S.P s)
  top := by rw [S.top, A.lift_id]
  compl s := by rw [S.compl, map_sub, A.lift_id]
  comp s t := by rw [← A.lift_comp, S.comp]
  neg f a h := by rw [S.neg _ _ h]

omit [Fintype ι] in
lemma erk_grade (s) : erk ((S.grade A).P s) = erk (S.P s) := A.erk_lift _

omit [Fintype ι] in
lemma regular_grade (hr : S.Regular) : (S.grade A).Regular where
  lt_top s hs := (S.erk_grade A s).symm ▸ hr.lt_top s hs
  cont s hs f a c hc := by simp only [erk_grade]; exact hr.cont s hs f a c hc

/-- Take the diagonal blocks in the fine grading. -/
def diag (m : L ⟶ L) : (A.obj L) ⟶ (A.obj L) := A.glass (fun i => S.pinch i.toList m)

lemma diag_add (m n) : S.diag A (m+n) = S.diag A m + S.diag A n := by
  rw [diag, diag, diag, ← map_add]
  exact congrArg A.glass (funext fun _ => S.pinch_add ..)

lemma diag_P (s) : S.diag A (S.P s) = (S.grade A).P s := by
  simp only [diag, pinch_P]; rfl

lemma diag_comp (hm : S.Raises m total) (hn : S.Raises n total) :
    S.diag A (m ≫ n) = S.diag A m ≫ S.diag A n := by
  rw [diag, diag, diag, ← A.comp]
  exact congrArg A.glass (funext fun _ => S.pinch_comp _ hm hn)

lemma erk_diag (hm : S.Raises m total) : erk (S.diag A m) ≤ erk m :=
  le_of_tendsto' (A.tends (fun i => S.pinch i.toList m)) (fun _ => S.erk_pinch _ hm)

lemma diag_comm (hm : S.Raises m total) (a) :
    S.diag A m ≫ (S.grade A).P (high total a) =
      (S.grade A).P (high total a) ≫ S.diag A m := by
  change A.glass _ ≫ A.glass (fun _ => S.P (high total a)) =
    A.glass (fun _ => S.P (high total a)) ≫ A.glass _
  rw [← A.comp, ← A.comp]
  apply A.congr
  apply A.finer
  filter_upwards [eventually_ge_atTop ({a} : Finset ℝ)] with i hi
  exact S.pinch_comm _ hm (Finset.mem_toList.mpr (hi (by simp)))

/-- Comparing ranks under change of grading. If after one grading the operator
already respects the cuts of the other grading, taking diagonal blocks in the other
filtration first doesn't affect the former graded operator; its rank is therefore
at most the rank in the other grading. Use both ways. -/
lemma erk_diag_compare (T : Cuts ι L) (f : Form ι)
    (h : ∀ a, T.P (high total a) = S.P (high f a))
    (hm : S.Raises m total)
    (hf : (S.grade A).Level (S.diag A m) f) :
    erk (S.diag A m) ≤ erk (T.diag A m) := by
  have inv (l) : S.Raises (T.pinch l m) total ∧
      S.diag A (T.pinch l m) = S.diag A m := by
    induction l with
    | nil => exact ⟨hm, rfl⟩
    | cons a _ ih =>
      have h' : T.P (high total a)ᶜ = S.P (high f a)ᶜ := by rw [T.compl, S.compl, h]
      rw [pinch, pinchOne, h, h']
      refine ⟨((S.raises_cut _).comp_pin ih.1).add_pin (ih.1.crop _), ?_⟩
      rw [diag_add, S.diag_comp A (S.raises_cut _) ih.1, S.diag_comp A ih.1 (S.raises_cut _),
        ih.2, diag_P, diag_P, ← level_iff.mp hf, (S.grade A).compl, Preadditive.comp_sub,
        Category.comp_id, add_sub_cancel]
  refine ge_of_tendsto' (A.tends (fun i => T.pinch i.toList m)) (fun i => ?_)
  rw [← (inv i.toList).2]
  exact S.erk_diag A (inv _).1

end Cuts

namespace Steps

variable (R : Steps ι L) (A : Lens C D)

/-- Fine grading of a filtered system. -/
def grade : Steps ι (A.obj L) where
  toCuts := R.toCuts.grade A
  W e I := R.diag A (R.W e I)
  proj e I := by rw [← R.diag_P, ← R.diag_comp A (R.raises_total ..) (R.raises_cut _), R.proj]
  incl e I := by rw [← R.diag_P, ← R.diag_comp A (R.raises_cut _) (R.raises_total ..), R.incl]
  shrink e f I J h k := by
    rw [← R.diag_comp A (R.raises_total ..) (R.raises_total ..), R.shrink _ _ _ _ h k]
  leaf e f I J h := by
    rw [← R.diag_comp A (R.raises_total ..) (R.raises_total ..),
      ← R.diag_comp A (R.raises_total ..) ((R.raises_total ..).comp_pin (R.raises_total ..)),
      R.leaf _ _ _ _ h]
  triangle e f g I J K h k l w := by
    rw [← R.diag_comp A (R.raises_total ..) (R.raises_total ..),
      ← R.diag_comp A (R.raises_total ..) ((R.raises_total ..).comp_pin (R.raises_total ..)),
      R.triangle _ _ _ _ _ _ h k l w]
  spec e I k h a := by
    rw [← R.diag_P, ← R.diag_comp A (R.raises_total ..) (R.raises_cut _),
      ← R.diag_comp A (R.raises_cut _) (R.raises_total ..), R.spec _ _ _ h]
  tri e I a := by
    rw [R.diag_comm A (R.raises_total ..), ← Category.assoc, Cuts.idempotent]

lemma grade_graded : (R.grade A).Graded := fun _ _ => R.diag_comm A (R.raises_total ..)
lemma grade_regular (hr : R.Regular) : (R.grade A).Regular := R.toCuts.regular_grade A hr

end Steps
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial
