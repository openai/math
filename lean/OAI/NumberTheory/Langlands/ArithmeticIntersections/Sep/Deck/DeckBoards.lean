module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Finite ordered boards for the shuffle category model

Ambient addresses are pairs (bath letter, rational). The order symmetry
group acts transitively on finite sets of addresses at each weight. Using
this ambient space avoids coherence bookkeeping for relabelling orders.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Deck

open scoped Classical
variable {B : Type}

open Order Order.PartialIso

/-- Back-and-forth as in `Order.iso_of_countable_dense`, starting at `p`. -/
lemma extend_partial (p : PartialIso ℚ ℚ) :
    ∃ e : ℚ ≃o ℚ, ∀ x y, (x,y) ∈ p.val → e x = y := by
  let D := Sum.elim (definedAtLeft (α := ℚ) ℚ) (definedAtRight ℚ)
  let I := idealOfCofinals p D
  let f x := funOfIdeal x I (cofinal_meets_idealOfCofinals p D (.inl x))
  let g y := invOfIdeal y I (cofinal_meets_idealOfCofinals p D (.inr y))
  have consistent (x y : ℚ) (q : PartialIso ℚ ℚ) (hq : q ∈ I)
      (z : ℚ) (hz : (z,y) ∈ q.val) : cmp x z = cmp (f x).val y := by
    obtain ⟨r,hr,hx⟩ := (f x).property
    obtain ⟨s,_,rs,qs⟩ := I.directed _ hr _ hq
    exact s.property _ (rs hx) _ (qs hz)
  refine ⟨OrderIso.ofCmpEqCmp (fun x => (f x).val) (fun y => (g y).val) ?_, fun x y h => ?_⟩
  · intro x y
    obtain ⟨q,hq,h⟩ := (g y).property
    exact consistent x y q hq _ h
  · have := consistent x y p (mem_idealOfCofinals p D) x h
    change (f x).val = y
    simpa using this.symm

lemma order_move (s t : Finset ℚ) (h : s.card = t.card) :
    ∃ e : ℚ ≃o ℚ, ∀ x, e x ∈ t ↔ x ∈ s := by
  let f : s ≃o t := (s.orderIsoOfFin h).symm.trans (t.orderIsoOfFin rfl)
  let p : PartialIso ℚ ℚ :=
    ⟨s.attach.image (fun x => (x.val, (f x).val)), by
      intro _ hx _ hy
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
      exact (f.strictMono.cmp_map_eq x y).symm⟩
  obtain ⟨e,he⟩ := extend_partial p
  have hh (x : s) : e x.val = (f x).val :=
    he _ _ (Finset.mem_image.mpr ⟨x,Finset.mem_attach ..,rfl⟩)
  refine ⟨e, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨y,hy⟩ := f.surjective ⟨e x,h⟩
    have : y.val = x := e.injective ((hh y).trans (congrArg Subtype.val hy))
    exact this ▸ y.prop
  · exact (hh ⟨x,h⟩).symm ▸ (f ⟨x,h⟩).prop

abbrev Board (B : Type) := Finset (B × ℚ)
abbrev Shift (B : Type) := B → ℚ ≃o ℚ

def weight (s : Board B) : Multiset B := s.val.map Prod.fst

def slot (e : Shift B) : (B × ℚ) ≃ (B × ℚ) where
  toFun x := (x.1, e x.1 x.2)
  invFun x := (x.1, (e x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

def move (e : Shift B) (s : Board B) : Board B := s.map (slot e).toEmbedding

variable (e f : Shift B) (s t : Board B)

@[simp] lemma weight_empty : weight (∅ : Board B) = 0 := rfl

@[simp] lemma weight_singleton (x : B × ℚ) : weight {x} = {x.1} := rfl

lemma weight_union (d : Disjoint s t) : weight (s ∪ t) = weight s + weight t := by
  rw [← Finset.disjUnion_eq_union _ _ d]
  exact Multiset.map_add _ _ _

@[simp] lemma weight_card : (weight s).card = s.card := by simp [weight]

@[simp] lemma weight_eq_zero : weight s = 0 ↔ s = ∅ := by
  rw [← Multiset.card_eq_zero,weight_card,Finset.card_eq_zero]

lemma weight_eq_singleton (b : B) :
    weight s = {b} ↔ ∃ q : ℚ, s = {(b,q)} := by
  refine ⟨fun h => ?_, by rintro ⟨q,rfl⟩; rfl⟩
  obtain ⟨⟨b',q⟩,rfl⟩ := Finset.card_eq_one.mp (by rw [← weight_card,h]; simp)
  simp only [weight_singleton, Multiset.singleton_inj] at h
  exact ⟨q, by rw [h]⟩

@[simp] lemma weight_move : weight (move e s) = weight s := by
  simp [weight,move]
  rfl

@[simp] lemma slot_one (x : B × ℚ) : slot 1 x = x := rfl

lemma slot_mul (x : B × ℚ) : slot (e * f) x = slot e (slot f x) := rfl

@[simp] lemma slot_mem_move (x : B × ℚ) : slot e x ∈ move e s ↔ x ∈ s := by
  simp [move]

@[simp] lemma move_one : move 1 s = s := Finset.map_refl

lemma move_mul : move (e * f) s = move e (move f s) :=
  (Finset.map_map (slot f).toEmbedding (slot e).toEmbedding s).symm

@[simp] lemma move_empty : move e ∅ = ∅ := rfl

@[simp] lemma move_singleton (x : B × ℚ) : move e {x} = {slot e x} := rfl

@[simp] lemma move_union : move e (s ∪ t) = move e s ∪ move e t := Finset.map_union _ _

@[simp] lemma disjoint_move : Disjoint (move e s) (move e t) ↔ Disjoint s t :=
  Finset.disjoint_map _

@[simp] lemma inv_move : move e⁻¹ (move e s) = s := by simp [← move_mul]

@[simp] lemma move_inv : move e (move e⁻¹ s) = s := by simp [← move_mul]

def lane (s : Board B) (b : B) : Finset ℚ := ({x ∈ s | b = x.1}).image Prod.snd

@[simp] lemma mem_lane (b : B) (q : ℚ) : q ∈ lane s b ↔ (b,q) ∈ s := by
  simp [lane]

lemma card_lane (b : B) : (lane s b).card = (weight s).count b := by
  rw [weight, Multiset.count_map]
  apply Finset.card_image_iff.mpr
  intro x hx y hy h
  exact Prod.ext ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2) h

lemma exists_move (h : weight s = weight t) : ∃ e, move e s = t := by
  choose e he using fun b => order_move (lane s b) (lane t b) (by rw [card_lane,h,card_lane])
  refine ⟨e, ?_⟩
  ext x
  obtain ⟨⟨b,q⟩,rfl⟩ := (slot e).surjective x
  rw [slot_mem_move]
  simpa [slot] using (he b q).symm

lemma slot_eq (h : move e s = move f s) {x} (hx : x ∈ s) : slot e x = slot f x := by
  obtain ⟨b,q⟩ := x
  let lift (g : Shift B) (hg : move g s = move f s) :
      lane s b ≃o lane (move f s) b :=
    { toEquiv := (g b).toEquiv.subtypeEquiv (fun p => by
        rw [← hg]
        simpa [slot] using (slot_mem_move g s (b,p)).symm)
      map_rel_iff' := (g b).le_iff_le }
  exact Prod.ext rfl (congrArg (fun o : lane s b ≃o lane (move f s) b =>
    (o ⟨q,(mem_lane ..).mpr hx⟩).val) (Subsingleton.elim (lift e h) (lift f rfl)))

lemma move_eq (h : move e s = move f s) (ht : t ⊆ s) : move e t = move f t := by
  simp only [move, Finset.map_eq_image]
  exact Finset.image_congr (fun _ hx => slot_eq e f s h (ht hx))

lemma exists_away (w : Multiset B) : ∃ t, weight t = w ∧ Disjoint s t := by
  induction w using Multiset.induction with
  | empty => exact ⟨∅,rfl,by simp⟩
  | @cons b w ih =>
    obtain ⟨t,rfl,d⟩ := ih
    have : Infinite ℚ := Infinite.of_injective _ (Nat.cast_injective (R := ℚ))
    obtain ⟨q,n⟩ := Infinite.exists_notMem_finset (lane (s ∪ t) b)
    simp at n
    refine ⟨{(b,q)} ∪ t, ?_, ?_⟩
    · rw [weight_union _ _ (by simpa using n.2), weight_singleton, Multiset.singleton_add]
    · simpa [Finset.disjoint_union_right,d] using n.1

/-- Representative board for a weight. -/
def standard (w : Multiset B) : Board B := (exists_away ∅ w).choose

@[simp] lemma weight_standard (w : Multiset B) : weight (standard w) = w :=
  (exists_away ∅ w).choose_spec.1

@[simp] lemma standard_zero : standard (0 : Multiset B) = ∅ :=
  (weight_eq_zero _).mp (weight_standard 0)

/-- Standard to given board. -/
def enter (s : Board B) : Shift B :=
  (exists_move _ s (weight_standard _)).choose

lemma enter_move {w} (hw : weight s = w) :
    move (enter s) (standard w) = s := by
  subst w
  exact (exists_move _ _ (weight_standard _)).choose_spec

end Deck
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
