module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Clone.Tags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Quotient


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Subobject

namespace BSD.P2.Clone
open SharedCat Gauss

universe u

variable {C D : TensorCat.{u}} {ι : Type} [Fintype ι] {x : ι → C} {y : ι → D} {X : C} {Y : D}

def stack (f : ∀ i, x i ⟶ X) (U : ∀ i, Subobject (x i)) : Subobject X :=
  Finset.univ.sup fun i => (U i).push (f i)

structure IsSum (f : ∀ i, x i ⟶ X) : Prop where
  top : stack f (fun _ => ⊤) = ⊤
  total : len X = ∑ i, len (x i)

variable {f : ∀ i, x i ⟶ X} {g : ∀ i, y i ⟶ Y}

private lemma stack_bot : stack f (fun _ => ⊥) = ⊥ := by simp [stack]

private lemma stack_mono : Monotone (stack f) :=
  fun _ _ h => Finset.sup_mono_fun fun _ _ => push_mono _ (h _)

private lemma stack_sup (U V : ∀ i, Subobject (x i)) :
    stack f (fun i => U i ⊔ V i) = stack f U ⊔ stack f V := by
  simp only [stack, push_sup]
  rw [← Finset.sup_sup]; rfl

private lemma IsSum.size_stack (hf : IsSum f) (U : ∀ i, Subobject (x i)) :
    size (stack f U) = ∑ i, size (U i) := by
  have d (A B : ∀ i, Subobject (x i)) :
      dirDist (stack f A) (stack f B) ≤ ∑ i, dirDist (A i) (B i) :=
    (dirDist_finset_sup_le ..).trans (Finset.sum_le_sum fun i _ => dirDist_push_le (f i) _ _)
  apply le_antisymm
  · simpa [stack_bot, dirDist] using d U fun _ => ⊥
  · simpa only [hf.top, dirDist, top_inf_eq, size_top, hf.total, Finset.sum_sub_distrib,
      sub_le_sub_iff_left] using d (fun _ => ⊤) U

private lemma IsSum.stack_inf (hf : IsSum f) (U V : ∀ i, Subobject (x i)) :
    stack f (fun i => U i ⊓ V i) = stack f U ⊓ stack f V := by
  refine eq_of_le_of_size_eq (le_inf (stack_mono (fun _ => inf_le_left))
    (stack_mono (fun _ => inf_le_right))) ?_
  rw [← add_left_inj (size (stack f U ⊔ stack f V)), LengthLattice.isSize.modular, ← stack_sup]
  simp only [hf.size_stack, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => LengthLattice.isSize.modular _ _

private lemma isSum_ι (x : ι → C) : IsSum (biproduct.ι x) := by
  refine ⟨?_,len_biproduct x⟩
  rw [← kernel_proj (stack ..), kernel_eq_top_iff]
  refine biproduct.hom_ext' _ _ fun i => ?_
  rw [comp_zero, ← image_le_kernel_iff, kernel_proj, ← push_top]
  exact Finset.le_sup (f := fun j => push (biproduct.ι x j) ⊤) (Finset.mem_univ i)

private lemma stack_tensor (U : ∀ i, Subobject (x i)) {Z : C} (V : Subobject Z) :
    (stack f U).tensor V = stack (fun i => f i ▷ Z) (fun i => (U i).tensor V) := by
  simp only [stack, push_tensor_whiskerRight]
  induction Finset.univ (α := ι) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sup_cons, Finset.sup_cons, sup_tensor, ih]

private lemma IsSum.whisker (hf : IsSum f) (Z : C) : IsSum (fun i => f i ▷ Z) where
  top := by
    simpa [hf.top] using (stack_tensor (f := f) (fun _ => ⊤) (⊤ : Subobject Z)).symm
  total := by simp_rw [len_tensor, hf.total, Finset.sum_mul]

/-- Formwise relation on block tags. -/
def stackRel (f : ∀ i, x i ⟶ X) (g : ∀ i, y i ⟶ Y)
    (R : ∀ i, Subobject (x i) → Subobject (y i) → Prop)
    (S : Subobject X) (T : Subobject Y) : Prop :=
  ∃ U V, (∀ i, R i (U i) (V i)) ∧ S = stack f U ∧ T = stack g V

private lemma IsSum.link (hf : IsSum f) (hg : IsSum g) {R}
    (h : ∀ i, RoomLink (R i)) : RoomLink (stackRel f g R) where
  bot := ⟨_,_,fun i => (h i).bot,stack_bot.symm,stack_bot.symm⟩
  inf := by
    rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
    exact ⟨_,_,fun i => (h i).inf (r i) (s i),(hf.stack_inf ..).symm,(hg.stack_inf ..).symm⟩
  sup := by
    rintro _ _ _ _ ⟨_,_,r,rfl,rfl⟩ ⟨_,_,s,rfl,rfl⟩
    exact ⟨_,_,fun i => (h i).sup (r i) (s i),(stack_sup ..).symm,(stack_sup ..).symm⟩
  size_eq := by
    rintro _ _ ⟨_,_,r,rfl,rfl⟩
    rw [hf.size_stack, hg.size_stack]
    exact Finset.sum_congr rfl fun i _ => (h i).size_eq (r i)

lemma World.sum (W : World C D) (hf : IsSum f) (hg : IsSum g) {tags}
    (h : ∀ i, W.keeps ⟨x i,y i,tags i⟩) :
    W.keeps ⟨X,Y,stackRel f g tags⟩ := by
  apply W.saturate
  intro z hz
  choose R r top t using fun i => hz.2 _ (h i)
  have F := hf.whisker z.x
  have G := hg.whisker z.y
  refine ⟨_, F.link G r, ⟨_,_,top,F.top.symm,G.top.symm⟩, ?_⟩
  rintro _ _ (⟨_,_,⟨_,_,s,rfl,rfl⟩,rfl,rfl⟩|⟨_,_,s,rfl,rfl⟩)
  · rw [stack_tensor, stack_tensor]
    exact ⟨_,_,fun i => t i (Card.tag_left _ (s i)),rfl,rfl⟩
  · rw [← hf.top, ← hg.top, stack_tensor, stack_tensor]
    exact ⟨_,_,fun i => t i (Card.tag_right _ s),rfl,rfl⟩

lemma Desk.covers_sum (d : Desk C) (hf : IsSum f) {L : ∀ i, Subobject (x i) → Prop}
    (h : ∀ i, d.Covers (x i) (L i)) :
    d.Covers X (fun S => ∃ U, (∀ i, L i (U i)) ∧ S = stack f U) := by
  choose y tags k t using h
  refine ⟨_,_,d.world.sum hf (isSum_ι y) k, ?_⟩
  rintro _ ⟨U,u,rfl⟩
  choose V v using fun i => t i _ (u i)
  exact ⟨_,_,_,v,rfl,rfl⟩

end BSD.P2.Clone

end OAI.NumberTheory.BirchSwinnertonDyer
