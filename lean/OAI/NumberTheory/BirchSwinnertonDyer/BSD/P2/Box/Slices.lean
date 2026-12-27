module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Mass

/-!
# Rectangle subdivisions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Box
open SharedCat

variable {I : Type} {r : Pole}
variable {D E F : Box I r} {i : I} {K G : Cut Pole}

def lower (D : Box I r) (i : I) (K : Cut Pole) :=
  D.update i (D i - K.val)

def higher (D : Box I r) (i : I) (K : Cut Pole) :=
  D.update i (D i + K.val)

structure Rise (i : I) (K : Cut Pole) (D E : Box I r) : Prop where
  on_axis : E i = D i + K.val
  off (j : I) : j ≠ i → E j = D j

namespace Rise

lemma le (h : Rise i K D E) : D ≤ E := by
  intro j; obtain rfl|n := eq_or_ne j i
  · rw [h.on_axis]; exact le_add_of_nonneg_right K.property
  · rw [h.off _ n]

lemma lower (D : Box I r) (i K) : Rise i K (D.lower i K) D :=
  ⟨by simp [Box.lower],fun _ n => by simp [Box.lower,n]⟩

lemma higher (D : Box I r) (i K) : Rise i K D (D.higher i K) :=
  ⟨by simp [Box.higher],fun _ n => by simp [Box.higher,n]⟩

lemma off' (h : Rise i K D E) (j) (n : j ≠ i) : D j = E j := (h.off j n).symm

lemma less (h : Rise i K D E) : D i = E i - K.val := by rw [h.on_axis]; abel


lemma mono (h : Rise i K D E) (j : Rise i G F E) (k : G ≤ K) : D ≤ F := by
  intro x; obtain rfl|n := eq_or_ne x i
  · rw [h.less,j.less]; exact sub_le_sub le_rfl k
  · rw [h.off' _ n,j.off' _ n]

lemma split (h : Rise i G D E) (j : Rise i K F E)
    (a : apart K.val G.val) (w : (E i).width = K.val.width + G.val.width) :
    Split i E D F := by
  refine ⟨?_,h.off',j.off'⟩
  rw [h.less,j.less]
  have t := (Pole.apart_iff K.property G.property).mp a
  have s := inf_add_sup K.val G.val
  rw [t,zero_add] at s
  exact ⟨by rw [sup_comm, ← sub_inf, t, sub_zero],
    by rw [inf_comm, ← sub_sup, s]; simp [w]⟩

end Rise

structure Slice (i : I) (K G : Cut Pole) (D E : Box I r) : Prop extends Rise i G D E where
  sep : apart K.val G.val
  width : (D i).width = K.val.width

lemma Slice.split (h : Slice i K G D E) : Split i E D (E.lower i K) :=
  h.toRise.split (.lower ..) h.sep (by rw [h.on_axis, Pole.width_add, h.width])

lemma Rise.slice (h : Rise i G D E)
    (a : apart K.val G.val) (w : (E i).width = K.val.width + G.val.width) :
    Slice i K G D E :=
  ⟨h, a, by rw [h.less]; simp [w]⟩

/-- Cell collection. -/
structure Mesh (w : ℝ) where
  α : Type
  [fin : Fintype α]
  cell : α → Cut Pole
  separate : Pairwise (fun x y => apart (cell x).val (cell y).val)
  widths : ∑ x, (cell x).val.width = w

lemma val_sum {α : Type*} (s : Finset α) (f : α → Cut Pole) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (⟨⟨Subtype.val,rfl⟩,fun _ _ => rfl⟩ : Cut Pole →+ Pole) f s

lemma apart_sum {α : Type*} (K : Cut Pole) (s : Finset α) (f : α → Cut Pole)
    (h : ∀ i ∈ s, apart K.val (f i).val) :
    apart K.val (∑ i ∈ s, f i).val := by
  rw [Pole.apart_mul,val_sum,Finset.mul_sum]; exact Finset.sum_eq_zero fun i hi => Pole.apart_mul.mp (h i hi)

namespace Mesh
attribute [instance] fin
open scoped Classical SharedCat.Cut
open Finset

variable {w : ℝ} (M : Mesh w)

def part (s : Finset M.α) : Cut Pole := ∑ x ∈ s, M.cell x

abbrev rest (x : M.α) := M.part (univ.erase x)

lemma apart_rest (x : M.α) : apart (M.cell x).val (M.rest x).val :=
  apart_sum _ _ _ (fun _ hy => M.separate (Ne.symm (mem_erase.mp hy).1))

@[simp] lemma part_width (s : Finset M.α) :
    (M.part s).val.width = ∑ x ∈ s, (M.cell x).val.width := by
  rw [part,val_sum,← Pole.mass_eq_width,map_sum]; rfl

lemma cell_rest (x : M.α) : M.cell x + M.rest x = M.part univ :=
  add_sum_erase univ M.cell (mem_univ _)

variable (i E)

def region (s : Finset M.α) :=
  E.update i (E i - (M.part univ).val + (M.part s).val)

abbrev area (x : M.α) := M.region E i {x}

@[simp] lemma region_univ : M.region E i univ = E := by simp [region]

lemma rise (x : M.α) : Rise i (M.rest x) (M.area E i x) E := by
  refine ⟨?_, fun _ n => by simp [area,region,n]⟩
  have e : M.part {x} = M.cell x := by simp [part]
  simp [area,region,← M.cell_rest x,e,add_assoc]

lemma region_le (s) : M.region E i s ≤ E := by
  have t : M.part s ≤ M.part univ :=
    sum_le_sum_of_subset (subset_univ s)
  apply update_le_self.mpr
  exact (add_le_add le_rfl (show (M.part s).val ≤ (M.part univ).val from t)).trans_eq
    (sub_add_cancel ..)

variable {E i}
variable (hw : (E i).width = w)
include hw

lemma slice (x : M.α) : Slice i (M.cell x) (M.rest x) (M.area E i x) E :=
  (M.rise ..).slice (M.apart_rest x) (by
    rw [hw, ← Pole.width_add, ← Nonneg.coe_add, cell_rest, part_width, widths])

lemma width (s) : (M.region E i s i).width = (M.part s).val.width := by
  simp [region,hw,M.widths]


lemma fork {x s} (h : x ∉ s) :
    Split i (M.region E i (insert x s)) (M.area E i x) (M.region E i s) := by
  have e : M.part (insert x s) = M.cell x + M.part s := sum_insert h
  have e' : M.part {x} = M.cell x := by simp [part]
  refine Rise.split (K := M.cell x) (G := M.part s)
    ⟨?_,fun j n => by simp [area,region,n]⟩
    ⟨?_,fun j n => by simp [region,n]⟩ ?_ ?_
  · simp [area,region,e,e',add_assoc]
  · simp only [region,update_self,e,Nonneg.coe_add]; abel
  · exact apart_sum _ _ _ fun _ hy => M.separate (ne_of_mem_of_not_mem hy h).symm
  · rw [M.width hw, e, Nonneg.coe_add, Pole.width_add]

lemma volumes [Positive r] :
    ∑ x, (M.area E i x).volume = E.volume := by
  suffices ∀ s, ∑ x ∈ s, (M.area E i x).volume = (M.region E i s).volume by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, volume_zero _ i (by simp [M.width hw])]
  | @insert x s h ih => rw [sum_insert h,ih,(M.fork hw h).volume]

variable {C : Type*} [Category C] [Preadditive C]
variable (V : Box I r ⥤ C) [Binary V]


lemma detect {X} {f g : V.obj E ⟶ X}
    (h : ∀ x, inc V (M.rise E i x).le ≫ f = inc V (M.rise E i x).le ≫ g) :
    f = g := by
  have k : ∀ s, inc V (M.region_le E i s) ≫ f = inc V (M.region_le E i s) ≫ g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact (Binary.vanishes _ i (by simp [M.width hw])).eq_of_src ..
    | @insert x s e ih =>
      apply (M.fork hw e).ext V
      · rw [inc_trans_assoc,inc_trans_assoc,h x]
      · rwa [inc_trans_assoc,inc_trans_assoc]
  have j : E ≤ M.region E i univ := by simp
  have t := congrArg (inc V j ≫ ·) (k univ)
  simpa only [inc_trans_assoc,inc_id,Category.id_comp] using t

lemma orth {x y} (h : x ≠ y) :
    inc V (M.rise E i x).le ≫ (M.slice hw y).split.proj V = 0 := by
  have t : M.cell y ≤ M.rest x := single_le_sum (f:=M.cell) (fun _ _ => zero_le) (by simp [Ne.symm h])
  rw [← inc_trans_assoc V ((M.rise E i x).mono (.lower ..) t) (M.slice hw y).split.right,
    (M.slice hw y).split.right_proj V, comp_zero]

lemma recovery :
    (∑ x, (M.slice hw x).split.proj V ≫ inc V (M.rise E i x).le) = 𝟙 _ := by
  apply M.detect hw V
  intro x
  rw [Preadditive.comp_sum, sum_eq_single x, (M.slice hw x).split.left_proj_assoc V, Category.comp_id]
  · intro y _ h
    rw [← Category.assoc, M.orth hw V (Ne.symm h), zero_comp]
  · simp

end Mesh
end BSD.P2.Box

end OAI.NumberTheory.BirchSwinnertonDyer
