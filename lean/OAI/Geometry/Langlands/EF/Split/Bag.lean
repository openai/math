module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Fintype.Sets

/-!
# Bag calculus for radix splitting

Arrays of slots with activity bit and a payload. Finite bags of active entries.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

open Finset

variable {ι κ α β : Type} [Fintype ι] [Fintype κ]

/-- Full array as a bag. -/
def allBag (x : ι → α) : Multiset α := univ.val.map x

section All
variable (x : ι → α) (y : κ → α)

theorem mem_allBag (a : α) : a ∈ allBag x ↔ ∃ i, x i = a := by
  simp [allBag]

theorem card_allBag : (allBag x).card = Fintype.card ι := by
  simp [allBag]

theorem nodup_allBag : (allBag x).Nodup ↔ Function.Injective x := by
  rw [allBag, Multiset.nodup_map_iff_inj_on univ.nodup]
  simp [Function.Injective]

theorem allBag_sum : allBag x = ∑ i, ({x i} : Multiset α) := by
  simpa only [allBag, Finset.sum, Multiset.map_map] using!
    (allBag x).sum_map_singleton.symm

theorem count_allBag [DecidableEq α] (a : α) :
    (allBag x).count a = Fintype.card {i // x i = a} := by
  rw [Fintype.card_subtype, allBag, Multiset.count_map]
  simp [eq_comm (a := a)]
  rfl

theorem allBag_eq_iff :
    allBag x = allBag y ↔ ∃ e : ι ≃ κ, ∀ i, x i = y (e i) := by
  classical
  constructor
  · intro h
    let e a : {i // x i = a} ≃ {j // y j = a} :=
      Fintype.equivOfCardEq (by rw [← count_allBag x a, h, count_allBag])
    exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  · rintro ⟨e, he⟩
    rw [allBag_sum, allBag_sum]
    exact Fintype.sum_equiv e _ _ fun i => by rw [he]

theorem allBag_map (f : α → β) :
    allBag (fun i => f (x i)) = (allBag x).map f := by
  rw [allBag, allBag, Multiset.map_map]
  rfl

end All

/-- Array of flagged packets. -/
abbrev Row (ι α : Type) := ι → Bool × α

/-- Bag of active entries. -/
def bag (x : Row ι α) : Multiset α :=
  allBag (fun i : {i // (x i).1 = true} => (x i.1).2)

variable (x : Row ι α) (y : Row κ α)

theorem mem_bag (a : α) :
    a ∈ bag x ↔ ∃ i, (x i).1 = true ∧ (x i).2 = a := by
  simp [bag, mem_allBag]

theorem bag_eq_zero :
    bag x = 0 ↔ ∀ i, (x i).1 = false := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  simp [mem_bag]

theorem card_bag :
    (bag x).card = Fintype.card {i // (x i).1 = true} :=
  card_allBag _

theorem card_bag_le : (bag x).card ≤ Fintype.card ι :=
  (card_bag x).trans_le (Fintype.card_subtype_le _)

theorem nodup_bag :
    (bag x).Nodup ↔ ∀ i, (x i).1 = true → ∀ j, (x j).1 = true →
      (x i).2 = (x j).2 → i = j := by
  simp [bag, nodup_allBag, Function.Injective]

theorem bag_eq_iff :
    bag x = bag y ↔
      ∃ e : {i // (x i).1 = true} ≃ {j // (y j).1 = true},
        ∀ i, (x i.1).2 = (y (e i).1).2 :=
  allBag_eq_iff _ _

theorem bag_sum :
    bag x = ∑ i, if (x i).1 then ({(x i).2} : Multiset α) else 0 := by
  rw [bag, allBag_sum, ← sum_filter]
  symm
  exact sum_subtype (p := fun i => (x i).1 = true) _ (by simp) _

theorem bag_full (z : ι → α) :
    bag (fun i => (true, z i)) = allBag z := by
  simp [bag_sum, allBag_sum]

theorem bag_map (f : α → β) :
    bag (fun i => ((x i).1, f (x i).2)) = (bag x).map f :=
  allBag_map (fun i : {i // (x i).1 = true} => (x i.1).2) f

theorem bag_equiv (e : κ ≃ ι) :
    bag (fun j => x (e j)) = bag x := by
  rw [bag_sum, bag_sum]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem bag_prod (z : Row (ι × κ) α) :
    bag z = ∑ i, bag (fun j => z (i, j)) := by
  simp only [bag_sum, Fintype.sum_prod_type]

set_option backward.isDefEq.respectTransparency.types false in
theorem bag_merge :
    bag (Sum.elim x y) = bag x + bag y := by
  simp [bag_sum, Fintype.sum_sum_type]

theorem filter_sum (P : α → Prop) [DecidablePred P] (f : ι → Multiset α) :
    (∑ i, f i).filter P = ∑ i, (f i).filter P :=
  map_sum (⟨⟨_, Multiset.filter_zero P⟩, Multiset.filter_add P⟩ :
    Multiset α →+ Multiset α) _ _

theorem bag_filter (P : α → Prop) [DecidablePred P] :
    bag (fun i => ((x i).1 && decide (P (x i).2), (x i).2)) =
      (bag x).filter P := by
  rw [bag_sum, bag_sum, filter_sum]
  exact sum_congr rfl fun i _ => by cases (x i).1 <;> simp [Multiset.filter_singleton]

/-- Cut array by slot colors. -/
def slice {d : Type} [DecidableEq d] (color : ι → d) (a : d) : Row ι α :=
  fun i => ((x i).1 && decide (color i = a), (x i).2)

section Slice
variable {d : Type} [DecidableEq d] (f : ι → d) (a : d)

theorem mem_bag_slice (z : α) :
    z ∈ bag (slice x f a) ↔
      ∃ i, (x i).1 = true ∧ f i = a ∧ (x i).2 = z := by
  simp [mem_bag, slice, and_assoc]

theorem nodup_bag_slice (h : (bag x).Nodup) :
    (bag (slice x f a)).Nodup := by
  simp only [nodup_bag, slice, Bool.and_eq_true]
  exact fun i hi j hj => (nodup_bag x).mp h i hi.1 j hj.1

set_option backward.isDefEq.respectTransparency.types false in
theorem sum_bag_slice [Fintype d] :
    ∑ b, bag (slice x f b) = bag x := by
  simp only [bag_sum, slice]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases (x i).1 <;> simp

theorem bag_slice_fst [DecidableEq ι] (z : Row (ι × κ) α) (i : ι) :
    bag (slice z Prod.fst i) = bag (fun j => z (i,j)) := by
  rw [bag_prod]
  apply (sum_eq_single i ?_ (by simp)).trans
  · congr; funext j; simp [slice]
  · intro i' _ hne
    simp [bag_eq_zero, slice, hne]

end Slice

variable {d : Type} [DecidableEq d]

/-- Assign colors to `y` certifying equality, with inactive colors required to be `pad`. -/
def Coloring (f : ι → d) (pad : d) (g : κ → d) : Prop :=
  (∀ j, (y j).1 = false → g j = pad) ∧ ∀ b, bag (slice x f b) = bag (slice y g b)

namespace Coloring
variable {x y} {f : ι → d} {pad : d} {g : κ → d}

theorem sound [Fintype d] (h : Coloring x y f pad g) :
    bag x = bag y := by
  rw [← sum_bag_slice x f, ← sum_bag_slice y g]
  exact sum_congr rfl fun b _ => h.2 b

theorem lookup (h : Coloring x y f pad g) (j : κ) (hj : (y j).1 = true) :
    ∃ i, (x i).1 = true ∧ f i = g j ∧ (x i).2 = (y j).2 := by
  rw [← mem_bag_slice, h.2, mem_bag_slice]
  exact ⟨j, hj, rfl, rfl⟩

theorem unique {g' : κ → d} (hn : (bag x).Nodup)
    (h : Coloring x y f pad g) (h' : Coloring x y f pad g') :
    g = g' := by
  funext j
  cases hj : (y j).1 with
  | false => rw [h.1 j hj, h'.1 j hj]
  | true =>
    obtain ⟨i, hi, e, v⟩ := h.lookup j hj
    obtain ⟨i', hi', e', v'⟩ := h'.lookup j hj
    rw [← e, ← e', (nodup_bag x).mp hn i hi i' hi' (v.trans v'.symm)]

theorem complete (hn : (bag x).Nodup) (h : bag x = bag y) (f : ι → d) (pad : d) :
    ∃ g, Coloring x y f pad g := by
  have hex (j : κ) :
      ∃ b, ((y j).1 = false → b = pad) ∧
        ((y j).1 = true → ∃ i, (x i).1 = true ∧ f i = b ∧ (x i).2 = (y j).2) := by
    cases hj : (y j).1 with
    | false => simp
    | true =>
      obtain ⟨i, hi, e⟩ := (mem_bag x (y j).2).mp (by
        rw [h, mem_bag]
        exact ⟨j, hj, rfl⟩)
      exact ⟨f i, by simp, fun _ => ⟨i, hi, rfl, e⟩⟩
  choose g h0 hg using hex
  refine ⟨g, h0, fun b => ?_⟩
  apply ((nodup_bag_slice x f b hn).ext (nodup_bag_slice y g b (h ▸ hn))).mpr
  intro z
  rw [mem_bag_slice, mem_bag_slice]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩
    obtain ⟨j, hj, e⟩ := (mem_bag y (x i).2).mp (by
      rw [← h, mem_bag]
      exact ⟨i, hi, rfl⟩)
    obtain ⟨i', hi', v, e'⟩ := hg j hj
    obtain rfl := (nodup_bag x).mp hn i' hi' i hi (e'.trans e)
    exact ⟨j, hj, v.symm, e⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    exact hg j hj

end Coloring

section Fin

variable {n : ℕ}

/-- A compacted row has active entries first. -/
def Packed (z : Row (Fin n) α) : Prop :=
  ∀ i, (z i).1 = true ↔ i.val < (bag z).card

/-- Truncate to length m, or pad if shorter. -/
def resize (pad : α) (m : ℕ) (z : Row (Fin n) α) : Row (Fin m) α :=
  fun j => if h : j.val < n then z ⟨j.val, h⟩ else (false, pad)

/-- Resizing to m loses nothing if all active entries lie before m. -/
def Fits (m : ℕ) (z : Row (Fin n) α) : Prop :=
  ∀ i, (z i).1 = true → i.val < m

theorem Packed.fits {z : Row (Fin n) α} (h : Packed z)
    {m : ℕ} (hm : (bag z).card ≤ m) : Fits m z :=
  fun i hi => ((h i).mp hi).trans_le hm

theorem Fits.bag_resize {m : ℕ} {z : Row (Fin n) α} (h : Fits m z) (pad : α) :
    bag (resize pad m z) = bag z := by
  symm
  rw [bag_eq_iff]
  let f (i : {i // (z i).1 = true}) : Fin m := ⟨i.1.val, h i.1 i.2⟩
  have hf i : resize pad m z (f i) = z i.1 := dite_eq_left i.1.isLt
  let F (i) : {j // (resize pad m z j).1 = true} :=
    ⟨f i, by rw [hf]; exact i.2⟩
  have hF : Function.Bijective F := by
    constructor
    · intro i j e
      have ee := congrArg Fin.val (congrArg Subtype.val e)
      exact Subtype.ext (Fin.ext ee)
    · rintro ⟨j, hj⟩
      by_cases hlt : j.val < n
      · rw [resize, dite_eq_left hlt] at hj
        exact ⟨⟨⟨j.val, hlt⟩, hj⟩, rfl⟩
      · simp [resize, hlt] at hj
  exact ⟨Equiv.ofBijective F hF, fun i => congrArg Prod.snd (hf i).symm⟩

theorem bag_resize_of_le (pad : α) {m : ℕ} (h : n ≤ m) (z : Row (Fin n) α) :
    bag (resize pad m z) = bag z :=
  Fits.bag_resize (fun i _ => i.isLt.trans_le h) _

end Fin

end OAI.Geometry.Langlands.EF.Split
