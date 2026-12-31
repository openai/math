module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Leaf vectors

Finite sets of coordinates varying with the face. Store data only on
the specified index set but read with a default off it; resampling
handles both dropping and adding dummy/free entries.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

structure Vec (I : Finset ℕ) (α : Type*) where
  data : I → α

namespace Vec

variable {α : Type*} {I J K : Finset ℕ} {i j : ℕ} {u v : Vec I α}

def equiv : Vec I α ≃ (I → α) where
  toFun := data
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

def of (I : Finset ℕ) (f : ℕ → α) : Vec I α := ⟨fun i => f i⟩

instance [Inhabited α] : Inhabited (Vec I α) := ⟨of I default⟩
instance [Fintype α] : Fintype (Vec I α) := Fintype.ofEquiv _ equiv.symm
instance [PartialOrder α] : PartialOrder (Vec I α) :=
  PartialOrder.lift _ equiv.injective

variable [Inhabited α]

def val (u : Vec I α) (i : ℕ) := if hi : i ∈ I then u.data ⟨i,hi⟩ else default
instance : CoeFun (Vec I α) (fun _ => ℕ → α) := ⟨val⟩

lemma val_mem (u : Vec I α) (hi : i ∈ I) : u i = u.data ⟨i,hi⟩ := dite_eq_left hi

lemma outside (u : Vec I α) (hi : i ∉ I) : u i = default := dite_eq_right hi

lemma val_coe (u : Vec I α) (i : I) : u i = u.data i := val_mem u i.2

lemma of_apply (hi : i ∈ I) (f : ℕ → α) : of I f i = f i := val_mem _ hi

lemma ext (h : ∀ i ∈ I, u i = v i) : u = v :=
  equiv.injective (funext fun i =>
    (val_coe u i).symm.trans ((h i i.2).trans (val_coe v i)))

section
variable [PartialOrder α]

lemma le_iff : u ≤ v ↔ ∀ i ∈ I, u i ≤ v i := by
  constructor
  · intro h i hi
    rw [val_mem _ hi, val_mem _ hi]
    exact h _
  · intro h i
    change u.data i ≤ v.data i
    rw [← val_coe, ← val_coe]
    exact h i i.2

lemma val_le (h : u ≤ v) (i : ℕ) : u i ≤ v i := by
  by_cases hi : i ∈ I
  · exact le_iff.mp h i hi
  rw [outside _ hi, outside _ hi]

lemma lt_iff : u < v ↔ u ≤ v ∧ ∃ i ∈ I, u i < v i := by
  constructor
  · intro h
    refine ⟨h.le, ?_⟩
    by_contra! hn
    apply h.ne
    exact Vec.ext (fun i hi => ((val_le h.le i).eq_or_lt).resolve_right (hn i hi))
  · rintro ⟨h,i,_,hi⟩
    exact lt_of_le_of_ne h (fun e => hi.ne (congrArg (val · i) e))

omit [Inhabited α] in
lemma of_le {f g : ℕ → α} (h : ∀ i ∈ I, f i ≤ g i) : of I f ≤ of I g :=
  fun i => h i i.2

end

/-- Read on a different set of coordinates. -/
def see (u : Vec I α) (J : Finset ℕ) := of J u

lemma see_apply (u : Vec I α) (hi : i ∈ J) : u.see J i = u i := of_apply hi _

@[simp] lemma see_self (u : Vec I α) : u.see I = u := Vec.ext (fun _ hi => see_apply u hi)

lemma see_see (u : Vec I α) (h : I ∩ K ⊆ J) : (u.see J).see K = u.see K := by
  refine Vec.ext (fun i hi => ?_)
  rw [see_apply _ hi, see_apply _ hi]
  by_cases hj : i ∈ J
  · exact see_apply u hj
  have hn : i ∉ I := fun hm => hj (h (Finset.mem_inter.mpr ⟨hm,hi⟩))
  rw [outside _ hj, outside _ hn]

lemma see_le [PartialOrder α] (h : u ≤ v) (J : Finset ℕ) : u.see J ≤ v.see J :=
  of_le (fun i _ => val_le h i)

def set (u : Vec I α) (i : ℕ) (x : α) := of I (Function.update u.val i x)

lemma set_self (u : Vec I α) (hi : i ∈ I) (x : α) : u.set i x i = x := by
  rw [set, of_apply hi, Function.update_self]

lemma set_ne (u : Vec I α) (hne : j ≠ i) (x : α) : u.set i x j = u j := by
  by_cases hj : j ∈ I
  · rw [set, of_apply hj, Function.update_of_ne hne]
  rw [outside _ hj, outside _ hj]

lemma set_congr [PartialOrder α] {x y : α} (h : u ≤ v) (i : ℕ) (hxy : x ≤ y) :
    u.set i x ≤ v.set i y := by
  refine le_iff.mpr fun j hj => ?_
  by_cases e : j = i
  · subst j
    rw [set_self _ hj, set_self _ hj]
    exact hxy
  rw [set_ne _ e, set_ne _ e]
  exact val_le h _

@[simp] lemma set_same (u : Vec I α) (i : ℕ) : u.set i (u i) = u := by
  rw [set, Function.update_eq_self]
  exact see_self u

lemma set_le [PartialOrder α] {x : α} (h : x ≤ u i) : u.set i x ≤ u :=
  (set_congr le_rfl i h).trans_eq (set_same _ _)

lemma set_lt [PartialOrder α] {x : α} (hi : i ∈ I) (h : x < u i) : u.set i x < u :=
  lt_iff.mpr ⟨set_le h.le, i, hi, by rwa [set_self _ hi]⟩

def box (I : Finset ℕ) (w : ℕ → Finset α) : Finset (Vec I α) :=
  (Fintype.piFinset (fun i : I => w i)).map equiv.symm.toEmbedding

lemma mem_box {w : ℕ → Finset α} : u ∈ box I w ↔ ∀ i ∈ I, u i ∈ w i := by
  rw [box, Finset.mem_map_equiv, Fintype.mem_piFinset]
  change (∀ i : I, u.data i ∈ w i) ↔ _
  simp_rw [← val_coe]
  exact Subtype.forall

lemma prod_sum {R : Type*} [CommSemiring R] (I : Finset ℕ) (w : ℕ → Finset α)
    (f : ℕ → α → R) :
    ∏ i ∈ I, ∑ x ∈ w i, f i x = ∑ u ∈ box I w, ∏ i ∈ I, f i (u i) := by
  rw [← Finset.prod_attach]
  rw [Finset.attach_eq_univ, Finset.prod_univ_sum, box, Finset.sum_map]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.prod_attach I]
  exact Finset.prod_congr Finset.attach_eq_univ.symm
    (fun i _ => by rw [val_coe]; rfl)

end Vec

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
