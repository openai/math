module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.List
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Cuts and sigma lists
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
open BSD.Bound

/-- Finite union of polynomial counts. -/
theorem PolyCount.iUnion {I A J : Type*} [Finite J] {u : I → ℝ}
    {s : J → I → Set A} (h : ∀ j, PolyCount u (s j)) :
    PolyCount u (fun i => ⋃ j, s j i) := by
  classical
  have hfin (t : Finset J) : PolyCount u (fun i => ⋃ j ∈ t, s j i) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact ⟨fun _ => Set.finite_empty, Poly.const ..⟩
    | insert j t _ ih =>
      simpa using (h j).union ih
  let := Fintype.ofFinite J
  simpa using hfin Finset.univ

namespace RList

variable {J : Type} [Finite J]

/-- Indexed sum. -/
@[instance_reducible] def sigma (X : J → RList) : RList where
  ι := Σ j, X j
  d i := (X i.1).d i.2
  count := by
    apply (PolyCount.iUnion (fun j => (X j).count.image (Sigma.mk (β := fun j => (X j).ι) j))).subset
    rintro n ⟨j, i⟩ h
    exact Set.mem_iUnion_of_mem j ⟨i, h, rfl⟩

@[simp] lemma d_sigma (X : J → RList) (i : sigma X) :
    (sigma X).d i = (X i.1).d i.2 := rfl

@[simp] lemma r_sigma (X : J → RList) (i : sigma X) :
    (sigma X).r i = (X i.1).r i.2 := rfl

variable (X Y : RList) {n m l : ℕ}

/-- Finite shape of a depth prefix. -/
@[instance_reducible] def cut (n : ℕ) : Log.Shape where
  carrier := {i // X.d i ≤ n}
  fintype := (X.count.fin n).fintype
  decEq := Classical.typeDecidableEq _

/-- Inclusion between prefixes. -/
def cutMap (h : n ≤ m) : X.cut n ↪ X.cut m where
  toFun i := ⟨i.val, i.prop.trans h⟩
  inj' _ _ e := Subtype.ext (congrArg (fun i : X.cut m => i.val) e)

@[simp] lemma cutMap_val (h : n ≤ m) (i : X.cut n) : (X.cutMap h i).val = i.val := rfl

@[simp] lemma cutMap_refl (i : X.cut n) : X.cutMap le_rfl i = i := rfl

lemma cutMap_trans (h : n ≤ m) (k : m ≤ l) (i : X.cut n) :
    X.cutMap (h.trans k) i = X.cutMap k (X.cutMap h i) := rfl

lemma mem_range_cutMap (h : n ≤ m) (i : X.cut m) :
    i ∈ Set.range (X.cutMap h) ↔ X.d i.val ≤ n := by
  constructor
  · rintro ⟨j, rfl⟩; exact j.prop
  · exact fun hi => ⟨⟨i.val, hi⟩, rfl⟩

lemma card_cut (n : ℕ) :
    Fintype.card (X.cut n) = {i | X.d i ≤ n}.ncard :=
  (Nat.card_eq_fintype_card (α := X.cut n)).symm.trans (Nat.card_coe_set_eq _)

lemma poly_card_cut :
    Poly (fun n : ℕ => n) (fun n => Fintype.card (X.cut n)) := by
  simpa only [card_cut] using X.count.poly

def cutOne (n : ℕ) : Unit ≃ (1 : RList).cut n where
  toFun i := ⟨i, Nat.zero_le _⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

def cutSum (n : ℕ) : X.cut n ⊕ Y.cut n ≃ (X + Y).cut n where
  toFun
    | .inl i => ⟨.inl i.val, i.prop⟩
    | .inr i => ⟨.inr i.val, i.prop⟩
  invFun
    | ⟨.inl i, h⟩ => .inl ⟨i, h⟩
    | ⟨.inr i, h⟩ => .inr ⟨i, h⟩
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_, _⟩ <;> rfl

@[simp] lemma cutSum_inl (i : X.cut n) :
    (cutSum X Y n (.inl i)).val = .inl i.val := rfl

@[simp] lemma cutSum_inr (i : Y.cut n) :
    (cutSum X Y n (.inr i)).val = .inr i.val := rfl

lemma cutMap_cutSum (h : n ≤ m) (i : X.cut n ⊕ Y.cut n) :
    (X + Y).cutMap h (cutSum X Y n i) =
      cutSum X Y m (Sum.map (X.cutMap h) (Y.cutMap h) i) := by
  cases i <;> rfl

def cutProd (n : ℕ) : X.cut n × Y.cut n ≃ (X * Y).cut n where
  toFun i := ⟨(i.1.val, i.2.val), max_le i.1.prop i.2.prop⟩
  invFun i :=
    (⟨i.val.1, (le_max_left _ _).trans i.prop⟩, ⟨i.val.2, (le_max_right _ _).trans i.prop⟩)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma cutProd_val (i : X.cut n × Y.cut n) :
    (cutProd X Y n i).val = (i.1.val, i.2.val) := rfl

lemma cutMap_cutProd (h : n ≤ m) (i : X.cut n × Y.cut n) :
    (X * Y).cutMap h (cutProd X Y n i) =
      cutProd X Y m (X.cutMap h i.1, Y.cutMap h i.2) := rfl

variable (S : J → RList)

def cutSigma (n : ℕ) : (Σ j, (S j).cut n) ≃ (sigma S).cut n where
  toFun i := ⟨⟨i.1, i.2.val⟩, i.2.prop⟩
  invFun i := ⟨i.val.1, i.val.2, i.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma cutSigma_val (i : Σ j, (S j).cut n) :
    (cutSigma S n i).val = ⟨i.1, i.2.val⟩ := rfl

lemma cutMap_cutSigma (h : n ≤ m) (i : Σ j, (S j).cut n) :
    (sigma S).cutMap h (cutSigma S n i) =
      cutSigma S m ⟨i.1, (S i.1).cutMap h i.2⟩ := rfl

end RList
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
