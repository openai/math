module

public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic

/-!
# Sum and product of ideals

Joins and multiplication are computed pointwise; meets needn't be.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {A B : CommAlgCat.{0} k}

namespace QIdeal

instance : SemilatticeSup (QIdeal X) where
  sup I J := {
    val := fun x => I.val x ⊔ J.val x
    naturality := by intros; simp only [naturality, Ideal.map_sup] }
  le_sup_left _ _ _ _ := le_sup_left
  le_sup_right _ _ _ _ := le_sup_right
  sup_le _ _ _ h g _ x := sup_le (h x) (g x)

instance : SupSet (QIdeal X) where
  sSup S := {
    val := fun x => ⨆ I ∈ S, I.val x
    naturality := by intros; simp only [naturality, Ideal.map_iSup] }

lemma lub (S : Set (QIdeal X)) : IsLUB S (sSup S) :=
  ⟨fun I hi _ x => le_iSup₂ (f := fun I (_ : I ∈ S) => I.val x) I hi,
   fun _ h _ x => iSup₂_le (fun _ hi => h hi x)⟩

instance : CompleteLattice (QIdeal X) :=
  { (inferInstance : SemilatticeSup (QIdeal X)),
    (inferInstance : OrderTop (QIdeal X)), (inferInstance : OrderBot (QIdeal X)),
    (completeLatticeOfSup _ lub) with }

variable (I J : QIdeal X) (x : X A) (f : Y ⟶ X)

@[simp] lemma val_sup : (I ⊔ J).val x = I.val x ⊔ J.val x := rfl
@[simp] lemma pull_sup : (I ⊔ J).pull f = I.pull f ⊔ J.pull f := rfl
@[simp] lemma val_sSup (S : Set (QIdeal X)) : (sSup S).val x = ⨆ I ∈ S, I.val x := rfl



variable {ι : Sort*}

@[simp] lemma val_iSup (g : ι → QIdeal X) : (⨆ i, g i).val x = ⨆ i, (g i).val x := by
  rw [iSup, val_sSup, iSup_range]

@[simp] lemma pull_iSup (g : ι → QIdeal X) : (⨆ i, g i).pull f = ⨆ i, (g i).pull f :=
  ext fun _ => by simp

@[simp] lemma good_sup : (I ⊔ J).good = I.good ∪ J.good := by
  ext p; cases p; rw [mem_good, val_sup, sup_le_iff, not_and_or]; rfl

@[simp] lemma good_iSup (g : ι → QIdeal X) : (⨆ i, g i).good = ⋃ i, (g i).good := by
  ext p; cases p; simp [mem_good]

lemma FG.sup {I J : QIdeal X} (h : I.FG) (g : J.FG) : (I ⊔ J).FG :=
  fun _ x => Submodule.FG.sup (h x) (g x)

lemma fg_iSup [Finite ι] {g : ι → QIdeal X} (h : ∀ i, (g i).FG) : (⨆ i, g i).FG := by
  intro _ x
  rw [val_iSup]
  exact Submodule.fg_iSup _ fun i => h i x

instance : Mul (QIdeal X) where
  mul I J := {
    val := fun x => I.val x * J.val x
    naturality := by intros; simp only [naturality, Ideal.map_mul] }

@[simp] lemma val_mul : (I * J).val x = I.val x * J.val x := rfl

instance : CommMonoid (QIdeal X) where
  one := ⊤
  one_mul I := ext fun x => Ideal.top_mul _
  mul_one I := ext fun x => Ideal.mul_top _
  mul_assoc I J K := ext fun x => mul_assoc (I.val x) (J.val x) (K.val x)
  mul_comm I J := ext fun x => mul_comm (I.val x) (J.val x)

lemma one_eq_top : (1 : QIdeal X) = ⊤ := rfl
@[simp] lemma val_one : (1 : QIdeal X).val x = 1 := Ideal.one_eq_top.symm
@[simp] lemma val_pow (n : ℕ) : (I ^ n).val x = I.val x ^ n := by
  induction n <;> simp [pow_succ, *]

@[simp] lemma pull_one : (1 : QIdeal X).pull f = 1 := rfl
@[simp] lemma pull_mul : (I * J).pull f = I.pull f * J.pull f := rfl
@[simp] lemma pull_pow (n : ℕ) : (I ^ n).pull f = I.pull f ^ n := by
  induction n <;> simp [pow_succ, *]

@[simp] lemma good_mul : (I * J).good = I.good ∩ J.good := by
  ext p; cases p with
  | point _ _ p => rw [mem_good, val_mul, p.2.mul_le, not_or]; rfl

variable {I J}

lemma FG.mul (h : I.FG) (g : J.FG) : (I * J).FG :=
  fun _ x => Submodule.FG.mul (h x) (g x)

lemma Principal.mul (h : I.Principal) (g : J.Principal) : (I * J).Principal := by
  intro _ _ x
  rw [val_mul]
  obtain ⟨a,ha⟩ := h x
  obtain ⟨b,hb⟩ := g x
  rw [ha,hb]
  exact ⟨_,Ideal.span_singleton_mul_span_singleton a b⟩

lemma FG.pow (h : I.FG) (n : ℕ) : (I ^ n).FG := by
  induction n with
  | zero => rw [pow_zero]; exact fg_top
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma Principal.pow (h : I.Principal) (n : ℕ) : (I ^ n).Principal := by
  induction n with
  | zero => rw [pow_zero]; exact principal_top
  | succ _ ih => rw [pow_succ]; exact ih.mul h

end QIdeal
end OAI.NumberTheory.Langlands.AG
