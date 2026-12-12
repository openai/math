module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.Arrows

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

variable [M : World] [Arith M] [ExactWireKit M] {ρ : ★ ℝ} {b : ValuedLattice ρ}
variable {A B C : Wire}
variable {D : Wire}

lemma prod_arr (f : Hom (A.prod B) C) (x : b.Obj A) (y : b.Obj B) (z : b.Obj C) :
    Arr f (prod x y) z ↔ Arr (f.comp (.inl A B)) x z ∧ Arr (f.comp (.inr A B)) y z := by
  constructor
  · exact fun h => ⟨h.comp (arr_inl ..),h.comp (arr_inr ..)⟩
  · rintro ⟨hx,hy⟩
    rw [← Hom.comp_id f, ← Hom.split_id, Hom.comp_add, ← Hom.comp_assoc, ← Hom.comp_assoc]
    exact (hx.comp (arr_fst ..)).add (hy.comp (arr_snd ..))

lemma arr_prod (f : Hom C (A.prod B)) (z : b.Obj C) (x : b.Obj A) (y : b.Obj B) :
    Arr f z (prod x y) ↔ Arr ((Hom.fst A B).comp f) z x ∧ Arr ((Hom.snd A B).comp f) z y := by
  constructor
  · exact fun h => ⟨(arr_fst ..).comp h,(arr_snd ..).comp h⟩
  · rintro ⟨hx,hy⟩
    rw [← Hom.id_comp f, ← Hom.split_id, Hom.add_comp, Hom.comp_assoc, Hom.comp_assoc]
    exact ((arr_inl ..).comp hx).add ((arr_inr ..).comp hy)

section
variable (x : b.Obj A) (y : b.Obj B)
lemma prod_le (z : b.Obj (A.prod B)) :
    prod x y ≤ z ↔ Arr (.inl A B) x z ∧ Arr (.inr A B) y z := by
  rw [← arr_id,prod_arr,Hom.id_comp,Hom.id_comp]
lemma le_prod (z : b.Obj (A.prod B)) :
    z ≤ prod x y ↔ Arr (.fst A B) z x ∧ Arr (.snd A B) z y := by
  rw [← arr_id,arr_prod,Hom.comp_id,Hom.comp_id]

lemma prod_eq_sup : prod x y = push (.inl A B) x ⊔ push (.inr A B) y :=
  eq_of_forall_ge_iff fun _ => by rw [prod_le,sup_le_iff,push_le,push_le]

lemma prod_eq_inf : prod x y = pull (.fst A B) x ⊓ pull (.snd A B) y :=
  eq_of_forall_le_iff fun _ => by rw [le_prod,le_inf_iff,le_pull,le_pull]

@[simp] lemma prod_le_prod (x' : b.Obj A) (y' : b.Obj B) :
    prod x y ≤ prod x' y' ↔ x ≤ x' ∧ y ≤ y' := by simp [prod_le,arr_prod]

@[simp] lemma prod_bot : prod (⊥ : b.Obj A) (⊥ : b.Obj B) = ⊥ := by simp [prod_eq_sup]
@[simp] lemma prod_top : prod (⊤ : b.Obj A) (⊤ : b.Obj B) = ⊤ := by simp [prod_eq_inf]

lemma prod_inf (x' : b.Obj A) (y' : b.Obj B) :
    prod (x ⊓ x') (y ⊓ y') = prod x y ⊓ prod x' y' := by
  simp only [prod_eq_inf,pull_inf]
  exact inf_inf_inf_comm ..

lemma prod_sup (x' : b.Obj A) (y' : b.Obj B) :
    prod (x ⊔ x') (y ⊔ y') = prod x y ⊔ prod x' y' := by
  simp only [prod_eq_sup,push_sup]
  exact sup_sup_sup_comm ..

lemma push_inl : push (.inl A B) x = prod x ⊥ := by simp [prod_eq_sup]
lemma pull_fst : pull (.fst A B) x = prod x ⊤ := by simp [prod_eq_inf]

@[simp] lemma push_fst : push (.fst A B) (prod x y) = x := by
  simp [prod_eq_sup,push_sup,← push_comp]
@[simp] lemma pull_inl : pull (.inl A B) (prod x y) = x := by
  simp [prod_eq_inf,pull_inf,← pull_comp]

lemma push_inr : push (.inr A B) y = prod ⊥ y := by simp [prod_eq_sup]
lemma pull_snd : pull (.snd A B) y = prod ⊤ y := by simp [prod_eq_inf]

@[simp] lemma push_snd : push (.snd A B) (prod x y) = y := by
  simp [prod_eq_sup,push_sup,← push_comp]
@[simp] lemma pull_inr : pull (.inr A B) (prod x y) = y := by
  simp [prod_eq_inf,pull_inf,← pull_comp]

end

@[gcongr] lemma prod_mono {x x' : b.Obj A} {y y' : b.Obj B} (hx : x ≤ x') (hy : y ≤ y') :
    prod x y ≤ prod x' y' := (prod_le_prod ..).mpr ⟨hx,hy⟩

lemma push_prod (f : Hom (A.prod B) C) (x : b.Obj A) (y : b.Obj B) :
    push f (prod x y) = push (f.comp (.inl A B)) x ⊔ push (f.comp (.inr A B)) y := by
  rw [prod_eq_sup,push_sup,← push_comp,← push_comp]

lemma pull_prod (f : Hom C (A.prod B)) (x : b.Obj A) (y : b.Obj B) :
    pull f (prod x y) = pull ((Hom.fst A B).comp f) x ⊓ pull ((Hom.snd A B).comp f) y := by
  rw [prod_eq_inf,pull_inf,← pull_comp,← pull_comp]

lemma push_coprod (f : Hom A C) (g : Hom B C) (x : b.Obj A) (y : b.Obj B) :
    push (f.coprod g) (prod x y) = push f x ⊔ push g y := by simp [push_prod]

lemma pull_pair (f : Hom C A) (g : Hom C B) (x : b.Obj A) (y : b.Obj B) :
    pull (f.prod g) (prod x y) = pull f x ⊓ pull g y := by simp [pull_prod]

lemma push_prodMap (f : Hom A C) (g : Hom B D) (x : b.Obj A) (y : b.Obj B) :
    push (f.prodMap g) (prod x y) = prod (push f x) (push g y) := by
  rw [push_prod,Hom.prodMap_inl,Hom.prodMap_inr,push_comp,push_comp,← prod_eq_sup]

lemma pull_prodMap (f : Hom A C) (g : Hom B D) (x : b.Obj C) (y : b.Obj D) :
    pull (f.prodMap g) (prod x y) = prod (pull f x) (pull g y) := by
  rw [pull_prod,Hom.fst_prodMap,Hom.snd_prodMap,pull_comp,pull_comp,← prod_eq_inf]

lemma arr_prodMap (f : Hom A C) (g : Hom B D)
    (x : b.Obj A) (y : b.Obj B) (z : b.Obj C) (w : b.Obj D) :
    Arr (f.prodMap g) (prod x y) (prod z w) ↔ Arr f x z ∧ Arr g y w := by
  simp [← push_le,push_prodMap]

end OAI.AlgebraicGeometry.ZilberPink.Grid.ValuedLattice
