module

public import OAI.NumberTheory.BSD.Cat.TensorBasic

/-!
# Exactness for n-ary tensor products
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open BSD.Cat Function

variable {C : Stage} [C.Tensor]

section Binary
variable {X Y Z A B D : C.Obj}
variable {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z} {a : A ⟶ₒ B} {b : B ⟶ₒ D}

private lemma sq_of_iso (f : X ⟶ₒ Y) (e : A ≅ₒ B) (d : B ≅ₒ D) :
    Sq (f ⊗ₕ A.id) (f ⊗ₕ d.hom) ((Iso.refl X).tens e).hom
      ((Iso.refl Y).tens (e.trans d)).hom :=
  (Sq.hid f).tens ⟨rfl⟩

lemma Hom.LExact.tens_bijective (h : f.LExact g) (ha : Bijective a) (hb : Bijective b)
    (hA : A.Flat) :
    (f ⊗ₕ a).LExact (g ⊗ₕ b) :=
  (sq_of_iso f (.refl A) ⟨a, ha⟩).lexact
    (sq_of_iso g _ ⟨b, hb⟩) (h.tens_id hA)

lemma Hom.LExact.bijective_tens (h : f.LExact g) (ha : Bijective a) (hb : Bijective b)
    (hA : A.Flat) :
    (a ⊗ₕ f).LExact (b ⊗ₕ g) :=
  (braid_sq f a).flip.lexact (braid_sq g b).flip (h.tens_bijective ha hb hA)

lemma Hom.RExact.tens_bijective (h : f.RExact g) (ha : Bijective a) (hb : Bijective b) :
    (f ⊗ₕ a).RExact (g ⊗ₕ b) :=
  (sq_of_iso f (.refl A) ⟨a, ha⟩).rexact
    (sq_of_iso g _ ⟨b, hb⟩) (h.tens_id A)

lemma Hom.RExact.bijective_tens (h : f.RExact g) (ha : Bijective a) (hb : Bijective b) :
    (a ⊗ₕ f).RExact (b ⊗ₕ g) :=
  (braid_sq f a).flip.rexact (braid_sq g b).flip (h.tens_bijective ha hb)

end Binary

section Pack
variable {n : ℕ} {X Y Z : Fin n → C.Obj} {f : ∀ i, X i ⟶ₒ Y i}

lemma Flat.fold (hX : ∀ i, (X i).Flat) : (fold X).Flat := by
  induction n with
  | zero => exact flat_unit C
  | succ n ih => exact (hX 0).tens (ih fun i => hX i.succ)

lemma Flat.pack (hX : ∀ i, (X i).Flat) : (pack X).Flat :=
  (Flat.fold hX).of_iso (packFoldIso X)

lemma Hom.fold_bijective (hf : ∀ i, Bijective (f i)) : Bijective (Hom.fold f) :=
  (Iso.fold fun i => ⟨f i, hf i⟩).bijective

lemma Hom.fold_surjective (hf : ∀ i, Surjective (f i)) : Surjective (Hom.fold f) := by
  induction n with
  | zero => exact surjective_id
  | succ n ih => exact Hom.tens_surjective (hf 0) (ih fun i => hf i.succ)

lemma Hom.fold_injective_of_flat (hf : ∀ i, Injective (f i))
    (hX : ∀ i, (X i).Flat) (hY : ∀ i, (Y i).Flat) :
    Injective (Hom.fold f) := by
  induction n with
  | zero => exact injective_id
  | succ n ih =>
    exact Hom.tens_injective_fg (hf 0)
      (ih (fun i => hf i.succ) (fun i => hX i.succ) (fun i => hY i.succ))
      (hY 0) (Flat.fold fun i => hX i.succ)

lemma Hom.LExact.fold (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (i : Fin n) (hi : (f i).LExact (g i))
    (h : ∀ j, j ≠ i → Bijective (f j) ∧ Bijective (g j) ∧ (X j).Flat) :
    (Hom.fold f).LExact (Hom.fold g) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact hi.tens_bijective
        (Hom.fold_bijective fun j => (h j.succ j.succ_ne_zero).1)
        (Hom.fold_bijective fun j => (h j.succ j.succ_ne_zero).2.1)
        (Flat.fold fun j => (h j.succ j.succ_ne_zero).2.2)
    | succ i =>
      obtain ⟨hf, hg, hX⟩ := h 0 i.succ_ne_zero.symm
      exact (ih (fun j => f j.succ) (fun j => g j.succ) i hi
        (fun j hj => h j.succ (by simpa))).bijective_tens hf hg hX

lemma Hom.RExact.fold (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (i : Fin n) (hi : (f i).RExact (g i))
    (h : ∀ j, j ≠ i → Bijective (f j) ∧ Bijective (g j)) :
    (Hom.fold f).RExact (Hom.fold g) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact hi.tens_bijective
        (Hom.fold_bijective fun j => (h j.succ j.succ_ne_zero).1)
        (Hom.fold_bijective fun j => (h j.succ j.succ_ne_zero).2)
    | succ i =>
      obtain ⟨hf, hg⟩ := h 0 i.succ_ne_zero.symm
      exact (ih (fun j => f j.succ) (fun j => g j.succ) i hi
        (fun j hj => h j.succ (by simpa))).bijective_tens hf hg

private lemma pack_sq_aux (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (Hom.fold f) (Hom.pack f) (packFoldIso X).hom (packFoldIso Y).hom := by
  apply Sq.of_apply
  intro x
  exact congrArg (fun z => (packFoldIso Y) (Hom.fold f z)) ((packFoldIso X).symm_apply_apply x)

lemma Hom.pack_bijective (hf : ∀ i, Bijective (f i)) : Bijective (Hom.pack f) :=
  (Iso.pack fun i => ⟨f i, hf i⟩).bijective

lemma Hom.pack_surjective (hf : ∀ i, Surjective (f i)) : Surjective (Hom.pack f) :=
  (pack_sq_aux f).surj (Hom.fold_surjective hf)

lemma Hom.pack_injective_of_flat (hf : ∀ i, Injective (f i))
    (hX : ∀ i, (X i).Flat) (hY : ∀ i, (Y i).Flat) :
    Injective (Hom.pack f) :=
  (pack_sq_aux f).inj (Hom.fold_injective_of_flat hf hX hY)

lemma Hom.LExact.pack (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (i : Fin n) (hi : (f i).LExact (g i))
    (h : ∀ j, j ≠ i → Bijective (f j) ∧ Bijective (g j) ∧ (X j).Flat) :
    (Hom.pack f).LExact (Hom.pack g) :=
  (pack_sq_aux f).lexact (pack_sq_aux g) (hi.fold f g i h)

lemma Hom.RExact.pack (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (i : Fin n) (hi : (f i).RExact (g i))
    (h : ∀ j, j ≠ i → Bijective (f j) ∧ Bijective (g j)) :
    (Hom.pack f).RExact (Hom.pack g) :=
  (pack_sq_aux f).rexact (pack_sq_aux g) (hi.fold f g i h)

end Pack

variable {ι : Type*} [Finite ι] {X Y Z : ι → C.Obj} {f : ∀ i, X i ⟶ₒ Y i}

lemma Flat.tensor (hX : ∀ i, (X i).Flat) : (tensor X).Flat :=
  Flat.pack fun _ => hX _

lemma Hom.tensor_bijective (hf : ∀ i, Bijective (f i)) : Bijective (Hom.tensor f) :=
  Hom.pack_bijective fun _ => hf _

lemma Hom.tensor_surjective (hf : ∀ i, Surjective (f i)) : Surjective (Hom.tensor f) :=
  Hom.pack_surjective fun _ => hf _

lemma Hom.tensor_injective_of_flat (hf : ∀ i, Injective (f i))
    (hX : ∀ i, (X i).Flat) (hY : ∀ i, (Y i).Flat) :
    Injective (Hom.tensor f) :=
  Hom.pack_injective_of_flat (fun _ => hf _) (fun _ => hX _) (fun _ => hY _)

lemma Hom.tensor_injective [C.TensorFlat] (hf : ∀ i, Injective (f i)) :
    Injective (Hom.tensor f) :=
  Hom.tensor_injective_of_flat hf (fun _ => flat _) (fun _ => flat _)

lemma Hom.LExact.tensor (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (i : ι) (hi : (f i).LExact (g i))
    (h : ∀ j, j ≠ i → Bijective (f j) ∧ Bijective (g j) ∧ (X j).Flat) :
    (Hom.tensor f).LExact (Hom.tensor g) := by
  obtain ⟨i, rfl⟩ := (enumFin ι).surjective i
  exact hi.pack _ _ i fun j hj => h _ ((enumFin ι).injective.ne hj)

lemma Hom.RExact.tensor (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (i : ι) (hi : (f i).RExact (g i))
    (h : ∀ j, j ≠ i → Bijective (f j) ∧ Bijective (g j)) :
    (Hom.tensor f).RExact (Hom.tensor g) := by
  obtain ⟨i, rfl⟩ := (enumFin ι).surjective i
  exact hi.pack _ _ i fun j hj => h _ ((enumFin ι).injective.ne hj)

lemma Hom.Short.tensor (f : ∀ i, X i ⟶ₒ Y i) (g : ∀ i, Y i ⟶ₒ Z i)
    (i : ι) (hi : (f i).Short (g i))
    (h : ∀ j, j ≠ i → Bijective (f j) ∧ Bijective (g j) ∧ (X j).Flat) :
    (Hom.tensor f).Short (Hom.tensor g) :=
  ⟨(Hom.LExact.tensor f g i ⟨hi.1, hi.2.1⟩ h).1,
    Hom.RExact.tensor f g i hi.2 fun j hj => ⟨(h j hj).1, (h j hj).2.1⟩⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
