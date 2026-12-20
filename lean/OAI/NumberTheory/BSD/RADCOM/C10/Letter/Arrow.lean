module
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UnivLaws

/-!
# Wiring the slot powers
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
open Arr Finset

variable {C : Sheet} [C.Tensor]
variable (X : C.Ob)
variable {I J K L M N : Type*}
variable [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
variable {Y Z : C.Ob}

attribute [local wt] letter_def

local notation:arg X:arg " ^ₜ " I:arg => univ.ten fun _ : I => X

@[simp] theorem letter_one (I : Type*) [Fintype I] : X.letter I 1 = X ^ₜ I := mul_one _

@[simp] theorem letter_empty [IsEmpty I] (Y : C.Ob) : X.letter I Y = Y := by simp [letter]

/-! ## withCoeff -/

section
variable (I) {f : C.Arr}

@[simp] theorem withCoeff_id (Y : C.Ob) : X.withCoeff I Y.id = (X.letter I Y).id :=
  (id_mul ..).symm

@[simp] theorem withCoeff_one : X.withCoeff I 1 = (X ^ₜ I).id :=
  mul_one _

theorem withCoeff_comp {g : C.Arr} (h : f.tgt = g.src) :
    X.withCoeff I (g ⊚ f) = X.withCoeff I g ⊚ X.withCoeff I f := by
  unfold withCoeff; rwₒ [id_mul_comp]

theorem withCoeff_mul (f g : C.Arr) :
    X.withCoeff I (f * g) = X.withCoeff I f * g := (mul_assoc ..).symm

@[simp, wt] theorem iso_withCoeff (hf : f.Iso) : (X.withCoeff I f).Iso := by
  unfold withCoeff; wt

theorem inv_withCoeff (hf : f.Iso) :
    (X.withCoeff I f).inv = X.withCoeff I f.inv :=
  (iso_withCoeff X I hf).inv_eq_of_left (by wt)
    (by rwₒ [← withCoeff_comp, hf.inv_comp, withCoeff_id, src_withCoeff])

end

/-! ## rename -/

@[simp, wt] theorem iso_rename (e : I ≃ K) (Y : C.Ob) : (X.rename e Y).Iso := by
  unfold rename; wt

@[simp] theorem rename_refl (Y : C.Ob) :
    X.rename (.refl I) Y = (X.letter I Y).id := by rw [rename, reTen_refl, ← id_mul]; rfl

theorem rename_rename (e : I ≃ J) (a : J ≃ K) (Y : C.Ob) :
    X.rename e Y ⊚ X.rename a Y = X.rename (e.trans a) Y := by
  unfold rename; rwₒ [← comp_mul_id, reTen_reTen (fun _ => X) a]

theorem inv_rename (e : I ≃ K) (Y : C.Ob) :
    (X.rename e Y).inv = X.rename e.symm Y :=
  (iso_rename ..).inv_eq_of_left (by wt)
    (by rw [rename_rename, Equiv.symm_trans_self, rename_refl, src_rename])

theorem rename_one (e : I ≃ K) : X.rename e 1 = reTen (fun _ => X) e := by
  rw [rename, id_one, mul_one]

theorem rename_mul (e : I ≃ K) (Y Z : C.Ob) :
    X.rename e (Y * Z) = X.rename e Y * Z.id := by
  rw [rename, rename, id_mul, mul_assoc]

theorem rename_withCoeff_on (e : I ≃ K) {f : C.Arr} (hf : f :ₒ Y ⟶ Z) :
    X.rename e Z ⊚ X.withCoeff K f = X.withCoeff I f ⊚ X.rename e Y := by
  unfold rename withCoeff
  rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, id_comp, comp_id]

theorem rename_withCoeff (e : I ≃ K) (f : C.Arr) :
    X.rename e f.tgt ⊚ X.withCoeff K f = X.withCoeff I f ⊚ X.rename e f.src :=
  rename_withCoeff_on X e ⟨rfl, rfl⟩

/-! ## peel -/

theorem peel_eq (e : I ⊕ J ≃ K) (Y Z : C.Ob) :
    X.peel e Y Z =
      interchange (X ^ₜ I) (X ^ₜ J) Y Z ⊚ splitTen (fun _ => X) e * (Y * Z).id :=
  rfl

@[simp, wt] theorem iso_peel (e : I ⊕ J ≃ K) (Y Z : C.Ob) : (X.peel e Y Z).Iso := by
  rw [peel_eq]; wt

omit [C.Tensor] in
private theorem id_on (A : C.Ob) : A.id :ₒ A ⟶ A := by wt

theorem peel_withCoeff_on (e : I ⊕ J ≃ K)
    {Y' Z' : C.Ob} {f g : C.Arr} (hf : f :ₒ Y ⟶ Y') (hg : g :ₒ Z ⟶ Z') :
    X.peel e Y' Z' ⊚ X.withCoeff K (f * g) =
      X.withCoeff I f * X.withCoeff J g ⊚ X.peel e Y Z := by
  rwₒ [peel_eq, peel_eq, comp_assoc, withCoeff, ← comp_mul_comp, comp_id, id_comp, ← comp_assoc]
  unfold withCoeff
  rwₒ [← interchange_nat_on (id_on _) (id_on _) hf hg, comp_assoc, ← comp_mul_comp, ← id_mul, id_comp, comp_id]

theorem peel_withCoeff (e : I ⊕ J ≃ K) (f g : C.Arr) :
    X.peel e f.tgt g.tgt ⊚ X.withCoeff K (f * g) =
      X.withCoeff I f * X.withCoeff J g ⊚ X.peel e f.src g.src :=
  peel_withCoeff_on X e ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

theorem peel_mul (e : I ⊕ J ≃ K) (Y Z W : C.Ob) :
    X.peel e Y (Z * W) = X.peel e Y Z * W.id := by
  unfold peel
  rwₒ [comp_mul_id]
  simp only [id_mul, mul_assoc]

theorem peel_right (e : I ⊕ J ≃ K) (Y Z : C.Ob) :
    X.peel e Y Z = X.peel e Y 1 * Z.id := by rw [← peel_mul, one_mul]

theorem peel_one (e : I ⊕ J ≃ K) (Z : C.Ob) :
    X.peel e 1 Z = splitTen (fun _ => X) e * Z.id := by
  rwₒ [peel_eq, interchange_one_right, one_mul, id_comp]

theorem peel_splitTen (e : I ⊕ J ≃ K) :
    X.peel e 1 1 = splitTen (fun _ => X) e := by rw [peel_one, id_one, mul_one]

theorem swap_peel (e : I ⊕ J ≃ K) (Y Z : C.Ob) :
    (X.letter I Y).swap (X.letter J Z) ⊚ X.peel e Y Z =
      X.peel ((Equiv.sumComm ..).trans e) Z Y ⊚ X.withCoeff K (Y.swap Z) := by
  unfold letter withCoeff
  rwₒ [peel_eq, peel_eq, ← comp_assoc, interchange_swap_cols, comp_assoc,
    ← comp_mul_comp, swap_splitTen (fun _ => X) e, comp_id, comp_assoc,
    ← comp_mul_comp, id_comp, comp_id]

theorem peel_rename (e : I ⊕ J ≃ K) (a : K ≃ L) (Y Z : C.Ob) :
    X.peel e Y Z ⊚ X.rename a (Y * Z) = X.peel (e.trans a) Y Z := by
  rwₒ [peel_eq, rename, comp_assoc, ← comp_mul_id, splitTen_reTen (fun _ => X) a, peel_eq]

theorem rename_peel (e : I ⊕ J ≃ K) (a : L ≃ I) (b : M ≃ J) (Y Z : C.Ob) :
    X.rename a Y * X.rename b Z ⊚ X.peel e Y Z =
      X.peel ((Equiv.sumCongr a b).trans e) Y Z := by
  rwₒ [rename, rename, peel_eq, ← comp_assoc,
    ← interchange_nat_on (reTen_on (fun _ => X) a) (reTen_on (fun _ => X) b) (id_on Y) (id_on Z),
    ← id_mul, comp_assoc, ← comp_mul_id, reTen_splitTen (fun _ => X) e, peel_eq]

theorem peel_assoc (e : L ⊕ K ≃ N) (a : I ⊕ J ≃ L)
    (f : I ⊕ M ≃ N) (b : J ⊕ K ≃ M)
    (hi : ∀ i, e (.inl (a (.inl i))) = f (.inl i))
    (hj : ∀ j, e (.inl (a (.inr j))) = f (.inr (b (.inl j))))
    (hk : ∀ k, e (.inr k) = f (.inr (b (.inr k))))
    (A B D : C.Ob) :
    X.peel a A B * (X.letter K D).id ⊚ X.peel e (A*B) D =
      (X.letter I A).id * X.peel b B D ⊚ X.peel f A (B*D) := by
  simp only [peel_eq, letter]
  rwₒ [comp_mul_id, id_mul_comp,
    comp_assoc, ← comp_assoc (_ * _ * _), id_mul,
    ← interchange_nat_on (splitTen_on (fun _ => X) a) (id_on _) (id_on _) (id_on _)]
  rwₒ [comp_assoc, ← id_mul, ← id_mul, ← comp_mul_id,
    splitTen_assoc (fun _ => X) e a f b hi hj hk, ← comp_assoc,
    interchange_three_cols, mul_assoc]
  symm
  rwₒ [comp_assoc, ← comp_assoc (_ * (_ * _)), id_mul,
    ← interchange_nat_on (id_on _) (splitTen_on (fun _ => X) b) (id_on _) (id_on _),
    comp_assoc, ← id_mul, ← id_mul, ← comp_mul_id, ← comp_assoc]

theorem peel_empty_left [IsEmpty I] (e : I ⊕ J ≃ K) (a : J ≃ K)
    (h : ∀ j, e (.inr j) = a j) (Z : C.Ob) : X.peel e 1 Z = X.rename a Z := by
  rw [peel_one, splitTen_empty_left _ e a h]; rfl

theorem peel_empty_right [IsEmpty J] (e : I ⊕ J ≃ K) (a : I ≃ K)
    (h : ∀ i, e (.inl i) = a i) (Y Z : C.Ob) : X.peel e Y Z = X.rename a (Y*Z) := by
  rwₒ [peel_eq, splitTen_empty_right _ e a h, show X ^ₜ J = 1 by simp,
    interchange_one_left, id_comp, rename]

theorem peel_mul_left (e : I ⊕ J ≃ K) (Y Z W : C.Ob) :
    X.peel e (Y * W) Z =
      interchange (X.letter I Y) (X ^ₜ J) W Z ⊚ X.peel e Y (W * Z) := by
  unfold peel interchange letter
  rwₒ [swap_mul_right, id_mul_comp, comp_mul_id, comp_assoc]
  simp only [id_mul, mul_assoc]

/-! ## extract -/

@[simp, wt] theorem iso_extract (i : I ↪ K) (Y : C.Ob) : (X.extract i Y).Iso :=
  iso_peel ..

theorem extract_withCoeff_on (i : I ↪ K)
    {f : C.Arr} (hf : f :ₒ Y ⟶ Z) :
    X.extract i Z ⊚ X.withCoeff K f =
      X.withCoeff I f * (X.letter (Rest i) 1).id ⊚ X.extract i Y := by
  have h := peel_withCoeff_on X (Rest.split i) hf (id_on 1)
  rwa [withCoeff_id, id_one, mul_one] at h

theorem extract_withCoeff (i : I ↪ K) (f : C.Arr) :
    X.extract i f.tgt ⊚ X.withCoeff K f =
      X.withCoeff I f * (X.letter (Rest i) 1).id ⊚ X.extract i f.src :=
  extract_withCoeff_on X i ⟨rfl, rfl⟩

theorem extract_mul (i : I ↪ K) (Y Z : C.Ob) :
    X.extract i (Y * Z) =
      (X.letter I Y).id * (X.letter (Rest i) 1).swap Z ⊚ X.extract i Y * Z.id := by
  rw [extract, peel_mul_left, mul_one, peel_right, interchange, id_one, mul_one, letter_one]
  rfl

end OAI.NumberTheory.BSD.RADCOM.Sheet.Ob
