module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Perm
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensors

/-!
# Many tensor factors in Coh

Closure of bundles, integrality, stable stack decompositions
under ordered products.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh)

theorem isom_one [W.Strict] : W.Isom 1 1 1 := by
  simpa only [Ob.id_one] using W.form_one.isom_id

theorem integral_one [W.Strict] : W.Integral 1 1 1 :=
  W.isom_one.toIntegral

theorem lift_one [W.Strict] : W.lift 1 1 1 = 1 := by
  have h := W.lift_id W.bundle_one
  rwa [W.η.ob_one, Ob.id_one, Ob.id_one] at h

section
variable {ι : Type*} {l : List ι} {s : Finset ι} {A B : ι → W.C.Ob}
  {X : ι → W.G.Ob} {f : ι → W.G.Arr}

theorem bundle_list_ten (h : ∀ i ∈ l, W.Bundle (A i)) :
    W.Bundle (l.ten A) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.bundle_one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (.tail _ hj))

theorem bundle_ten (h : ∀ i ∈ s, W.Bundle (A i)) :
    W.Bundle (s.ten A) :=
  W.bundle_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

theorem bundle_ten_univ [Fintype ι] (h : ∀ i, W.Bundle (A i)) :
    W.Bundle (Finset.univ.ten A) :=
  W.bundle_ten (fun i _ => h i)

variable [W.Strict]

theorem form_list_ten (h : ∀ i ∈ l, W.Form (A i) (X i)) :
    W.Form (l.ten A) (l.ten X) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.form_one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (.tail _ hj))

theorem form_ten (h : ∀ i ∈ s, W.Form (A i) (X i)) :
    W.Form (s.ten A) (s.ten X) :=
  W.form_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

theorem form_ten_univ [Fintype ι] (h : ∀ i, W.Form (A i) (X i)) :
    W.Form (Finset.univ.ten A) (Finset.univ.ten X) :=
  W.form_ten (fun i _ => h i)

theorem integral_list_ten (h : ∀ i ∈ l, W.Integral (A i) (B i) (f i)) :
    W.Integral (l.ten A) (l.ten B) (l.ten f) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.integral_one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (.tail _ hj))

theorem integral_ten (h : ∀ i ∈ s, W.Integral (A i) (B i) (f i)) :
    W.Integral (s.ten A) (s.ten B) (s.ten f) :=
  W.integral_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

theorem integral_ten_univ [Fintype ι] (h : ∀ i, W.Integral (A i) (B i) (f i)) :
    W.Integral (Finset.univ.ten A) (Finset.univ.ten B) (Finset.univ.ten f) :=
  W.integral_ten (fun i _ => h i)

theorem isom_list_ten (h : ∀ i ∈ l, W.Isom (A i) (B i) (f i)) :
    W.Isom (l.ten A) (l.ten B) (l.ten f) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.isom_one
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (.tail _ hj))

theorem isom_ten (h : ∀ i ∈ s, W.Isom (A i) (B i) (f i)) :
    W.Isom (s.ten A) (s.ten B) (s.ten f) :=
  W.isom_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

theorem isom_ten_univ [Fintype ι] (h : ∀ i, W.Isom (A i) (B i) (f i)) :
    W.Isom (Finset.univ.ten A) (Finset.univ.ten B) (Finset.univ.ten f) :=
  W.isom_ten (fun i _ => h i)

theorem below_list_ten (h : ∀ i ∈ l, W.Below (A i) (B i)) :
    W.Below (l.ten A) (l.ten B) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.bundle_one.below
  | cons i l ih =>
    simp only [List.ten_cons]
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (.tail _ hj))

theorem below_ten (h : ∀ i ∈ s, W.Below (A i) (B i)) :
    W.Below (s.ten A) (s.ten B) :=
  W.below_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

theorem below_ten_univ [Fintype ι] (h : ∀ i, W.Below (A i) (B i)) :
    W.Below (Finset.univ.ten A) (Finset.univ.ten B) :=
  W.below_ten (fun i _ => h i)

theorem lift_list_ten (h : ∀ i ∈ l, W.Integral (A i) (B i) (f i)) :
    W.lift (l.ten A) (l.ten B) (l.ten f) =
      l.ten (fun i => W.lift (A i) (B i) (f i)) := by
  induction l with
  | nil =>
    simp only [List.ten_nil]
    exact W.lift_one
  | cons i l ih =>
    have h' : ∀ j ∈ l, W.Integral (A j) (B j) (f j) := fun j hj => h j (.tail _ hj)
    simp only [List.ten_cons]
    rw [(h i List.mem_cons_self).lift_mul (W.integral_list_ten h'), ih h']

theorem lift_ten (h : ∀ i ∈ s, W.Integral (A i) (B i) (f i)) :
    W.lift (s.ten A) (s.ten B) (s.ten f) =
      s.ten (fun i => W.lift (A i) (B i) (f i)) :=
  W.lift_list_ten (l := s.toList) (fun i hi => h i (Finset.mem_toList.mp hi))

end

variable [W.Strict]
variable {I : Type} [Fintype I] {γ : I → Type*} [∀ i, Finite (γ i)]

theorem stable_tensors
    {s : ∀ i, W.G.Stack (γ i)} {a : ∀ i, γ i → W.C.Ob} {A : I → W.C.Ob}
    (h : ∀ i, W.Stable (s i) (a i) (A i)) :
    W.Stable (Stack.tensors s)
      (fun p => Finset.univ.ten (fun i => a i (p i))) (Finset.univ.ten A) where
  toForm := W.form_ten_univ (fun i => (h i).toForm)
  part p := W.form_ten_univ (fun i => (h i).part (p i))
  inc p := W.integral_ten_univ (fun i => (h i).inc (p i))
  pr p := W.integral_ten_univ (fun i => (h i).pr (p i))

end OAI.NumberTheory.BSD.RADCOM.Coh
