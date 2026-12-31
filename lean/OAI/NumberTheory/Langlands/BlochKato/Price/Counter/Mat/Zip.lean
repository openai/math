module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Mat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Kronecker product of columns and matrices, with paired coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical
variable {O : Type} [CommRing O]

namespace Mat

def zip : Vec O →ₗ[O] Vec O →ₗ[O] Vec O :=
  Finsupp.linearCombination O fun i =>
    Finsupp.linearCombination O fun j => cell (i.pair j)

lemma zip_cell (i j) :
    zip (cell i : Vec O) (cell j) = cell (i.pair j) := by
  simp [zip]

lemma pairs_induction {motive : Vec O → Prop} (x : Vec O)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (pairs : ∀ x y, motive (zip x y)) :
    motive x :=
  Finsupp.induction_linear x zero add fun i r => by
    rw [← smul_cell]
    rw [← Nat.pair_unpair i, ← zip_cell, ← map_smul]
    apply pairs

lemma ext_zip {a b : Mat O}
    (h : ∀ x y, run a (zip x y) = run b (zip x y)) :
    a = b := by
  apply ext_cell
  intro i
  simpa [zip_cell] using h (cell i.unpair.1) (cell i.unpair.2)

lemma zip_val (x y : Vec O) (i j : ℕ) :
    (zip x y) (i.pair j) = x i * y j := by
  induction x using cells_induction with
  | zero => simp
  | add _ _ h g => simp [h,g,add_mul]
  | smul _ _ h => simp [h,mul_assoc]
  | basis k =>
    induction y using cells_induction with
    | zero => simp
    | add _ _ h g => simp [h,g,mul_add]
    | smul _ _ h => simp [h,mul_left_comm]
    | basis l =>
      rw [zip_cell]
      by_cases ki : k = i <;> by_cases lj : l = j <;> simp [cell_apply,ki,lj]

def kron (a b : Mat O) : Mat O :=
  ofColumns (fun i =>
    zip (run a (cell i.unpair.1)) (run b (cell i.unpair.2))) (by
      obtain ⟨p,h⟩ : Finitary (run a) := a.2
      obtain ⟨q,g⟩ : Finitary (run b) := b.2
      refine ⟨(p ×ˢ q).image (fun ij => ij.1.pair ij.2), fun i hi => ?_⟩
      by_cases hp : i.unpair.1 ∈ p
      · have hq : i.unpair.2 ∉ q := fun hq => hi
          (Finset.mem_image.mpr ⟨i.unpair,
            Finset.mem_product.mpr ⟨hp,hq⟩, Nat.pair_unpair i⟩)
        rw [g _ hq]; simp
      rw [h _ hp]; simp)

lemma kron_zip (a b : Mat O) (x y) :
    run (kron a b) (zip x y) = zip (run a x) (run b y) := by
  induction x using cells_induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | smul _ _ h => simp [h]
  | basis i =>
    induction y using cells_induction with
    | zero => simp
    | add _ _ h g => simp [h,g]
    | smul _ _ h => simp [h]
    | basis j => simp [kron, zip_cell]

def tensor : Mat O →ₗ[O] Mat O →ₗ[O] Mat O :=
  LinearMap.mk₂ O kron
    (fun _ _ _ => ext_zip (by simp [kron_zip]))
    (fun _ _ _ => ext_zip (by simp [kron_zip]))
    (fun _ _ _ => ext_zip (by simp [kron_zip]))
    (fun _ _ _ => ext_zip (by simp [kron_zip]))

@[simp]
lemma tensor_zip (a b : Mat O) (x y) :
    run (tensor a b) (zip x y) = zip (run a x) (run b y) :=
  kron_zip a b x y

lemma tt (a b x y : Mat O) :
    tensor a b * tensor x y = tensor (a*x) (b*y) :=
  ext_zip (by simp)

lemma Obj.tensor {a b : Mat O} (ha : Obj a) (hb : Obj b) : Obj (tensor a b) := by
  intro i
  rw [← Nat.pair_unpair i, ← zip_cell, tensor_zip]
  rcases ha i.unpair.1 with h|h <;> rcases hb i.unpair.2 with g|g <;> simp [h,g]

lemma tensor_piece (i j k l : ℕ) :
    tensor (piece i j : Mat O) (piece k l) = piece (i.pair k) (j.pair l) := by
  apply ext_zip
  intro x y
  simp [run_piece, zip_val, zip_cell, mul_smul]
  rw [smul_comm]

def e : Mat O := piece 0 0

lemma obj_e : Obj (e : Mat O) := obj_piece 0

@[simp] lemma zip_unit : zip (cell 0 : Vec O) (cell 0) = cell 0 :=
  zip_cell 0 0

@[simp] lemma te : tensor (e : Mat O) e = e :=
  tensor_piece 0 0 0 0

lemma run_e (x : Vec O) : run e x = x 0 • cell 0 := run_piece 0 0 x

lemma Obj.run_idem {a : Mat O} (h : Obj a) (x) :
    run a (run a x) = run a x := by
  rw [← run_mul, h.idem]

lemma ext_zip₃ {a b : Mat O}
    (h : ∀ x y z, run a (zip (zip x y) z) = run b (zip (zip x y) z)) :
    a = b := by
  apply ext_zip
  intro v z
  induction v using pairs_induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | pairs x y => exact h x y z

lemma ext_zip₃' {a b : Mat O}
    (h : ∀ x y z, run a (zip x (zip y z)) = run b (zip x (zip y z))) :
    a = b := by
  apply ext_zip
  intro x v
  induction v using pairs_induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | pairs y z => exact h x y z

lemma ext_zip₄ {a b : Mat O}
    (h : ∀ x y z w, run a (zip (zip (zip x y) z) w) = run b (zip (zip (zip x y) z) w)) :
    a = b := by
  apply ext_zip₃
  intro v z w
  induction v using pairs_induction with
  | zero => simp
  | add _ _ h g => simp [h,g]
  | pairs x y => exact h x y z w

end Mat

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
