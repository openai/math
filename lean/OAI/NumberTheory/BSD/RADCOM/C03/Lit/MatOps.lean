module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Mold

/-! # Algebra on matrix families indexed by molds

Pure operations, before admissibility restrictions. We use ordinary
equality, and also a relation `Same` for eventual equality.

Notations in scope `OAI.NumberTheory.BSD.RADCOM.Mold`:
`B ⊚ₘ A` (comp) and `A ≈ₘ A'` (Same).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mold

open Filter Budget
open scoped Kronecker

variable {X Y Z T U V : Mold}

scoped infixr:70 " ⊚ₘ " => Mat.comp

abbrev Mat.Same (A B : X.Mat Y) : Prop := ∀ᶠ D in divFilter, A D = B D

scoped infix:50 " ≈ₘ " => Mat.Same

lemma id_one : (1 : Mold).id = 1 := rfl
lemma id_block : block.id = 1 := rfl
lemma id_atom (k n e) : (atom k n e).id = e := rfl
lemma id_plain (k n) : (plain k n).id = 1 := rfl

namespace Mat

variable (A A' : X.Mat Y) (B B' : Y.Mat Z) (D : ℕ) (x : ℕ → KB)

lemma comp_apply (B : Y.Mat Z) (A : X.Mat Y) (D : ℕ) : (B ⊚ₘ A) D = B D * A D := rfl

lemma comp_assoc (C : Z.Mat T) (B : Y.Mat Z) (A : X.Mat Y) : (C ⊚ₘ B) ⊚ₘ A = C ⊚ₘ B ⊚ₘ A :=
  funext fun _ => Matrix.mul_assoc _ _ _

@[simp] lemma one_comp : (1 : Y.Mat Y) ⊚ₘ A = A := funext fun _ => Matrix.one_mul _
@[simp] lemma comp_one : A ⊚ₘ (1 : X.Mat X) = A := funext fun _ => Matrix.mul_one _

@[simp] lemma zero_comp (A : X.Mat Y) : (0 : Y.Mat Z) ⊚ₘ A = 0 :=
  funext fun _ => Matrix.zero_mul _

@[simp] lemma comp_zero (B : Y.Mat Z) : B ⊚ₘ (0 : X.Mat Y) = 0 :=
  funext fun _ => Matrix.mul_zero _

lemma add_comp (B B' : Y.Mat Z) (A : X.Mat Y) :
    (B + B') ⊚ₘ A = B ⊚ₘ A + B' ⊚ₘ A :=
  funext fun _ => Matrix.add_mul ..

lemma comp_add (B : Y.Mat Z) (A A' : X.Mat Y) :
    B ⊚ₘ (A + A') = B ⊚ₘ A + B ⊚ₘ A' :=
  funext fun _ => Matrix.mul_add ..

@[simp] lemma neg_comp (B : Y.Mat Z) (A : X.Mat Y) :
    (-B) ⊚ₘ A = -(B ⊚ₘ A) :=
  funext fun _ => Matrix.neg_mul ..

@[simp] lemma comp_neg (B : Y.Mat Z) (A : X.Mat Y) :
    B ⊚ₘ (-A) = -(B ⊚ₘ A) :=
  funext fun _ => Matrix.mul_neg ..

lemma sub_comp (B B' : Y.Mat Z) (A : X.Mat Y) :
    (B - B') ⊚ₘ A = B ⊚ₘ A - B' ⊚ₘ A :=
  funext fun _ => Matrix.sub_mul ..

lemma comp_sub (B : Y.Mat Z) (A A' : X.Mat Y) :
    B ⊚ₘ (A - A') = B ⊚ₘ A - B ⊚ₘ A' :=
  funext fun _ => Matrix.mul_sub ..

lemma smul_comp (x : ℕ → KB) (B : Y.Mat Z) (A : X.Mat Y) :
    (x • B) ⊚ₘ A = x • (B ⊚ₘ A) :=
  funext fun D => Matrix.smul_mul (x D) (B D) (A D)

lemma comp_smul (B : Y.Mat Z) (x : ℕ → KB) (A : X.Mat Y) :
    B ⊚ₘ (x • A) = x • (B ⊚ₘ A) :=
  funext fun D => Matrix.mul_smul (B D) (x D) (A D)

lemma sum_comp {ι : Type*} (s : Finset ι) (B : ι → Y.Mat Z) (A : X.Mat Y) :
    (∑ i ∈ s, B i) ⊚ₘ A = ∑ i ∈ s, B i ⊚ₘ A :=
  map_sum (AddMonoidHom.mk' (· ⊚ₘ A) (fun _ _ => add_comp ..)) B s

lemma comp_sum {ι : Type*} (B : Y.Mat Z) (s : Finset ι) (A : ι → X.Mat Y) :
    B ⊚ₘ (∑ i ∈ s, A i) = ∑ i ∈ s, B ⊚ₘ A i :=
  map_sum (AddMonoidHom.mk' (B ⊚ₘ ·) (fun _ _ => comp_add ..)) A s

lemma ten_apply (A : X.Mat Y) (B : Z.Mat T) (D : ℕ) : A.ten B D = A D ⊗ₖ B D := rfl

@[simp] lemma zero_ten (B : Z.Mat T) : ten (0 : X.Mat Y) B = 0 :=
  funext fun D => Matrix.zero_kronecker (B D)

@[simp] lemma ten_zero (A : X.Mat Y) : A.ten (0 : Z.Mat T) = 0 :=
  funext fun D => Matrix.kronecker_zero (A D)

lemma add_ten (A A' : X.Mat Y) (B : Z.Mat T) :
    (A + A').ten B = A.ten B + A'.ten B :=
  funext fun D => Matrix.add_kronecker (A D) (A' D) (B D)

lemma ten_add (A : X.Mat Y) (B B' : Z.Mat T) :
    A.ten (B + B') = A.ten B + A.ten B' :=
  funext fun D => Matrix.kronecker_add (A D) (B D) (B' D)

lemma smul_ten (x : ℕ → KB) (A : X.Mat Y) (B : Z.Mat T) :
    (x • A).ten B = x • A.ten B :=
  funext fun D => Matrix.smul_kronecker (x D) (A D) (B D)

lemma ten_smul (A : X.Mat Y) (x : ℕ → KB) (B : Z.Mat T) :
    A.ten (x • B) = x • A.ten B :=
  funext fun D => Matrix.kronecker_smul (x D) (A D) (B D)

@[simp] lemma neg_ten (A : X.Mat Y) (B : Z.Mat T) : (-A).ten B = - A.ten B :=
  eq_neg_of_add_eq_zero_left (by rw [← add_ten, neg_add_cancel, zero_ten])

@[simp] lemma ten_neg (A : X.Mat Y) (B : Z.Mat T) : A.ten (-B) = - A.ten B :=
  eq_neg_of_add_eq_zero_left (by rw [← ten_add, neg_add_cancel, ten_zero])

lemma sub_ten (A A' : X.Mat Y) (B : Z.Mat T) :
    (A - A').ten B = A.ten B - A'.ten B := by simp [sub_eq_add_neg, add_ten]

lemma ten_sub (A : X.Mat Y) (B B' : Z.Mat T) :
    A.ten (B - B') = A.ten B - A.ten B' := by simp [sub_eq_add_neg, ten_add]

lemma ten_comp_ten (A : X.Mat Y) (B : Z.Mat T) (C : U.Mat X) (D : V.Mat Z) :
    A.ten B ⊚ₘ C.ten D = (A ⊚ₘ C).ten (B ⊚ₘ D) :=
  funext fun i => (Matrix.mul_kronecker_mul (A i) (C i) (B i) (D i)).symm

lemma pair_apply (A : X.Mat Y) (B : X.Mat Z) (D : ℕ) :
    A.pair B D = Matrix.fromRows (A D) (B D) := rfl

lemma copair_apply (A : X.Mat Z) (B : Y.Mat Z) (D : ℕ) :
    A.copair B D = Matrix.fromCols (A D) (B D) := rfl

lemma pair_comp (A : X.Mat Y) (B : X.Mat Z) (C : T.Mat X) :
    A.pair B ⊚ₘ C = (A ⊚ₘ C).pair (B ⊚ₘ C) :=
  funext fun D => Matrix.fromRows_mul (A D) (B D) (C D)

lemma comp_copair (C : Z.Mat T) (A : X.Mat Z) (B : Y.Mat Z) :
    C ⊚ₘ A.copair B = (C ⊚ₘ A).copair (C ⊚ₘ B) :=
  funext fun D => Matrix.mul_fromCols (C D) (A D) (B D)

lemma copair_comp_pair (A : X.Mat Z) (B : Y.Mat Z) (C : T.Mat X) (D : T.Mat Y) :
    A.copair B ⊚ₘ C.pair D = A ⊚ₘ C + B ⊚ₘ D :=
  funext fun i => Matrix.fromCols_mul_fromRows (A i) (B i) (C i) (D i)

@[simp] lemma pair_zero_zero : pair (0 : X.Mat Y) (0 : X.Mat Z) = 0 := by
  ext D (i|i) <;> rfl

@[simp] lemma copair_zero_zero : copair (0 : X.Mat Z) (0 : Y.Mat Z) = 0 := by
  ext D i (j|j) <;> rfl

lemma pair_add (A A' : X.Mat Y) (B B' : X.Mat Z) :
    (A+A').pair (B+B') = A.pair B + A'.pair B' := by
  ext D (i|i) <;> rfl

lemma copair_add (A A' : X.Mat Z) (B B' : Y.Mat Z) :
    (A+A').copair (B+B') = A.copair B + A'.copair B' := by
  ext D i (j|j) <;> rfl

lemma pair_sub (A A' : X.Mat Y) (B B' : X.Mat Z) :
    (A-A').pair (B-B') = A.pair B - A'.pair B' := by
  ext D (i|i) <;> rfl

lemma copair_sub (A A' : X.Mat Z) (B B' : Y.Mat Z) :
    (A-A').copair (B-B') = A.copair B - A'.copair B' := by
  ext D i (j|j) <;> rfl

lemma pair_smul (x : ℕ → KB) (A : X.Mat Y) (B : X.Mat Z) :
    (x • A).pair (x • B) = x • A.pair B := by
  ext D (i|i) <;> rfl

lemma copair_smul (x : ℕ → KB) (A : X.Mat Z) (B : Y.Mat Z) :
    (x • A).copair (x • B) = x • A.copair B := by
  ext D i (j|j) <;> rfl

/-- Block diagonal. -/
def both (A : X.Mat Y) (B : Z.Mat T) : (X+Z).Mat (Y+T) :=
  fun D => Matrix.fromBlocks (A D) 0 0 (B D)

lemma both_pair (A : X.Mat Y) (B : Z.Mat T) :
    A.both B = (A.copair 0).pair (copair 0 B) := by
  ext D (i|i) (j|j) <;> rfl

lemma both_copair (A : X.Mat Y) (B : Z.Mat T) :
    A.both B = (A.pair 0).copair (pair 0 B) := by
  ext D (i|i) (j|j) <;> rfl

lemma both_comp_pair (A : X.Mat Y) (B : Z.Mat T) (C : U.Mat X) (D : U.Mat Z) :
    A.both B ⊚ₘ C.pair D = (A ⊚ₘ C).pair (B ⊚ₘ D) := by
  simp [both_pair, pair_comp, copair_comp_pair]

lemma copair_comp_both (A : X.Mat Z) (B : Y.Mat Z) (C : T.Mat X) (D : U.Mat Y) :
    A.copair B ⊚ₘ C.both D = (A ⊚ₘ C).copair (B ⊚ₘ D) := by
  simp [both_copair, comp_copair, copair_comp_pair]

lemma both_comp_both (A : X.Mat Y) (B : Z.Mat T) (C : U.Mat X) (D : V.Mat Z) :
    A.both B ⊚ₘ C.both D = (A ⊚ₘ C).both (B ⊚ₘ D) := by
  rw [both_pair C, both_comp_pair]
  simp [comp_copair, both_pair]

@[simp] lemma both_one : both (1 : X.Mat X) (1 : Y.Mat Y) = 1 :=
  funext fun D => Matrix.fromBlocks_one (l := X.ix D) (m := Y.ix D)

@[simp] lemma ten_one : ten (1 : X.Mat X) (1 : Y.Mat Y) = 1 :=
  funext fun D => Matrix.one_kronecker_one (m := X.ix D) (n := Y.ix D)

end Mat

lemma id_add : (X+Y).id = X.id.both Y.id := rfl
lemma id_mul : (X*Y).id = X.id.ten Y.id := rfl

open Mat

lemma pair_fst_snd (X Y : Mold) : (X.fst Y).pair (X.snd Y) = (X+Y).id :=
  (both_pair ..).symm

lemma copair_inl_inr (X Y : Mold) : (X.inl Y).copair (X.inr Y) = (X+Y).id :=
  (both_copair ..).symm

lemma fst_comp_pair (A : X.Mat Y) (B : X.Mat Z) :
    Y.fst Z ⊚ₘ A.pair B = Y.id ⊚ₘ A := by simp [fst, copair_comp_pair]

lemma snd_comp_pair (A : X.Mat Y) (B : X.Mat Z) :
    Y.snd Z ⊚ₘ A.pair B = Z.id ⊚ₘ B := by simp [snd, copair_comp_pair]

lemma copair_comp_inl (A : X.Mat Z) (B : Y.Mat Z) :
    A.copair B ⊚ₘ X.inl Y = A ⊚ₘ X.id := by simp [inl, copair_comp_pair]

lemma copair_comp_inr (A : X.Mat Z) (B : Y.Mat Z) :
    A.copair B ⊚ₘ X.inr Y = B ⊚ₘ Y.id := by simp [inr, copair_comp_pair]

variable (x y : ℕ → KB)

@[simp] lemma num_apply (D i j) : num x D i j = x D := rfl
@[simp] lemma num_zero : num 0 = 0 := rfl
@[simp] lemma num_one : num 1 = (1 : Mold).id := by
  ext D ⟨⟩ ⟨⟩
  simp [id_one]

lemma num_smul : num x = x • (1 : Mold).id := by
  ext D ⟨⟩ ⟨⟩
  simp [id_one]

lemma num_add : num (x+y) = num x + num y := rfl
lemma num_neg : num (-x) = -num x := rfl
lemma num_sub : num (x-y) = num x - num y := rfl

lemma num_mul : num (x*y) = num x ⊚ₘ num y := by
  simp only [num_smul]
  rw [smul_comp, id_one, one_comp, mul_smul]

@[simp] lemma entries_num : entries (num x) = scalar x := by
  ext D z
  exact ⟨by rintro ⟨_,_,rfl⟩; exact rfl, by rintro rfl; exact ⟨(), (), rfl⟩⟩

namespace Mat

variable {A A' A'' : X.Mat Y}

@[refl] lemma Same.refl (A : X.Mat Y) : A ≈ₘ A := Eventually.of_forall fun _ => rfl
@[symm] lemma Same.symm (h : A ≈ₘ A') : A' ≈ₘ A := h.mono fun _ => Eq.symm
lemma Same.trans (h : A ≈ₘ A') (k : A' ≈ₘ A'') : A ≈ₘ A'' :=
  (h.and k).mono fun _ p => p.1.trans p.2

instance : Trans (Same (X := X) (Y := Y)) Same Same := ⟨Same.trans⟩

lemma Same.trans_eq (h : A ≈ₘ A') (k : A' = A'') : A ≈ₘ A'' := k ▸ h

lemma Same.add {B B' : X.Mat Y} (h : A ≈ₘ A') (k : B ≈ₘ B') :
    A+B ≈ₘ A'+B' :=
  (h.and k).mono fun _ p => congrArg₂ (· + ·) p.1 p.2

lemma Same.neg (h : A ≈ₘ A') : -A ≈ₘ -A' :=
  h.mono fun _ e => congrArg (-·) e

lemma Same.sub {B B' : X.Mat Y} (h : A ≈ₘ A') (k : B ≈ₘ B') :
    A-B ≈ₘ A'-B' := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add k.neg

lemma Same.smul (h : A ≈ₘ A') (x : ℕ → KB) : x • A ≈ₘ x • A' :=
  h.mono fun D e => congrArg (x D • ·) e

lemma Same.comp {C C' : Z.Mat X} (h : A ≈ₘ A') (k : C ≈ₘ C') :
    A ⊚ₘ C ≈ₘ A' ⊚ₘ C' :=
  (h.and k).mono fun _ p => congrArg₂ (· * ·) p.1 p.2

lemma Same.ten {B B' : Z.Mat T} (h : A ≈ₘ A') (k : B ≈ₘ B') :
    A.ten B ≈ₘ A'.ten B' :=
  (h.and k).mono fun _ p => congrArg₂ (· ⊗ₖ ·) p.1 p.2

lemma Same.whiskerLeft (h : A ≈ₘ A') (B : Y.Mat Z) :
    B ⊚ₘ A ≈ₘ B ⊚ₘ A' := (Same.refl B).comp h

lemma Same.whiskerRight (h : A ≈ₘ A') (C : Z.Mat X) :
    A ⊚ₘ C ≈ₘ A' ⊚ₘ C := h.comp (Same.refl C)

lemma Same.pair {B B' : X.Mat Z} (h : A ≈ₘ A') (k : B ≈ₘ B') :
    A.pair B ≈ₘ A'.pair B' :=
  (h.and k).mono fun _ p => congrArg₂ Matrix.fromRows p.1 p.2

lemma Same.copair {B B' : Z.Mat Y} (h : A ≈ₘ A') (k : B ≈ₘ B') :
    A.copair B ≈ₘ A'.copair B' :=
  (h.and k).mono fun _ p => congrArg₂ Matrix.fromCols p.1 p.2

lemma Same.both {B B' : Z.Mat T} (h : A ≈ₘ A') (k : B ≈ₘ B') :
    A.both B ≈ₘ A'.both B' := by
  rw [both_pair, both_pair]
  exact (h.copair (.refl _)).pair ((Same.refl _).copair k)

end Mat
end OAI.NumberTheory.BSD.RADCOM.Mold
