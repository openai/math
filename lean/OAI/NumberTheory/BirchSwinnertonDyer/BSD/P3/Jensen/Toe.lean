module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Series
public import Mathlib.Data.Matrix.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.Bin

/-!
# Jets: lower triangular Toeplitz blocks

Here columns index the inputs, so composition of jets is compatible
with multiplication in `Matrix _ _ (End W)` (in that order).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol


variable {n : ℕ}

section

variable {A B D : Type*}

/-- Lower triangular Toeplitz matrix of a sequence, row and column
indices in `Fin n`. -/
def toe [Zero A] (a : ℕ → A) (i j : Fin n) : A :=
  if j ≤ i then a (i.val - j.val) else 0

@[simp] lemma toe_diag [Zero A] (a : ℕ → A) (i : Fin n) : toe a i i = a 0 := by simp [toe]

lemma toe_eq_zero [Zero A] {a : ℕ → A} {i j : Fin n} (h : i < j) : toe a i j = 0 :=
  _root_.ite_eq_right h.not_ge

lemma toe_map [Zero A] [Zero B] (f : A → B) (hf : f 0 = 0)
    (a : ℕ → A) (i j : Fin n) :
    toe (fun k ↦ f (a k)) i j = f (toe a i j) := by
  unfold toe
  split <;> simp [hf]

lemma toe_single [Zero A] (a : A) (i j : Fin n) :
    toe (fun k ↦ if k = 0 then a else 0) i j = if i = j then a else 0 := by
  simp only [toe]
  split_ifs <;> first | rfl | omega

open Finset in
lemma toe_cauchy [Zero A] [Zero B] [AddCommMonoid D] (m : A → B → D)
    (hl : ∀ b, m 0 b = 0) (hr : ∀ a, m a 0 = 0)
    (a : ℕ → A) (b : ℕ → B) (i j : Fin n) :
    toe (fun k ↦ ∑ p ∈ antidiagonal k, m (a p.1) (b p.2)) i j =
      ∑ x, m (toe a x j) (toe b i x) := by
  trans ∑ x : Fin n with j ≤ x ∧ x ≤ i, m (a (x.val-j.val)) (b (i.val-x.val))
  · rw [toe]
    split
    · refine sum_bij' (fun p hp ↦ ⟨j.val+p.1, by rw [mem_antidiagonal] at hp; omega⟩)
        (fun x _ ↦ (x.val-j.val, i.val-x.val)) ?_ ?_ ?_ ?_ ?_
      · simp [Fin.le_def, -Fin.val_fin_le]; omega
      · simp; omega
      · simp; omega
      · simp [Fin.ext_iff]; omega
      · intro p hp
        rw [mem_antidiagonal] at hp
        simp [show i.val - (j.val + p.1) = p.2 by omega]
    · symm
      exact sum_eq_zero fun x hx ↦ by simp at hx; omega
  · rw [sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : j ≤ x <;> by_cases h' : x ≤ i <;> simp [toe, h, h', hl, hr]

end

section

variable {C : Type*} [Category C] [Preadditive C] {X Y Z : Formal C}

lemma toe_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i j : Fin n) :
    toe (f ≫ g) i j = ∑ x, toe f x j ≫ toe g i x :=
  toe_cauchy (· ≫ ·) (by simp) (by simp) f g i j

lemma toe_const {A B : C} (f : A ⟶ B) (i j : Fin n) :
    toe (Formal.const f) i j = if i = j then f else 0 :=
  toe_single f i j

lemma toe_id (i j : Fin n) :
    toe (𝟙 X) i j = if i = j then 𝟙 X.base else 0 :=
  toe_single (𝟙 X.base) i j

lemma toe_add (f g : X ⟶ Y) (i j : Fin n) :
    toe (f + g) i j = toe f i j + toe g i j := by
  unfold toe
  split <;> simp

lemma toe_smul {R : Type*} [Semiring R] [Linear R C] (r : R) (f : X ⟶ Y) (i j : Fin n) :
    toe (r • f) i j = r • toe f i j :=
  toe_map (r • ·) (by simp) f i j

end

/-! ## Big jets

For series of real maps. We use two slots at each jet position to
encode the real and imaginary parts (in that order).
-/

/-- Components of the real matrix of multiplication by a complex number. -/
def digitPart : Bool → Bool → (ℂ →+ ℝ)
  | false, false => Complex.reAddGroupHom
  | false, true => -Complex.imAddGroupHom
  | true, false => Complex.imAddGroupHom
  | true, true => Complex.reAddGroupHom

lemma digitPart_norm (i j : Bool) (a : ℂ) : ‖digitPart i j a‖ ≤ ‖a‖ := by
  cases i <;> cases j <;> simp [digitPart, Complex.abs_re_le_norm, Complex.abs_im_le_norm]

lemma digitPart_one (i j : Bool) : digitPart i j 1 = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [digitPart]

lemma digitPart_mul (i j : Bool) (a b : ℂ) :
    digitPart i j (a*b) = ∑ x, digitPart x j a * digitPart i x b := by
  cases i <;> cases j <;> simp [digitPart] <;> ring

/-- Entry in the real matrix on jets of multiplication by
`(c + r ζ)^m`. -/
def digit (c r : ℂ) (i j : Fin n × Bool) (m : ℕ) : ℝ :=
  digitPart i.2 j.2 (toe (Formal.bin c r m) i.1 j.1)

lemma digit_norm (c r : ℂ) (i j : Fin n × Bool) (m : ℕ) :
    ‖digit c r i j m‖ ≤ (‖c‖ + ‖r‖)^m := by
  refine (digitPart_norm ..).trans ?_
  rw [toe]
  split
  · exact Formal.norm_bin_le ..
  · rw [norm_zero]; positivity

lemma digit_zero (c r : ℂ) (i j : Fin n × Bool) :
    digit c r i j 0 = if i = j then 1 else 0 := by
  have e : Formal.bin c r 0 = fun k ↦ if k = 0 then 1 else 0 := by
    funext k
    cases k
    · simp
    · simp [Formal.bin_of_lt]
  rw [digit, e, toe_single]
  split
  · rw [digitPart_one]
    simp [Prod.ext_iff, *]
  · simp [Prod.ext_iff, *]

lemma digit_add (c r : ℂ) (i j : Fin n × Bool) (k l : ℕ) :
    digit c r i j (k+l) = ∑ x, digit c r x j k * digit c r i x l := by
  rw [digit, show Formal.bin c r (k+l) = _ from funext (Formal.bin_add c r k l),
    toe_cauchy _ (by simp) (by simp), map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ digitPart_mul ..

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {X Y W : C}

/-- Entry of the real matrix of a jet substitution. -/
def bigCoeff (f : Series X Y) (c r : ℂ) (i j : Fin n × Bool) : X ⟶ Y :=
  ∑' m, digit c r i j m • f m

lemma bigCoeff_const (f : X ⟶ Y) (c r : ℂ) (i j : Fin n × Bool) :
    bigCoeff (Formal.const f) c r i j = if i = j then f else 0 := by
  rw [bigCoeff, tsum_eq_single 0, digit_zero]
  · split <;> simp
  · intro m hm
    simp [Formal.const_apply, hm]

/-- Real matrix on the first `n` jet coefficients of multiplication by
`f (c + r ζ)`. Rows and columns use position and a boolean for real
(`false`) or imaginary (`true`) part. -/
def bigJet (f : Series W W) (c r : ℂ) (n : ℕ) :
    Matrix (Fin n × Bool) (Fin n × Bool) (End W) :=
  .of (bigCoeff f c r)

lemma bigJet_const (f : W ⟶ W) (c r : ℂ) (n : ℕ) :
    bigJet (Formal.const f) c r n = Matrix.diagonal (fun _ ↦ f) := by
  ext i j
  rw [Matrix.diagonal_apply]
  exact bigCoeff_const ..

lemma bigJet_id (W : C) (c r : ℂ) (n : ℕ) :
    bigJet (𝟙 (Formal.of W)) c r n = 1 := by
  rw [← Formal.const_id, bigJet_const]
  rfl

lemma bigJet_zero (c r : ℂ) (n : ℕ) :
    bigJet (0 : Series W W) c r n = 0 := by
  rw [← Formal.const_zero, bigJet_const]
  exact Matrix.diagonal_zero

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
