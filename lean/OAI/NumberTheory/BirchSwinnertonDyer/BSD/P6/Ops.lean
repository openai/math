module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RMat.Product


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

variable {X Y Z U : RList}

namespace RMat

lemma Regular.mul [CostLinear ℝ C] {f : RMat W Y Z} {g : RMat W X Y}
    (hf : Regular f) (hg : Regular g) : Regular (f * g) :=
  (hf.decay.mul hg.decay (fun _ _ => le_rfl) band_triangle).relax (add_zero _).ge

end RMat

namespace RM

instance : Zero (RM W X Y) := ⟨⟨0, .zero⟩⟩
instance : Neg (RM W X Y) := ⟨fun f => ⟨-f.mat, f.regular.neg⟩⟩
instance : Add (RM W X Y) := ⟨fun f g => ⟨f.mat + g.mat, f.regular.add g.regular⟩⟩
instance : Sub (RM W X Y) := ⟨fun f g => ⟨f.mat - g.mat, f.regular.sub g.regular⟩⟩

@[simp] theorem zero_apply (i : Y) (j : X) : (0 : RM W X Y) i j = 0 := rfl
@[simp] theorem neg_apply (f : RM W X Y) (i : Y) (j : X) : (-f) i j = -f i j := rfl

@[simp] theorem add_apply (f g : RM W X Y) (i : Y) (j : X) :
    (f + g) i j = f i j + g i j := rfl

@[simp] theorem sub_apply (f g : RM W X Y) (i : Y) (j : X) :
    (f - g) i j = f i j - g i j := rfl

instance : AddCommGroup (RM W X Y) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]
  add_comm _ _ := by ext; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → RM W X Y) (i : Y) (j : X) :
    (∑ k ∈ s, f k) i j = ∑ k ∈ s, f k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hk ih => simp [hk, ih]

/-- Transposition. -/
def t (f : RM W X Y) : RM W Y X := ⟨f.mat.t, f.regular.t⟩

@[simp] theorem t_apply (f : RM W X Y) (i : X) (j : Y) :
    f.t i j = f j i := rfl

/-- Action on the left factor. -/
def L (f : RM W X Y) (Z : RList) : RM W (X * Z) (Y * Z) :=
  ⟨f.mat.L Z, f.regular.L Z⟩

lemma L_apply (f : RM W X Y) (i : (Y * Z : RList)) (j : (X * Z : RList))
    [Decidable (i.2 = j.2)] :
    f.L Z i j = if i.2 = j.2 then f i.1 j.1 else 0 :=
  RMat.L_apply ..

/-- Action on the right factor. -/
def R (f : RM W X Y) (Z : RList) : RM W (Z * X) (Z * Y) :=
  ⟨f.mat.R Z, f.regular.R Z⟩

lemma R_apply (f : RM W X Y) (i : (Z * Y : RList)) (j : (Z * X : RList))
    [Decidable (i.1 = j.1)] :
    f.R Z i j = if i.1 = j.1 then f i.2 j.2 else 0 :=
  RMat.R_apply ..

/-- Action on the left factor for a column. -/
def LUnit (f : RM W 1 Y) (Z : RList) : RM W Z (Y * Z) :=
  ⟨f.mat.LUnit Z, f.regular.LUnit Z⟩

lemma LUnit_apply (f : RM W 1 Y) (i : (Y * Z : RList)) (j : Z)
    [Decidable (i.2 = j)] :
    f.LUnit Z i j = if i.2 = j then f i.1 () else 0 :=
  RMat.LUnit_apply ..

variable [CostLinear ℝ C]

instance : One (RM W X X) := ⟨⟨1, .one⟩⟩

theorem one_apply (i j : X) [Decidable (i = j)] :
    (1 : RM W X X) i j = if i = j then 1 else 0 :=
  RMat.one_apply ..

/-- Constant diagonal operator. -/
def diag (X : RList) (a : End W) (ha : Tame a) : RM W X X :=
  ⟨RMat.diag X a, .diag X a ha⟩

theorem diag_apply (a : End W) (ha : Tame a) (i j : X) [Decidable (i = j)] :
    diag X a ha i j = if i = j then sconst a else 0 :=
  RMat.diag_apply ..

@[default_instance 1]
instance : HMul (RM W Y Z) (RM W X Y) (RM W X Z) where
  hMul f g := ⟨f.mat * g.mat, f.regular.mul g.regular⟩

theorem mul_apply (f : RM W Y Z) (g : RM W X Y) (i : Z) (k : X) :
    (f * g) i k = ∑' j, f i j * g j k := rfl

theorem summable (f : RM W Y Z) (g : RM W X Y) (i : Z) (k : X) :
    Summable fun j => f i j * g j k :=
  f.regular.summable g.regular ..

theorem hasSum (f : RM W Y Z) (g : RM W X Y) (i : Z) (k : X) :
    HasSum (fun j => f i j * g j k) ((f * g) i k) :=
  (f.summable g ..).hasSum

instance : Mul (RM W X X) where
  mul f g := f * g

protected theorem mul_assoc (f : RM W Z U) (g : RM W Y Z) (h : RM W X Y) :
    f * g * h = f * (g * h) := by
  ext i l
  simp_rw [mul_apply, ← (f.summable g ..).tsum_mul_right,
    ← (g.summable h ..).tsum_mul_left, ← mul_assoc]
  exact Summable.tsum_comm (f.regular.summable3 g.regular h.regular ..)

protected theorem add_mul (f g : RM W Y Z) (h : RM W X Y) :
    (f + g) * h = f * h + g * h := by
  ext i k
  simp only [add_apply, mul_apply, add_mul]
  exact (f.summable h ..).tsum_add (g.summable h ..)

protected theorem mul_add (f : RM W Y Z) (g h : RM W X Y) :
    f * (g + h) = f * g + f * h := by
  ext i k
  simp only [add_apply, mul_apply, mul_add]
  exact (f.summable g ..).tsum_add (f.summable h ..)

@[simp] protected theorem zero_mul (f : RM W X Y) :
    (0 : RM W Y Z) * f = 0 := by ext; simp [mul_apply]

@[simp] protected theorem mul_zero (f : RM W Y Z) :
    f * (0 : RM W X Y) = 0 := by ext; simp [mul_apply]

@[simp] protected theorem one_mul (f : RM W X Y) :
    (1 : RM W Y Y) * f = f := by
  classical
  ext
  simp [mul_apply, one_apply, ite_mul]

@[simp] protected theorem mul_one (f : RM W X Y) :
    f * (1 : RM W X X) = f := by
  classical
  ext
  simp [mul_apply, one_apply, mul_ite]

instance : Ring (RM W X X) where
  mul_assoc := RM.mul_assoc
  one_mul := RM.one_mul
  mul_one := RM.mul_one
  zero_mul := RM.zero_mul
  mul_zero := RM.mul_zero
  left_distrib := RM.mul_add
  right_distrib := RM.add_mul

@[simp] protected theorem neg_mul (f : RM W Y Z) (g : RM W X Y) :
    (-f) * g = -(f * g) := by ext; simp [mul_apply, tsum_neg]

@[simp] protected theorem mul_neg (f : RM W Y Z) (g : RM W X Y) :
    f * (-g) = -(f * g) := by ext; simp [mul_apply, tsum_neg]

protected theorem sub_mul (f g : RM W Y Z) (h : RM W X Y) :
    (f - g) * h = f * h - g * h := by simp [sub_eq_add_neg, RM.add_mul]

protected theorem mul_sub (f : RM W Y Z) (g h : RM W X Y) :
    f * (g - h) = f * g - f * h := by simp [sub_eq_add_neg, RM.mul_add]

protected theorem sum_mul {ι : Type*} (s : Finset ι) (f : ι → RM W Y Z) (g : RM W X Y) :
    (∑ i ∈ s, f i) * g = ∑ i ∈ s, f i * g :=
  map_sum (AddMonoidHom.mk' (fun x : RM W Y Z => x * g) (fun _ _ => RM.add_mul ..)) ..

protected theorem mul_sum {ι : Type*} (f : RM W Y Z) (s : Finset ι) (g : ι → RM W X Y) :
    f * (∑ i ∈ s, g i) = ∑ i ∈ s, f * g i :=
  map_sum (AddMonoidHom.mk' (fun x : RM W X Y => f * x) (fun _ _ => RM.mul_add ..)) ..

theorem diag_mul_apply (a : End W) (ha : Tame a) (f : RM W X Y) (i : Y) (j : X) :
    (diag Y a ha * f) i j = sconst a * f i j := by
  classical
  simp [mul_apply, diag_apply, ite_mul]

theorem mul_diag_apply (f : RM W X Y) (a : End W) (ha : Tame a) (i : Y) (j : X) :
    (f * diag X a ha) i j = f i j * sconst a := by
  classical
  simp [mul_apply, diag_apply, mul_ite]

@[simp] theorem diag_zero (X : RList) (h : Tame (0 : End W)) :
    diag X (0 : End W) h = 0 := by
  classical
  ext
  simp [diag_apply]

@[simp] theorem diag_one (X : RList) (h : Tame (1 : End W)) :
    diag X (1 : End W) h = 1 := rfl

theorem diag_mul_diag (X : RList) (a b : End W) (ha : Tame a) (hb : Tame b) :
    diag X a ha * diag X b hb = diag X (a * b) (ha.mul hb) := by
  classical
  ext i j
  rw [diag_mul_apply, diag_apply, diag_apply, sconst_mul]
  split <;> simp

end RM

omit [CostCat C] [Linear ℝ C] in
theorem coeff_sconst (a : End W) (n : ℕ) :
    Formal.coeff (sconst a) n = if n = 0 then a else 0 := rfl

omit [CostCat C] [Linear ℝ C] in
theorem coeff_sconst_mul (a : End W) (f : End (Formal.of W)) (n : ℕ) :
    Formal.coeff (sconst a * f) n = a * Formal.coeff f n :=
  sconst_mul_apply ..

omit [CostCat C] [Linear ℝ C] in
theorem coeff_mul_sconst (f : End (Formal.of W)) (a : End W) (n : ℕ) :
    Formal.coeff (f * sconst a) n = Formal.coeff f n * a :=
  mul_sconst_apply ..

namespace RM

theorem supported_iff (f : RM W X Y) (S : Set (End W)) :
    f.Supported S ↔ ∀ i j n, Formal.coeff (f i j) n ∈ S := Iff.rfl

theorem diag_comm [CostLinear ℝ C] (a : End W) (ha : Tame a) (f : RM W X Y)
    (h : ∀ i j n, Commute a (Formal.coeff (f i j) n)) :
    diag Y a ha * f = f * diag X a ha := by
  ext i j
  rw [diag_mul_apply, mul_diag_apply]
  refine Formal.end_ext fun n => ?_
  rw [coeff_sconst_mul, coeff_mul_sconst]
  exact h i j n

end RM

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
