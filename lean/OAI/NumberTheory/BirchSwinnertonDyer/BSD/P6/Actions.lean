module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Properties


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] [Linear ℝ C] {W : C}

namespace RList

@[simp] lemma prod_eq {X Y : RList} (i k : X) (j l : Y) :
    @Eq (X * Y : RList) (i, j) (k, l) ↔ i = k ∧ j = l :=
  Prod.mk.injEq .. |>.to_iff

end RList

namespace RM

variable {X Y Z U V : RList}

/-! ### Transposition as additive involution -/

@[simp] lemma zero_t : (0 : RM W X Y).t = 0 := rfl
@[simp] lemma neg_t (f : RM W X Y) : (-f).t = -f.t := rfl
@[simp] lemma add_t (f g : RM W X Y) : (f + g).t = f.t + g.t := rfl
@[simp] lemma sub_t (f g : RM W X Y) : (f - g).t = f.t - g.t := rfl
@[simp] lemma t_t (f : RM W X Y) : f.t.t = f := rfl

lemma t_injective : Function.Injective (t : RM W X Y → RM W Y X) :=
  fun _ _ h => congrArg t h

@[simp] lemma sum_t {ι : Type*} (s : Finset ι) (f : ι → RM W X Y) :
    (∑ i ∈ s, f i).t = ∑ i ∈ s, (f i).t := by ext; simp

/-! ### Spectator actions are additive -/

@[simp] lemma zero_L (Z : RList) : (0 : RM W X Y).L Z = 0 := by
  classical
  ext; simp [L_apply]

lemma add_L (f g : RM W X Y) (Z : RList) :
    (f + g).L Z = f.L Z + g.L Z := by
  classical
  ext i j
  by_cases h : i.2 = j.2 <;> simp [L_apply, h]

/-- Spectator action as an additive map. -/
def LHom (Z : RList) : RM W X Y →+ RM W (X * Z) (Y * Z) where
  toFun f := f.L Z
  map_zero' := zero_L Z
  map_add' _ _ := add_L ..

@[simp] lemma neg_L (f : RM W X Y) (Z : RList) :
    (-f).L Z = -f.L Z :=
  map_neg (LHom Z) f

lemma sub_L (f g : RM W X Y) (Z : RList) :
    (f - g).L Z = f.L Z - g.L Z :=
  map_sub (LHom Z) f g

lemma sum_L {ι : Type*} (s : Finset ι) (f : ι → RM W X Y) (Z : RList) :
    (∑ i ∈ s, f i).L Z = ∑ i ∈ s, (f i).L Z :=
  map_sum (LHom Z) f s

@[simp] lemma zero_R (Z : RList) : (0 : RM W X Y).R Z = 0 := by
  classical
  ext; simp [R_apply]

lemma add_R (f g : RM W X Y) (Z : RList) :
    (f + g).R Z = f.R Z + g.R Z := by
  classical
  ext i j
  by_cases h : i.1 = j.1 <;> simp [R_apply, h]

/-- Spectator action as an additive map. -/
def RHom (Z : RList) : RM W X Y →+ RM W (Z * X) (Z * Y) where
  toFun f := f.R Z
  map_zero' := zero_R Z
  map_add' _ _ := add_R ..

@[simp] lemma neg_R (f : RM W X Y) (Z : RList) :
    (-f).R Z = -f.R Z :=
  map_neg (RHom Z) f

lemma sub_R (f g : RM W X Y) (Z : RList) :
    (f - g).R Z = f.R Z - g.R Z :=
  map_sub (RHom Z) f g

lemma sum_R {ι : Type*} (s : Finset ι) (f : ι → RM W X Y) (Z : RList) :
    (∑ i ∈ s, f i).R Z = ∑ i ∈ s, (f i).R Z :=
  map_sum (RHom Z) f s

@[simp] lemma zero_LUnit (Z : RList) : (0 : RM W 1 Y).LUnit Z = 0 := by
  classical
  ext; simp [LUnit_apply]

lemma add_LUnit (f g : RM W 1 Y) (Z : RList) :
    (f + g).LUnit Z = f.LUnit Z + g.LUnit Z := by
  classical
  ext i j
  by_cases h : i.2 = j <;> simp [LUnit_apply, h]

/-- Spectator action as an additive map. -/
def LUnitHom (Z : RList) : RM W 1 Y →+ RM W Z (Y * Z) where
  toFun f := f.LUnit Z
  map_zero' := zero_LUnit Z
  map_add' _ _ := add_LUnit ..

@[simp] lemma neg_LUnit (f : RM W 1 Y) (Z : RList) :
    (-f).LUnit Z = -f.LUnit Z :=
  map_neg (LUnitHom Z) f

lemma sub_LUnit (f g : RM W 1 Y) (Z : RList) :
    (f - g).LUnit Z = f.LUnit Z - g.LUnit Z :=
  map_sub (LUnitHom Z) f g

lemma sum_LUnit {ι : Type*} (s : Finset ι) (f : ι → RM W 1 Y) (Z : RList) :
    (∑ i ∈ s, f i).LUnit Z = ∑ i ∈ s, (f i).LUnit Z :=
  map_sum (LUnitHom Z) f s

variable [CostLinear ℝ C]

@[simp] lemma diag_t (X : RList) (a : End W) (ha : Tame a) :
    (diag X a ha).t = diag X a ha := by
  classical
  ext i j
  simp [diag_apply, eq_comm]

@[simp] lemma one_t : (1 : RM W X X).t = 1 := diag_t X 1 Tame.one

lemma Comm.mul_t {f : RM W Y Z} {g : RM W X Y} (h : f.Comm g) :
    (f * g).t = g.t * f.t := by
  ext i j
  simp only [t_apply, mul_apply]
  exact tsum_congr fun _ => h ..

/-! ### Multiplication and spectators -/

lemma mul_prod_apply (f : RM W (Y * Z) U) (g : RM W X (Y * Z))
    (i : U) (k : X) :
    (f * g) i k = ∑' j, ∑' l, f i (j, l) * g (j, l) k :=
  Summable.tsum_prod (f.summable g i k)

lemma mul_prod_apply' (f : RM W (Y * Z) U) (g : RM W X (Y * Z))
    (i : U) (k : X) :
    (f * g) i k = ∑' l, ∑' j, f i (j, l) * g (j, l) k := by
  rw [mul_prod_apply]
  exact (Summable.tsum_comm
    (f := fun j l => f i (j, l) * g (j, l) k) (f.summable g i k)).symm

attribute [-simp] End.mul_def End.one_def

lemma L_mul_apply (f : RM W Y Z) (g : RM W X (Y * U))
    (i : (Z * U : RList)) (k : X) :
    (f.L U * g) i k = ∑' j, f i.1 j * g (j, i.2) k := by
  classical
  simp [mul_prod_apply, L_apply, ite_mul]

lemma mul_L_apply (f : RM W (Y * U) Z) (g : RM W X Y)
    (i : Z) (k : (X * U : RList)) :
    (f * g.L U) i k = ∑' j, f i (j, k.2) * g j k.1 := by
  classical
  simp [mul_prod_apply, L_apply, mul_ite]

lemma R_mul_apply (f : RM W Y Z) (g : RM W X (U * Y))
    (i : (U * Z : RList)) (k : X) :
    (f.R U * g) i k = ∑' j, f i.2 j * g (i.1, j) k := by
  classical
  simp [mul_prod_apply', R_apply, ite_mul]

lemma mul_R_apply (f : RM W (U * Y) Z) (g : RM W X Y)
    (i : Z) (k : (U * X : RList)) :
    (f * g.R U) i k = ∑' j, f i (k.1, j) * g j k.2 := by
  classical
  simp [mul_prod_apply', R_apply, mul_ite]

lemma LUnit_mul_apply (f : RM W 1 X) (g : RM W Y Z)
    (i : (X * Z : RList)) (k : Y) :
    (f.LUnit Z * g) i k = f i.1 () * g i.2 k := by
  classical
  simp [mul_apply, LUnit_apply, ite_mul]

lemma mul_LUnit_apply (f : RM W (X * Y) Z) (g : RM W 1 X)
    (i : Z) (k : Y) :
    (f * g.LUnit Y) i k = ∑' j, f i (j, k) * g j () := by
  classical
  simp [mul_prod_apply, LUnit_apply, mul_ite]

lemma L_mul_R_apply (f : RM W X Y) (g : RM W Z U)
    (i : (Y * U : RList)) (k : (X * Z : RList)) :
    (f.L U * g.R X) i k = f i.1 k.1 * g i.2 k.2 := by
  classical
  simp [L_mul_apply, R_apply, mul_ite]

lemma R_mul_L_apply (g : RM W Z U) (f : RM W X Y)
    (i : (Y * U : RList)) (k : (X * Z : RList)) :
    (g.R Y * f.L Z) i k = g i.2 k.2 * f i.1 k.1 := by
  classical
  simp [R_mul_apply, L_apply, mul_ite]

lemma R_mul_LUnit_apply (g : RM W Y Z) (f : RM W 1 X)
    (i : (X * Z : RList)) (k : Y) :
    (g.R X * f.LUnit Y) i k = g i.2 k * f i.1 () := by
  classical
  simp [R_mul_apply, LUnit_apply, mul_ite]

lemma Comm.exchange {f : RM W X Y} {g : RM W Z U} (h : f.Comm g) :
    f.L U * g.R X = g.R Y * f.L Z := by
  ext
  rw [L_mul_R_apply, R_mul_L_apply]
  exact h ..

lemma Comm.exchangeUnit {f : RM W 1 X} {g : RM W Y Z} (h : f.Comm g) :
    f.LUnit Z * g = g.R X * f.LUnit Y := by
  ext
  rw [LUnit_mul_apply, R_mul_LUnit_apply]
  exact h ..

lemma mul_L (f : RM W Y Z) (g : RM W X Y) (U : RList) :
    (f * g).L U = f.L U * g.L U := by
  classical
  ext i k
  rw [L_mul_apply]
  by_cases h : i.2 = k.2 <;> simp [L_apply, h, mul_apply]

lemma mul_R (f : RM W Y Z) (g : RM W X Y) (U : RList) :
    (f * g).R U = f.R U * g.R U := by
  classical
  ext i k
  rw [R_mul_apply]
  by_cases h : i.1 = k.1 <;> simp [R_apply, h, mul_apply]

lemma mul_LUnit (f : RM W Y Z) (g : RM W 1 Y) (U : RList) :
    (f * g).LUnit U = f.L U * g.LUnit U := by
  classical
  ext i k
  rw [L_mul_apply]
  by_cases h : i.2 = k <;> simp [LUnit_apply, h, mul_apply]

lemma diag_L (X : RList) (a : End W) (ha : Tame a) (Y : RList) :
    (diag X a ha).L Y = diag (X * Y) a ha := by
  classical
  apply RM.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  by_cases h : j = l <;> simp [L_apply, diag_apply, h]

lemma diag_R (Y : RList) (a : End W) (ha : Tame a) (X : RList) :
    (diag Y a ha).R X = diag (X * Y) a ha := by
  classical
  apply RM.ext
  rintro ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = k <;> simp [R_apply, diag_apply, h]

@[simp] lemma one_L (Y : RList) : (1 : RM W X X).L Y = 1 :=
  diag_L X 1 Tame.one Y

@[simp] lemma one_R (X : RList) : (1 : RM W Y Y).R X = 1 :=
  diag_R Y 1 Tame.one X

omit [CostLinear ℝ C] in
lemma L_t (f : RM W X Y) (Z : RList) : (f.L Z).t = f.t.L Z := by
  classical
  ext; simp [L_apply, eq_comm]

omit [CostLinear ℝ C] in
lemma R_t (f : RM W X Y) (Z : RList) : (f.R Z).t = f.t.R Z := by
  classical
  ext; simp [R_apply, eq_comm]

end RM
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
