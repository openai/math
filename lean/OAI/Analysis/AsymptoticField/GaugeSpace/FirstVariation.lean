module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.LinearAlgebra.Matrix.Notation
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# First variations in ultrametric rings

`Tgt A` is the ring of dual numbers with **max** norm, for ultrametric `A`.
It is used in Paper III, Section RF, so that all the RD algebraic identities
*and* estimates apply also to the linearization, including through changes
of variables.

The `Stereo` notation lets us access both components (`base`, `var`) at once
for vectors, matrices and records over `Tgt A`. Its constructor `both`
typically requires expected type to be known; for scalar values there is
also `bothS`.
-/

namespace OAI.Analysis.AsymptoticField

@[expose] public section

namespace GaugeSpace.FirstVariation

/-- Congruent to `DualNumber A`; separate type for a separate norm. -/
def Tgt (A : Type) := A × A

instance {A} [AddCommGroup A] : AddCommGroup (Tgt A) :=
  inferInstanceAs (AddCommGroup (A × A))

instance {A} [CommRing A] : CommRing (Tgt A) :=
  inferInstanceAs (CommRing (DualNumber A))

instance {A} [CommRing A] [Algebra ℚ A] : Algebra ℚ (Tgt A) :=
  inferInstanceAs (Algebra ℚ (DualNumber A))

class Stereo (Y : Type) (X : outParam Type)
    [AddCommGroup Y] [AddCommGroup X] where
  base : Y → X
  var : Y → X
  both : X → X → Y
  base_add (a b) : base (a + b) = base a + base b
  var_add (a b) : var (a + b) = var a + var b
  base_both (a b) : base (both a b) = a
  var_both (a b) : var (both a b) = b
  both_self (x) : both (base x) (var x) = x

export Stereo (base var both base_add var_add base_both var_both both_self)
attribute [simp] base_add var_add base_both var_both both_self

instance stereoTgt {A} [AddCommGroup A] : Stereo (Tgt A) A where
  base := Prod.fst
  var := Prod.snd
  both := Prod.mk
  base_add _ _ := rfl
  var_add _ _ := rfl
  base_both _ _ := rfl
  var_both _ _ := rfl
  both_self _ := rfl

/-- `both` for a scalar. -/
abbrev bothS {A} [AddCommGroup A] : A → A → Tgt A := both

section Add

variable {Y X : Type} [AddCommGroup Y] [AddCommGroup X] [Stereo Y X]

theorem stereo_ext {a b : Y} (h : base a = base b) (k : var a = var b) : a = b := by
  rw [← both_self a, h, k, both_self]

@[simp] theorem base_zero : base (0 : Y) = 0 := by
  simpa using base_add (0 : Y) 0

@[simp] theorem var_zero : var (0 : Y) = 0 := by
  simpa using var_add (0 : Y) 0

def baseAddHom : Y →+ X := ⟨⟨base, base_zero⟩, base_add⟩

def varAddHom : Y →+ X := ⟨⟨var, var_zero⟩, var_add⟩

@[simp] theorem base_neg (x : Y) : base (-x) = -base x := map_neg baseAddHom x
@[simp] theorem var_neg (x : Y) : var (-x) = -var x := map_neg varAddHom x
@[simp] theorem base_sub (x y : Y) : base (x - y) = base x - base y := map_sub baseAddHom x y
@[simp] theorem var_sub (x y : Y) : var (x - y) = var x - var y := map_sub varAddHom x y

@[simp] theorem base_sum {ι : Type} (s : Finset ι) (f : ι → Y) :
    base (∑ i ∈ s, f i) = ∑ i ∈ s, base (f i) :=
  map_sum baseAddHom f s

@[simp] theorem var_sum {ι : Type} (s : Finset ι) (f : ι → Y) :
    var (∑ i ∈ s, f i) = ∑ i ∈ s, var (f i) :=
  map_sum varAddHom f s

@[simp] theorem both_zero : (both 0 0 : Y) = 0 := stereo_ext (by simp) (by simp)

@[simp] theorem base_rat_smul [Module ℚ Y] [Module ℚ X] (q : ℚ) (x : Y) :
    base (q • x) = q • base x :=
  map_rat_smul baseAddHom q x

@[simp] theorem var_rat_smul [Module ℚ Y] [Module ℚ X] (q : ℚ) (x : Y) :
    var (q • x) = q • var x :=
  map_rat_smul varAddHom q x

section Pi
variable {ι : Type}

instance stereoPi : Stereo (ι → Y) (ι → X) where
  base y i := base (y i)
  var y i := var (y i)
  both x y i := both (x i) (y i)
  base_add _ _ := funext fun _ => base_add _ _
  var_add _ _ := funext fun _ => var_add _ _
  base_both _ _ := funext fun _ => base_both _ _
  var_both _ _ := funext fun _ => var_both _ _
  both_self _ := funext fun _ => both_self _

@[simp] theorem base_apply (x : ι → Y) (i : ι) : base x i = base (x i) := rfl
@[simp] theorem var_apply (x : ι → Y) (i : ι) : var x i = var (x i) := rfl
@[simp] theorem both_apply (x y : ι → X) (i : ι) :
    (both x y : ι → Y) i = both (x i) (y i) := rfl

end Pi

section Matrix
variable {m n : Type}

instance stereoMatrix : Stereo (Matrix m n Y) (Matrix m n X) :=
  inferInstanceAs (Stereo (m → n → Y) (m → n → X))

open Matrix

@[simp] theorem base_matrix (x : Matrix m n Y) (i j) : base x i j = base (x i j) := rfl
@[simp] theorem var_matrix (x : Matrix m n Y) (i j) : var x i j = var (x i j) := rfl
@[simp] theorem both_matrix (x y : Matrix m n X) (i j) :
    (both x y : Matrix m n Y) i j = both (x i j) (y i j) := rfl

@[simp] theorem base_transpose (x : Matrix m n Y) : base xᵀ = (base x)ᵀ := rfl
@[simp] theorem var_transpose (x : Matrix m n Y) : var xᵀ = (var x)ᵀ := rfl

end Matrix

section Prod
variable {Y' X' : Type} [AddCommGroup Y'] [AddCommGroup X'] [Stereo Y' X']

instance stereoProd : Stereo (Y × Y') (X × X') where
  base x := (base x.1, base x.2)
  var x := (var x.1, var x.2)
  both x y := (both x.1 y.1, both x.2 y.2)
  base_add _ _ := Prod.ext (base_add ..) (base_add ..)
  var_add _ _ := Prod.ext (var_add ..) (var_add ..)
  base_both _ _ := Prod.ext (base_both ..) (base_both ..)
  var_both _ _ := Prod.ext (var_both ..) (var_both ..)
  both_self _ := Prod.ext (both_self _) (both_self _)

@[simp] theorem base_pair (x : Y) (y : Y') : base (x, y) = (base x, base y) := rfl
@[simp] theorem var_pair (x : Y) (y : Y') : var (x, y) = (var x, var y) := rfl

@[simp] theorem base_fst (x : Y × Y') : base x.1 = (base x).1 := rfl
@[simp] theorem var_fst (x : Y × Y') : var x.1 = (var x).1 := rfl
@[simp] theorem base_snd (x : Y × Y') : base x.2 = (base x).2 := rfl
@[simp] theorem var_snd (x : Y × Y') : var x.2 = (var x).2 := rfl
@[simp] theorem both_fst (x y : X × X') :
    (both x y : Y × Y').1 = both x.1 y.1 := rfl
@[simp] theorem both_snd (x y : X × X') :
    (both x y : Y × Y').2 = both x.2 y.2 := rfl

end Prod
end Add

section Ring

variable {A : Type} [CommRing A]

@[simp] theorem base_one : base (1 : Tgt A) = 1 := rfl
@[simp] theorem var_one : var (1 : Tgt A) = 0 := rfl
@[simp] theorem base_mul (a b : Tgt A) : base (a * b) = base a * base b := rfl
@[simp] theorem var_mul (a b : Tgt A) :
    var (a * b) = var a * base b + base a * var b := by
  rw [add_comm]
  rfl

def baseHom : Tgt A →+* A where
  toFun := base
  map_one' := base_one
  map_zero' := base_zero
  map_add' := base_add
  map_mul' := base_mul

@[simp] theorem baseHom_apply (x : Tgt A) : baseHom x = base x := rfl

open Matrix
variable {m n k : Type} [Fintype n]

theorem base_dot (u v : n → Tgt A) :
    base (u ⬝ᵥ v) = base u ⬝ᵥ base v := by simp [dotProduct]

theorem var_dot (u v : n → Tgt A) :
    var (u ⬝ᵥ v) = var u ⬝ᵥ base v + base u ⬝ᵥ var v := by
  simp [dotProduct, Finset.sum_add_distrib]

@[simp] theorem base_matOne [DecidableEq m] :
    base (1 : Matrix m m (Tgt A)) = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite base]

@[simp] theorem var_matOne [DecidableEq m] :
    var (1 : Matrix m m (Tgt A)) = 0 := by
  ext i j
  simp [Matrix.one_apply, apply_ite var]

@[simp] theorem base_matMul (x : Matrix m n (Tgt A)) (y : Matrix n k (Tgt A)) :
    base (x * y) = base x * base y :=
  Matrix.ext fun _ _ => base_dot ..

@[simp] theorem var_matMul (x : Matrix m n (Tgt A)) (y : Matrix n k (Tgt A)) :
    var (x * y) = var x * base y + base x * var y :=
  Matrix.ext fun _ _ => var_dot ..

@[simp] theorem base_mulVec (x : Matrix m n (Tgt A)) (y : n → Tgt A) :
    base (x *ᵥ y) = base x *ᵥ base y :=
  funext fun _ => base_dot ..

@[simp] theorem var_mulVec (x : Matrix m n (Tgt A)) (y : n → Tgt A) :
    var (x *ᵥ y) = var x *ᵥ base y + base x *ᵥ var y :=
  funext fun _ => var_dot ..

omit [Fintype n]

@[simp] theorem base_vecMulVec (x : m → Tgt A) (y : n → Tgt A) :
    base (vecMulVec x y) = vecMulVec (base x) (base y) := by
  ext
  simp [vecMulVec]

@[simp] theorem var_vecMulVec (x : m → Tgt A) (y : n → Tgt A) :
    var (vecMulVec x y) = vecMulVec (var x) (base y) + vecMulVec (base x) (var y) := by
  ext
  simp [vecMulVec]

end Ring

noncomputable section

section Norm

variable {A : Type} [NormedCommRing A]

instance : NormedAddCommGroup (Tgt A) :=
  inferInstanceAs (NormedAddCommGroup (A × A))

theorem norm_tgt (x : Tgt A) : ‖x‖ = max ‖base x‖ ‖var x‖ := rfl
theorem norm_base_le (x : Tgt A) : ‖base x‖ ≤ ‖x‖ := le_max_left ..
theorem norm_var_le (x : Tgt A) : ‖var x‖ ≤ ‖x‖ := le_max_right ..

theorem continuous_base : Continuous (base : Tgt A → A) :=
  continuous_fst (X := A) (Y := A)
theorem continuous_var : Continuous (var : Tgt A → A) :=
  continuous_snd (X := A) (Y := A)

instance [CompleteSpace A] : CompleteSpace (Tgt A) :=
  inferInstanceAs (CompleteSpace (A × A))

variable [IsUltrametricDist A]

instance : IsUltrametricDist (Tgt A) :=
  inferInstanceAs (IsUltrametricDist (A × A))

instance : NormedCommRing (Tgt A) where
  __ : CommRing (Tgt A) := inferInstance
  __ : NormedAddCommGroup (Tgt A) := inferInstance
  norm_mul_le a b := by
    rw [norm_tgt, base_mul, var_mul]
    refine max_le ?_ ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_))
    all_goals
      refine (norm_mul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _)) <;>
        first | apply norm_base_le | apply norm_var_le

end Norm

end
end GaugeSpace.FirstVariation

end

end OAI.Analysis.AsymptoticField
