module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Tile
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-!
# Tile multiplication
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

variable {C : Sheet} [C.Tensor] [C.Rectangle]
variable {I J K I' J' K' T S : Tile C}
variable {a b c a' b' c' : C.Arr}

namespace Tile

instance : One (Tile C) := ⟨.all 1⟩

instance : Mul (Tile C) :=
  ⟨fun i j => ⟨i.X * j.X, i.hi * j.hi, i.lo * j.hi ⊔ i.hi * j.lo,
    sup_le (mul_le_mul' i.led le_rfl) (mul_le_mul' le_rfl j.led),
    Cut.mul_le_full i.bound j.bound⟩⟩

omit [C.Rectangle] in lemma one_X : (1 : Tile C).X = 1 := rfl
lemma one_hi : (1 : Tile C).hi = 1 := full_one
omit [C.Rectangle] in lemma one_lo : (1 : Tile C).lo = ⊥ := rfl

variable (I J)

lemma mul_X : (I*J).X = I.X * J.X := rfl
lemma mul_hi : (I*J).hi = I.hi * J.hi := rfl
lemma mul_lo : (I*J).lo = I.lo * J.hi ⊔ I.hi * J.lo := rfl

instance : Monoid (Tile C) where
  one_mul _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_one _ := by apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, one_X, one_hi, one_lo]
  mul_assoc _ _ _ := by
    apply Tile.ext <;> simp only [mul_X, mul_hi, mul_lo,
      Cut.sup_mul_cut, Cut.mul_sup_cut, mul_assoc, sup_assoc]

lemma all_mul (X Y : C.Ob) : all (X*Y) = all X * all Y := by
  apply Tile.ext <;> simp [mul_X, mul_hi, mul_lo, full_mul]

lemma swap_hi : (I.X.swap J.X).map (I*J).hi = (J*I).hi :=
  map_swap_mul I.bound J.bound

lemma swap_lo : (I.X.swap J.X).map (I*J).lo = (J*I).lo := by
  rw [mul_lo, mul_lo, map_sup, map_swap_mul I.low J.bound,
    map_swap_mul I.bound J.low, sup_comm]

end Tile

omit [C.Tensor] [C.Rectangle] in
lemma Leg.src_hi (ha : Leg T I a) : T.hi ≤ a.src.full :=
  ha.on.src ▸ T.bound

lemma Leg.mul (ha : Leg T I a) (hb : Leg S J b) :
    Leg (T*S) (I*J) (a*b) := by
  refine ⟨ha.on.mul hb.on, ?_⟩
  rw [Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi]
  exact mul_le_mul' ha.hi hb.hi

lemma Leg.mul_cover (ha : Leg T I a) (hb : Leg S J b)
    (ca : a.map T.hi = I.hi) (cb : b.map S.hi = J.hi) :
    (a*b).map (T*S).hi = (I*J).hi := by
  rw [Tile.mul_hi, Tile.mul_hi, map_mul_cut ha.src_hi hb.src_hi, ca, cb]

lemma Carries.swap (I J : Tile C) : Carries (I*J) (J*I) (I.X.swap J.X) :=
  ⟨⟨swap_on .., le_of_eq (I.swap_hi J)⟩, le_of_eq (I.swap_lo J)⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
