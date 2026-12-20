module
public import Mathlib.Algebra.Ring.Subring.Basic
public import OAI.NumberTheory.BSD.RADCOM.MRP.Bit
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom

/-!
# Array algebra

`Table P` is the ring of arrays of endomorphisms on a pack. `block` is the
2×2 constructor, identifying arrays on doubled pack with matrices.
We also have left and right local actions by ring maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR
open Pack

universe u
variable {C : Sheet} [C.Tensor] {I : Type u}

/-- Arrays of endomorphisms. -/
def Table (P : Pack C I) := ∀ i j, (P.obj i j).End

namespace Table
variable {P : Pack C I}

instance : Ring (Table P) := inferInstanceAs (Ring (∀ i j, (P.obj i j).End))

def eval (i j : I) : Table P →+* (P.obj i j).End where
  toFun x := x i j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def arr (x : Table P) (i j : I) : C.Arr := (eval i j x).arr

def mk (f : I → I → C.Arr) (h : ∀ i j, f i j :ₒ P.obj i j ⟶ P.obj i j) : Table P :=
  fun i j => ⟨f i j, h i j⟩

@[simp] theorem arr_mk (f : I → I → C.Arr) (h) :
    (mk (P := P) f h).arr = f := rfl

@[ext] theorem ext {x y : Table P} (h : ∀ i j, x.arr i j = y.arr i j) : x = y := by
  funext i j
  exact Hom.ext (h i j)

variable (a b c d x y : Table P) (i j : I)

theorem on : x.arr i j :ₒ P.obj i j ⟶ P.obj i j :=
  (eval i j x).on

@[simp, wt] theorem src_arr : (x.arr i j).src = P.obj i j := (x.on ..).src
@[simp, wt] theorem tgt_arr : (x.arr i j).tgt = P.obj i j := (x.on ..).tgt

@[simp] theorem arr_zero :
    (0 : Table P).arr i j = (P.obj i j).zero (P.obj i j) := rfl

@[simp] theorem arr_one :
    (1 : Table P).arr i j = (P.obj i j).id := rfl

@[simp] theorem arr_add : (x+y).arr i j = x.arr i j + y.arr i j := rfl
@[simp] theorem arr_neg : (-x).arr i j = -x.arr i j := rfl
@[simp] theorem arr_sub : (x-y).arr i j = x.arr i j - y.arr i j := rfl
@[simp] theorem arr_mul : (x*y).arr i j = x.arr i j ⊚ y.arr i j := rfl

def rise (Q : Pack C I) : Table P →+* Table (P*Q) where
  toFun x := mk (P.ampArr Q x.arr) (by intro _ _; wt)
  map_zero' := ext (fun _ _ => grow_zero ..)
  map_one' := ext (fun _ _ => grow_id ..)
  map_add' x y := ext (fun i j =>
    grow_add P P Q i j (show (x.arr i j).Par (y.arr i j) by wt))
  map_mul' _ _ := ext (fun _ _ => grow_comp Q (on ..) (on ..))

theorem arr_rise (Q : Pack C I) (x : Table P) (i j : I) :
    (rise Q x).arr i j = P.grow P Q i j (x.arr i j) := rfl

theorem rise_rise (Q R : Pack C I) (x : Table P) :
    (rise R (rise Q x)).arr = (rise (Q*R) x).arr :=
  ampArr_ampArr P Q R x.on

theorem rise_one : (rise 1 x).arr = x.arr := ampArr_one P x.on

def block : Table (P*bit) :=
  mk (fun i j => (P.fork i j).mat (P.fork i j)
      (a.arr i j) (b.arr i j) (c.arr i j) (d.arr i j))
    (by intro i j; wt)

theorem arr_block :
    (block a b c d).arr i j =
      (P.fork i j).mat (P.fork i j) (a.arr i j) (b.arr i j) (c.arr i j) (d.arr i j) := rfl

@[simp] theorem block_zero : block (P := P) 0 0 0 0 = 0 :=
  ext (fun i j => (P.fork i j).mat_zero (P.fork i j))

@[simp] theorem block_one : block (P := P) 1 0 0 1 = 1 :=
  ext (fun i j => (P.fork i j).diag_id)

@[simp] theorem neg_block : -block a b c d = block (-a) (-b) (-c) (-d) := by
  ext i j : 1
  exact Fork.neg_mat ..

variable (e f g h : Table P)

@[simp] theorem block_add_block :
    block a b c d + block e f g h = block (a+e) (b+f) (c+g) (d+h) := by
  ext i j : 1
  rwₒ [arr_add, arr_block, arr_block, Fork.mat_add]
  rfl

@[simp] theorem block_sub_block :
    block a b c d - block e f g h = block (a-e) (b-f) (c-g) (d-h) := by
  simp only [sub_eq_add_neg, neg_block, block_add_block]

@[simp] theorem block_mul_block :
    block a b c d * block e f g h =
      block (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) := by
  ext i j : 1
  rwₒ [arr_mul, arr_block, arr_block, Fork.mat_comp]
  rfl

theorem rise_bit : rise bit x = block x 0 0 x := by
  ext i j : 1
  rwₒ [arr_rise, grow_bit]
  rfl

theorem rise_block_pass (Q : Pack C I) (i j : I) :
    (block (rise Q a) (rise Q b) (rise Q c) (rise Q d)).arr i j ⊚ P.pass Q i j =
      P.pass Q i j ⊚ (rise Q (block a b c d)).arr i j := by
  rw [arr_block, arr_rise, arr_rise, arr_rise, arr_rise, arr_rise, arr_block]
  exact pass_mat P Q i j (by wt)

variable (P)

/-- Left and right site rings, with their actions. -/
abbrev L := ∀ i, (P.l i).End
abbrev R := ∀ j, (P.r j).End

attribute [local wt] Hom.src_arr Hom.tgt_arr

def left : L P →+* Table P where
  toFun u := mk (fun i j => (u i).arr * (P.r j).id) (by intro _ _; wt)
  map_zero' := by
    ext i j : 1
    change ((P.l i).zero _) * _ = (P.obj i j).zero _
    rw [zero_mul_arr, src_id, tgt_id]
    rfl
  map_one' := ext (fun i j => (id_mul (P.l i) (P.r j)).symm)
  map_add' u v := ext (fun i _ => add_mul_arr ((u i).par (v i)) _)
  map_mul' u v := ext (fun i _ =>
    comp_mul_id (show (v i).arr.tgt = (u i).arr.src by wt) _)

def right : R P →+* Table P where
  toFun v := mk (fun i j => (P.l i).id * (v j).arr) (by intro _ _; wt)
  map_zero' := by
    ext i j : 1
    change _ * ((P.r j).zero _) = (P.obj i j).zero _
    rw [mul_zero_arr, src_id, tgt_id]
    rfl
  map_one' := ext (fun i j => (id_mul (P.l i) (P.r j)).symm)
  map_add' u v := ext (fun _ j => mul_add_arr _ ((u j).par (v j)))
  map_mul' u v := ext (fun _ j =>
    id_mul_comp _ (show (v j).arr.tgt = (u j).arr.src by wt))

theorem arr_left (u : L P) (i j : I) :
    (left P u).arr i j = (u i).arr * (P.r j).id := rfl

theorem arr_right (v : R P) (i j : I) :
    (right P v).arr i j = (P.l i).id * (v j).arr := rfl

theorem arr_local (u : L P) (v : R P) (i j : I) :
    (left P u * right P v).arr i j = (u i).arr * (v j).arr := by
  rwₒ [arr_mul, arr_left, arr_right, ← comp_mul_comp, comp_id, id_comp]

theorem commute_local (u : L P) (v : R P) : Commute (left P u) (right P v) := by
  show _ * _ = _
  ext i j : 1
  rwₒ [arr_local, arr_mul, arr_left, arr_right, ← comp_mul_comp, comp_id, id_comp]

/-- Two-by-two matrix at the left sites. -/
def localBlock (u v w z : L P) : L (P*bit) := fun i =>
  let s := (P.l i).twice
  ⟨s.mat s (u i).arr (v i).arr (w i).arr (z i).arr, by unfold s; wt⟩

theorem left_localBlock (u v w z : L P) :
    left (P*bit) (localBlock P u v w z) =
      block (left P u) (left P v) (left P w) (left P z) := by
  ext i j : 1
  rw [arr_left, r_mul, r_bit, mul_one, arr_block, fork_eq]
  exact Fork.mat_mul (by wt) (by wt)

variable {P x y a b c d}

/-- A left-local array. -/
def IsLeft (x : Table P) : Prop := x ∈ (left P).range

@[simp] theorem isLeft_left (u : L P) : (left P u).IsLeft := ⟨_, rfl⟩

namespace IsLeft

@[simp] theorem zero : (0 : Table P).IsLeft := (left P).range.zero_mem
@[simp] theorem one : (1 : Table P).IsLeft := (left P).range.one_mem

theorem add (hx : x.IsLeft) (hy : y.IsLeft) : (x+y).IsLeft :=
  (left P).range.add_mem hx hy

theorem neg (hx : x.IsLeft) : (-x).IsLeft := (left P).range.neg_mem hx

@[simp] theorem neg_iff : (-x).IsLeft ↔ x.IsLeft := by
  exact ⟨fun h => by simpa only [neg_neg] using h.neg, neg⟩

theorem mul (hx : x.IsLeft) (hy : y.IsLeft) : (x*y).IsLeft :=
  (left P).range.mul_mem hx hy

theorem block (ha : a.IsLeft) (hb : b.IsLeft) (hc : c.IsLeft) (hd : d.IsLeft) :
    (block a b c d).IsLeft := by
  rcases ha with ⟨_,rfl⟩
  rcases hb with ⟨_,rfl⟩
  rcases hc with ⟨_,rfl⟩
  rcases hd with ⟨_,rfl⟩
  exact ⟨_, left_localBlock ..⟩

end IsLeft
end Table
end OAI.NumberTheory.BSD.RADCOM.MRP
