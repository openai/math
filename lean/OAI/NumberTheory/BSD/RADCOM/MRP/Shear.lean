module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Fee
public import OAI.NumberTheory.BSD.RADCOM.MRP.Table

/-!
# Shear cost

We extend the fee by zero on dead packs, convenient to prove universal
inequalities. The shear cost of an endomorphism array is the fee of its
upper unitriangular shear, on the doubled pack.

Here we prove the basic shear calculus including multiplication,
block bounds and comparison on involutions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Pack

universe u
variable {C : Sheet} [C.Tensor] {I : Type u} {P : Pack C I}

namespace Table

def shear (x : Table P) : Table (P*bit) := block 1 x 0 1

/-- Exchange the two coordinates. -/
def flop (P : Pack C I) : Table (P*bit) := block 0 1 1 0

def Auto (x : Table P) : Prop := P.Auto x.arr

variable {x y : Table P}

theorem Auto.iso (hx : x.Auto) (i j : I) : (x.arr i j).Iso :=
  Pack.Auto.iso hx i j

theorem auto_one : (1 : Table P).Auto := ⟨on _, fun _ _ => iso_id _⟩

theorem Auto.mul (hx : x.Auto) (hy : y.Auto) : (x*y).Auto :=
  ⟨on _, fun i j => ((hx.iso i j).comp (hy.iso i j) (by wt) : _)⟩

theorem Auto.rise (hx : x.Auto) (Q : Pack C I) : (rise Q x).Auto :=
  ⟨on _, fun i j => grow_iso Q (x.on i j) (hx.iso i j)⟩

theorem auto_of_inverse (y : Table P) (h : x*y = 1) (k : y*x = 1) : x.Auto := by
  refine ⟨x.on, fun i j => ⟨?_,?_⟩⟩
  · apply mono_of_left_inv (g := y.arr i j)
    rw [← arr_mul, k, arr_one, src_arr]
  · apply epi_of_right_inv (g := y.arr i j)
    rw [← arr_mul, h, arr_one, tgt_arr]

theorem auto_of_sq (h : x*x = 1) : x.Auto := auto_of_inverse x h h

theorem Auto.diag (hx : x.Auto) (hy : y.Auto) : (block x 0 0 y).Auto := by
  refine ⟨on _, fun i j => ?_⟩
  change ((P.fork i j).diag (P.fork i j) (x.arr i j) (y.arr i j)).Iso
  exact Fork.iso_diag (by wt) (by wt) (hx.iso i j) (hy.iso i j)

theorem shear_add (x y : Table P) : shear (x+y) = shear x * shear y := by
  simp [shear, add_comm]

@[simp] theorem shear_zero : shear (P := P) 0 = 1 := block_one

theorem auto_shear (x : Table P) : (shear x).Auto :=
  auto_of_inverse (shear (-x)) (by rw [← shear_add, add_neg_cancel, shear_zero])
    (by rw [← shear_add, neg_add_cancel, shear_zero])

theorem IsLeft.shear (hx : x.IsLeft) : (shear x).IsLeft :=
  .block .one hx .zero .one

theorem auto_flop : (flop P).Auto := auto_of_sq (by simp [flop])
theorem isLeft_flop : (flop P).IsLeft := .block .zero .one .one .zero

theorem auto_left_iso [C.Length] [C.Ranked] [C.Rectangle] [C.ProductLength]
    (hp : P.Live) {u : L P} (h : (left P u).Auto) (i : I) : (u i).arr.Iso := by
  have e := (h.iso i i).mono.len_eq
  rw [src_arr, obj_eq, rk_mul, arr_left, Arr.len_mul, len_id] at e
  have k := mul_right_cancel₀ (hp.r i).ne' e
  exact ⟨mono_of_le (by rw [Hom.src_arr,k]), epi_of_le (by rw [Hom.tgt_arr,k])⟩

end Table
open Table

variable [C.Length]

theorem Pack.live_mul_iff [C.Rectangle] [C.ProductLength] (Q : Pack C I) :
    (P*Q).Live ↔ P.Live ∧ Q.Live := by
  refine ⟨fun h => ?_, fun k => k.1.mul k.2⟩
  have split {X Y : C.Ob} (h : 0 < (X*Y).rk) : 0 < X.rk ∧ 0 < Y.rk := by
    rw [rk_mul] at h
    exact ⟨pos_of_mul_pos_left h Y.rk_nonneg, pos_of_mul_pos_right h X.rk_nonneg⟩
  exact ⟨⟨fun i => (split (h.l i)).1, fun i => (split (h.r i)).1⟩,
         ⟨fun i => (split (h.l i)).2, fun i => (split (h.r i)).2⟩⟩

variable [Fintype I] {b : ℝ} (F : Fee C I b)
namespace Fee
open scoped Classical

/-- Fee on arrays, extended by zero on dead packs. Still unconstrained
on non-automorphisms of a live pack. -/
def d (x : Table P) : ℝ := if P.Live then F.val P x.arr else 0

def s (x : Table P) : ℝ := F.d (shear x)

variable {x y : Table P}

theorem d_live (hp : P.Live) (x : Table P) : F.d x = F.val P x.arr := ite_eq_left hp
theorem d_dead (hp : ¬ P.Live) (x : Table P) : F.d x = 0 := ite_eq_right hp

theorem d_nonneg (hx : x.Auto) : 0 ≤ F.d x := by
  unfold d
  split
  · exact F.nonneg ‹_› hx
  · exact le_rfl

theorem s_nonneg (x : Table P) : 0 ≤ F.s x := F.d_nonneg (auto_shear x)

theorem d_mul (hx : x.Auto) (hy : y.Auto) : F.d (x*y) ≤ F.d x + F.d y := by
  unfold d
  split
  · exact F.triangle ‹_› hx hy
  · simp

theorem s_add (x y : Table P) : F.s (x+y) ≤ F.s x + F.s y := by
  unfold s
  rw [shear_add]
  exact F.d_mul (auto_shear _) (auto_shear _)

variable [C.Rectangle] [C.ProductLength]

theorem s_dead (hp : ¬ P.Live) (x : Table P) : F.s x = 0 :=
  F.d_dead (fun k => hp ((live_mul_iff _).mp k).1) _

theorem d_rise (hx : x.Auto) {Q : Pack C I} (hq : Q.Live) :
    F.d (rise Q x) = F.d x := by
  by_cases hp : P.Live
  · rw [F.d_live (hp.mul hq), F.d_live hp]
    exact F.amplify hp hq hx (hx.rise Q)
      (fun i j => grow_link Q (x.on i j))
  · rw [F.d_dead hp]
    exact F.d_dead (fun k => hp ((live_mul_iff _).mp k).1) _

theorem s_rise {Q : Pack C I} (hq : Q.Live) (x : Table P) :
    F.s (rise Q x) = F.s x := by
  by_cases hp : P.Live
  · unfold s
    rw [← F.d_rise (auto_shear x) hq,
      F.d_live ((hp.mul hq).mul live_bit), F.d_live ((hp.mul live_bit).mul hq)]
    apply F.transport (P.passL Q) (P.passR Q) ((hp.mul live_bit).mul hq)
      ((hp.mul hq).mul live_bit) ((auto_shear x).rise Q) (auto_shear _)
      (by intro; wt) (by intro; wt) (by intro; wt) (by intro; wt)
    intro i j
    simpa only [map_one, map_zero, shear, pass] using rise_block_pass 1 x 0 1 Q i j
  · rw [F.s_dead hp]
    exact F.s_dead (fun k => hp ((live_mul_iff _).mp k).1) _

@[simp] theorem s_diag (x : Table P) :
    F.s (block x 0 0 x) = F.s x := by rw [← rise_bit, F.s_rise live_bit]

variable [C.Ranked]

theorem d_left (hx : x.Auto) (l : x.IsLeft) : F.d x = 0 := by
  rcases l with ⟨u,rfl⟩
  unfold d
  split
  · rename_i hp
    exact F.left hp (fun i => (u i).on) (auto_left_iso hp hx)
  · rfl

theorem d_change (hx : x.Auto) (hy : y.Auto)
    {z : Table P} (hz : z.Auto) (l : z.IsLeft) (h : y*z = z*x) :
    F.d y = F.d x := by
  rcases l with ⟨u,rfl⟩
  unfold d
  split
  · rename_i hp
    apply F.transport (fun i => (u i).arr) (fun j => (P.r j).id) hp hp hx hy
      (fun i => (u i).on) (auto_left_iso hp hz) (by intro; wt) (by intro; wt)
    intro i j
    rw [← arr_left P, ← arr_mul, ← arr_mul, h]
  · rfl

theorem s_left (l : x.IsLeft) : F.s x = 0 :=
  F.d_left (auto_shear x) l.shear

@[simp] theorem s_zero : F.s (0 : Table P) = 0 := F.s_left .zero
@[simp] theorem s_one : F.s (1 : Table P) = 0 := F.s_left .one

theorem s_left_mul (hx : x.Auto) (l : x.IsLeft) (y : Table P) :
    F.s (x*y) = F.s y := by
  apply F.d_change (auto_shear _) (auto_shear _) (hx.diag auto_one)
    (.block l .zero .zero .one)
  simp [shear]

theorem s_mul_left (x : Table P) (hy : y.Auto) (l : y.IsLeft) :
    F.s (x*y) = F.s x := by
  symm
  apply F.d_change (auto_shear _) (auto_shear _) (auto_one.diag hy)
    (.block .one .zero .zero l)
  simp [shear]

@[simp] theorem s_neg (x : Table P) : F.s (-x) = F.s x := by
  rw [← neg_one_mul x]
  exact F.s_left_mul (auto_of_sq (by simp)) (.neg .one) x

theorem s_sub (x y : Table P) : F.s (x-y) ≤ F.s x + F.s y := by
  simpa only [sub_eq_add_neg, s_neg] using F.s_add x (-y)

theorem s_entry (x : Table P) : F.s (block 0 x 0 0) ≤ 2 * F.s x := by
  let z := block x 0 0 x
  have h : block 0 x 0 0 = shear 1 * z - z := by simp [z, shear]
  rw [h]
  apply (F.s_sub ..).trans
  rw [F.s_left_mul (auto_shear _) (.shear .one), s_diag, two_mul]

theorem s_row_exchange (a b c d : Table P) :
    F.s (block a b c d) = F.s (block c d a b) := by
  rw [← F.s_left_mul auto_flop isLeft_flop (block a b c d)]
  simp [flop]

theorem s_col_exchange (a b c d : Table P) :
    F.s (block a b c d) = F.s (block b a d c) := by
  rw [← F.s_mul_left (block a b c d) auto_flop isLeft_flop]
  simp [flop]

theorem s_entry00 (x : Table P) : F.s (block x 0 0 0) ≤ 2 * F.s x := by
  rw [s_col_exchange]; exact F.s_entry x
theorem s_entry10 (x : Table P) : F.s (block 0 0 x 0) ≤ 2 * F.s x := by
  rw [s_row_exchange]; exact F.s_entry00 x
theorem s_entry11 (x : Table P) : F.s (block 0 0 0 x) ≤ 2 * F.s x := by
  rw [s_row_exchange]; exact F.s_entry x

theorem s_block (a b c d : Table P) :
    F.s (block a b c d) ≤ 2 * (F.s a + F.s b + F.s c + F.s d) := by
  rw [show block a b c d =
    block a 0 0 0 + block 0 b 0 0 + block 0 0 c 0 + block 0 0 0 d by simp,
    mul_add, mul_add, mul_add]
  exact (F.s_add ..).trans (add_le_add ((F.s_add ..).trans
    (add_le_add ((F.s_add ..).trans (add_le_add (F.s_entry00 a) (F.s_entry b)))
      (F.s_entry10 c))) (F.s_entry11 d))

theorem s_entry_lower (x : Table P) : F.s x ≤ 2 * F.s (block 0 x 0 0) := by
  conv_lhs => rw [← F.s_diag x]
  rw [show block x 0 0 x = block x 0 0 0 + block 0 0 0 x by simp]
  apply (F.s_add ..).trans
  rw [s_col_exchange, F.s_row_exchange 0 0 0 x, two_mul]

omit [C.Rectangle] [C.ProductLength] [C.Ranked] in
theorem d_triple (hx : x.Auto) (hy : y.Auto) {z : Table P} (hz : z.Auto) :
    F.d (x*y*z) ≤ F.d x + F.d y + F.d z :=
  (F.d_mul (hx.mul hy) hz).trans (add_le_add (F.d_mul hx hy) le_rfl)

omit [C.Ranked] in
theorem s_conj (hx : x.Auto) (hy : y.Auto) (e : x*y = 1) (z : Table P) :
    F.s (x*z*y) ≤ F.d x + F.s z + F.d y := by
  have h := F.d_triple (hx.rise bit) (auto_shear z) (hy.rise bit)
  rw [F.d_rise hx live_bit, F.d_rise hy live_bit, rise_bit, rise_bit] at h
  simpa [s, shear, e] using h

theorem s_mul (x y : Table P) :
    F.s (x*y) ≤ 4 * F.s x + 8 * F.s y := by
  let z := block 0 0 0 y
  have h := F.s_conj (auto_shear x) (auto_shear (-x))
    (by rw [← shear_add, add_neg_cancel, shear_zero]) z
  change _ ≤ F.s x + F.s z + F.s (-x) at h
  rw [s_neg] at h
  have k := (F.s_sub (shear x * z * shear (-x)) z).trans (add_le_add h le_rfl)
  have e : shear x * z * shear (-x) - z = block 0 (x*y) 0 0 := by simp [z, shear]
  rw [e] at k
  linarith only [k, F.s_entry_lower (x*y), show F.s z ≤ 2 * F.s y from F.s_entry11 y]

theorem d_invol (e : x*x = 1) : F.d x ≤ 3 * F.s x := by
  let J : Table (P*bit) := block 0 1 (-1) 0
  have hj : J.Auto :=
    auto_of_inverse (-J) (by simp [J]) (by simp [J])
  let u := shear x * J
  have hu : u.Auto := (auto_shear x).mul hj
  have eq : rise bit x = u*u*u := by simp [rise_bit, u, J, shear, e]
  have cost : F.d u ≤ F.s x := by
    apply (F.d_mul (auto_shear x) hj).trans
    rw [F.d_left hj (.block .zero .one (.neg .one) .zero), add_zero, s]
  rw [← F.d_rise (auto_of_sq e) live_bit, eq]
  linarith only [F.d_triple hu hu hu, cost]


omit [C.Ranked] in
theorem d_tri (hx : x.Auto) (h : (block x y 0 x).Auto) :
    F.d x ≤ F.d (block x y 0 x) := by
  by_cases hp : P.Live
  · rw [F.d_live hp, F.d_live (hp.mul live_bit)]
    apply F.triangular hp hx h
    · intro i j
      rwₒ [i0_eq, arr_block, arr_zero, Fork.mat_i0, comp_zero, add_zero_arr]
    · intro i j
      rwₒ [p1_eq, arr_block, arr_zero, Fork.p1_mat, add_comm_of, zero_comp, add_zero_arr]
  · rw [F.d_dead hp]
    exact F.d_nonneg h

theorem s_tri (x y : Table P) :
    F.s x ≤ F.s (block x y 0 x) := by
  let z := shear (block x y 0 x)
  let w : Table (P * bit * bit) := block
    (block 1 0 0 0) (block 0 0 1 0) (block 0 1 0 0) (block 0 0 0 1)
  have hw : w.Auto := auto_of_sq (by simp [w])
  have lw : w.IsLeft := .block
    (.block .one .zero .zero .zero) (.block .zero .zero .one .zero)
    (.block .zero .one .zero .zero) (.block .zero .zero .zero .one)
  have hz : z.Auto := auto_shear _
  have k : F.d (w*z*w) ≤ F.d z := by
    simpa only [F.d_left hw lw, zero_add, add_zero] using F.d_triple hw hz hw
  have e : w*z*w = block (shear x) (block 0 y 0 0) 0 (shear x) := by
    simp [w,z,shear]
  refine le_trans ?_ k
  rw [e]
  apply F.d_tri (auto_shear x)
  rw [← e]
  exact (hw.mul hz).mul hw

end Fee
end OAI.NumberTheory.BSD.RADCOM.MRP
