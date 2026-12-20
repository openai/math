module
public import OAI.NumberTheory.BSD.RADCOM.MRP.SmallRank

/-!
# Right-local communication

Controlled signs give control of the shear cost of right-local
projectors and involutions. Two is assumed invertible.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet Sheet.Arr Sheet.Ob OAI.NumberTheory.HeckeWeil.AR Pack

section
variable {R : Type*} [Ring R]

/-- Involution for a projector. -/
def reflect (p : R) : R := 1 - (p + p)

theorem reflect_sq {p : R} (hp : p*p = p) : reflect p * reflect p = 1 := by
  simp only [reflect, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add, hp]
  abel

private theorem exists_reflect {v h : R} (hv : v*v = 1) (half : h+h = 1) :
    ∃ p : R, p*p = p ∧ reflect p = v := by
  let p := (1-v) * h
  have twice : p+p = 1-v := by
    unfold p
    rw [← mul_add, half, mul_one]
  refine ⟨p, ?_, by rw [reflect, twice, sub_sub_cancel]⟩
  have neg : v * p = -p := by
    unfold p
    rw [← mul_assoc, mul_sub, mul_one, hv, ← neg_mul, neg_sub]
  calc
    p*p = (p*p) * (h+h) := by rw [half, mul_one]
    _ = p := by
      rw [mul_add, ← add_mul, ← add_mul, twice, sub_mul, one_mul, neg,
        sub_neg_eq_add, twice]

end

universe u
variable {C : Sheet} {I : Type u}

private theorem site_half [Halves C] (X : I → C.Ob) :
    ∃ u : ∀ i, (X i).End, u + u = 1 := by
  choose f hf e using fun i => Halves.exists_half (X i)
  exact ⟨fun i => ⟨f i, hf i⟩, funext (fun i => Hom.ext (e i))⟩

variable [C.Tensor] {P : Pack C I}

namespace Table

theorem arr_reflect (x : Table P) (i j : I) :
    (reflect x).arr i j = (x.arr i j).sign := by
  rw [reflect, arr_sub, arr_add, arr_one, sign, src_arr]

theorem reflect_block (x : Table P) :
    reflect (block 0 0 0 x) = block 1 0 0 (reflect x) := by
  rw [reflect, block_add_block, zero_add, ← block_one, block_sub_block, sub_zero, sub_zero]
  rfl

private def selector (P : Pack C I) (i : I) : C.Arr :=
  let X := P.l i
  X.twice.diag X.twice (X.zero X) X.id

private theorem proj_selector (P : Pack C I) (i : I) :
    (selector P i).Proj ((P*bit).l i) := by
  dsimp only [selector]
  refine ⟨by wt, ?_⟩
  rwₒ [Fork.diag_comp, comp_zero, tgt_zero, comp_id]

private theorem selector_mul (v : R P) (i j : I) :
    selector P i * (v j).arr = (block 0 0 0 (right P v)).arr i j := by
  dsimp only [selector]
  rwₒ [Fork.diag_mul _ _ (v j).on, zero_mul_arr, Hom.src_arr, Hom.tgt_arr]
  rw [arr_block, fork_eq]
  rfl

end Table
open Table

variable [C.Length] [Fintype I] {b : ℝ}
namespace Fee
variable (F : Fee C I b)
variable [C.Rectangle] [C.ProductLength]

private theorem d_control_live (hp : P.Live) {v : R P} (hv : v*v = v) :
    F.d (block 1 0 0 (reflect (right P v))) ≤ b := by
  rw [d_live F (hp.mul live_bit), ← reflect_block]
  have eq : (reflect (block 0 0 0 (right P v))).arr =
      (fun i j => (selector P i * (v j).arr).sign) := by
    funext i j
    rw [arr_reflect, selector_mul]
  rw [eq]
  apply F.controlled (hp.mul live_bit) (proj_selector P)
  intro j
  rw [r_mul, r_bit, mul_one]
  exact ⟨(v j).on, congrArg Hom.arr (congrFun hv j)⟩

include F in
theorem bound_nonneg : 0 ≤ b := by
  have k := F.d_control_live (P := 1) live_one (v := 0) (mul_zero _)
  simp only [map_zero, reflect, zero_add, sub_zero, block_one] at k
  exact (F.d_nonneg auto_one).trans k

variable [C.Ranked]

private theorem s_times_reflect {v : R P} (hv : v*v = v) (x : Table P) (hx : x.IsLeft) :
    F.s (x * reflect (right P v)) ≤ 2 * b := by
  by_cases hp : P.Live
  swap
  · rw [F.s_dead hp]
    exact mul_nonneg (by norm_num) (F.bound_nonneg)

  let r := reflect (right P v)
  have hr : r*r = 1 := reflect_sq (by rw [← map_mul, hv])
  let z := block 1 0 0 r
  have hz : z.Auto := auto_one.diag (auto_of_sq hr)
  have k := F.d_triple hz (auto_shear x) hz
  have e : z * shear x * z = shear (x * r) := by simp [z, shear, hr]
  rw [e, F.d_left (auto_shear _) hx.shear, add_zero] at k
  have d : F.d z ≤ b := F.d_control_live hp hv
  exact k.trans (by rw [two_mul]; exact add_le_add d d)

variable [Halves C]

theorem s_right_projector {v : R P} (hv : v*v = v) :
    F.s (right P v) ≤ 2 * b := by
  obtain ⟨u,hu⟩ := site_half P.l
  let h := Table.left P u
  have twice : h+h = 1 := by unfold h; rw [← map_add, hu, map_one]
  have e : h - h * reflect (right P v) = right P v := by
    rw [reflect, mul_sub, mul_one, sub_sub_cancel, mul_add, ← add_mul, twice, one_mul]
  rw [← e]
  apply (F.s_sub ..).trans
  have hx : h.IsLeft := isLeft_left u
  rw [F.s_left hx, zero_add]
  exact F.s_times_reflect hv h hx

theorem s_right_invol {v : R P} (hv : v*v = 1) :
    F.s (right P v) ≤ 2 * b := by
  obtain ⟨_,h⟩ := site_half P.r
  obtain ⟨p,hp,rfl⟩ := exists_reflect hv h
  simpa [reflect] using F.s_times_reflect hp 1 .one


omit [Halves C] in
theorem d_reflect (p : Table P) (hp : p*p = p) :
    F.d (reflect p) ≤ 6 * F.s p := by
  apply (F.d_invol (reflect_sq hp)).trans
  unfold reflect
  linarith only [F.s_sub 1 (p+p), F.s_one (P := P), F.s_add p p]

omit [Halves C] in
private theorem mask_bound (live : P.Live) (p : Table P) (hp : p*p = p)
    (u : I → I → Bool) (m : Table P) (cost : F.s m ≤ 2 * b)
    (mask : ∀ i j, (m*p).arr i j =
      if u i j then p.arr i j else (P.obj i j).zero (P.obj i j)) :
    F.val P (fun i j => if u i j then (p.arr i j).sign else (P.obj i j).id) ≤
      48 * (F.s p + b) := by
  have e : (fun i j => if u i j then (p.arr i j).sign else (P.obj i j).id)
      = (reflect (m*p)).arr := by
    funext i j
    rw [arr_reflect, mask]
    split
    · rfl
    · exact (by
        simpa only [reflect, zero_add, sub_zero, arr_one, arr_zero] using
          (arr_reflect (0 : Table P) i j))
  have sq : (m*p)*(m*p) = m*p := by
    ext i j : 1
    rw [arr_mul, mask]
    split
    · rw [← arr_mul, hp]
    · rw [comp_zero, tgt_zero]
  rw [e, ← F.d_live live]
  linarith only [F.s_mul m p, F.d_reflect (m*p) sq, cost]

/-- Both sign-mask bounds for a projector of small shear cost. -/
theorem light (live : P.Live) (p : Table P) (hp : p*p = p) {ε : ℝ}
    (cost : 48 * (F.s p + b) ≤ ε) : F.Light P p.arr ε where
  l u := by
    have k : F.s (Table.left P (rows P u)) ≤ 2 * b := by
      rw [F.s_left (isLeft_left _)]
      exact mul_nonneg (by norm_num) F.bound_nonneg
    exact (F.mask_bound live p hp (fun i _ => u i) _ k (arr_rows_mul u p)).trans cost
  r u :=
    (F.mask_bound live p hp (fun _ j => u j) _
      (F.s_right_projector (cols_sq u)) (arr_cols_mul u p)).trans cost

end Fee
end OAI.NumberTheory.BSD.RADCOM.MRP
