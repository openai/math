module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Firmware.Kit

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

variable {d k : ℕ}

/-! ## Affine lifts -/

/-- Two-point defect. For affine instructions this vanishes, so the
oscillation of lift costs can be controlled by endpoint brackets. -/
def defect (a : Lift d ℂ) (x y : Pairs d ℂ) : ℂ :=
  a.k x - a.k y +
    (1 / 2 : ℚ) • (Pairs.bracket (a.f x) (a.f y) - Pairs.bracket x y)

@[simp] theorem defect_one (x y : Pairs d ℂ) : defect 1 x y = 0 := by simp [defect]

theorem defect_mul (a b : Lift d ℂ) (x y : Pairs d ℂ) :
    defect (a * b) x y = defect b x y + defect a (b.f x) (b.f y) := by
  simp only [defect, Lift.k_mul, Lift.f_mul, Equiv.Perm.mul_apply, smul_sub]
  abel

structure Aff (a : Lift d ℂ) : Prop where
  blend (x y) (s t : ℝ) : s + t = 1 →
    a.f (s • x + t • y) = s • a.f x + t • a.f y
  defect (x y) : defect a x y = 0

namespace Aff

theorem one : Aff (1 : Lift d ℂ) :=
  ⟨fun _ _ _ _ _ => rfl, defect_one⟩

variable {a b : Lift d ℂ}

theorem mul (ha : Aff a) (hb : Aff b) : Aff (a * b) where
  blend x y s t h := by
    simp only [Lift.f_mul, Equiv.Perm.mul_apply]
    rw [hb.blend _ _ _ _ h, ha.blend _ _ _ _ h]
  defect _ _ := by rw [defect_mul, hb.defect, ha.defect, add_zero]

theorem inv (ha : Aff a) : Aff a⁻¹ where
  blend x y s t h := by
    apply a.f.injective
    rw [ha.blend _ _ _ _ h]
    simp
  defect x y := by
    simpa only [mul_inv_cancel, defect_one, ha.defect, add_zero] using
      (defect_mul a a⁻¹ x y).symm

theorem translate (v : Pairs d ℂ) : Aff (Lift.translate v) where
  blend x y s t h := by
    simp only [Lift.f_translate, smul_add]
    rw [add_add_add_comm (s • x) (s • v), ← add_smul, h, one_smul]
  defect x y := by
    simp only [Phys.defect, Lift.f_translate, Lift.k_translate, map_add,
      LinearMap.add_apply, Pairs.bracket_self, add_zero]
    rw [← Pairs.bracket_swap v x, ← smul_sub, ← smul_add]
    apply smul_eq_zero_of_right
    abel

theorem linear (F : Sp d ℂ) : Aff (Lift.linear F) where
  blend x y s t _ := by
    let g := F.linear.toLinearMap.restrictScalars ℝ
    change g _ = s • g _ + t • g _
    rw [map_add, map_smul, map_smul]
  defect _ _ := by simp [Phys.defect]

theorem qtrans (v : Fin d → ℝ) : Aff (qtrans v) := translate _

theorem diag (j : Fin d → ℤ) : Aff (diag j) := linear _

theorem place (v : Fin d → ℝ) (n : Fin d → ℕ) : Aff (place v n) :=
  (qtrans v).mul (diag _)

theorem central_of_id (ha : Aff a) (hf : ∀ x, a.f x = x) :
    a = Lift.central (a.k 0) := by
  refine Lift.ext hf (fun x => ?_)
  have h := ha.defect x 0
  rw [Phys.defect, hf, hf, sub_self, smul_zero, add_zero] at h
  exact sub_eq_zero.mp h

end Aff

/-! ## Digits -/

open Firmware

def digit : Glyph k → ℕ
  | .inl none => 0
  | .inl (some false) => 1
  | .inl (some true) => 2
  | .inr i => i.val + 3

theorem digit_injective : Function.Injective (@digit k) := by
  rintro ((_ | (_ | _)) | i) ((_ | (_ | _)) | j) h
  all_goals try cases h <;> rfl
  exact congrArg Sum.inr (Fin.ext (Nat.add_right_cancel h))

def r (k : ℕ) : ℕ := k + 8

/-- Radix to the n. -/
def D (k n : ℕ) : ℝ := 2 ^ (r k * n)

@[simp] theorem D_zero (k : ℕ) : D k 0 = 1 := by simp [D]

theorem D_add (k m n : ℕ) : D k (m + n) = D k m * D k n := by
  rw [D, Nat.mul_add, pow_add, D, D]

theorem one_le_D (k n : ℕ) : 1 ≤ D k n := one_le_pow₀ one_le_two
theorem D_pos (k n : ℕ) : 0 < D k n := zero_lt_one.trans_le (one_le_D k n)

theorem D_mono (k : ℕ) : Monotone (D k) :=
  fun _ _ h => pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left (r k) h)

theorem D_ne (k n : ℕ) : (D k n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D_pos k n).ne'

theorem norm_D (k n : ℕ) : ‖(D k n : ℂ)‖ = D k n :=
  (Complex.norm_real _).trans (Real.norm_of_nonneg (D_pos k n).le)

private theorem digit_small (a : Glyph k) : ((digit a : ℝ) + 1) * 16 ≤ D k 1 := by
  rw [D, Nat.mul_one, r, pow_add]
  have h : digit a ≤ k + 3 := by
    rcases a with ((_ | (_ | _)) | i)
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    · exact Nat.add_le_add_right (Nat.le_of_lt_succ i.isLt) 3
  have h' := Nat.lt_two_pow_self (n := k)
  exact_mod_cast (by omega : (digit a + 1) * 16 ≤ 2 ^ k * 2 ^ 8)

def center : List (Glyph k) → ℝ
  | [] => 0
  | a :: l => (digit a + center l) / D k 1

@[simp] theorem center_nil : center (k := k) [] = 0 := rfl

theorem mul_center_cons (a : Glyph k) (l) :
    D k 1 * center (a :: l) = digit a + center l :=
  mul_div_cancel₀ _ (D_pos k 1).ne'

theorem mul_center_cons' (a : Glyph k) (l) :
    (D k 1 : ℂ) * (center (a :: l) : ℂ) = digit a + (center l : ℂ) := by
  rw [← Complex.ofReal_mul, mul_center_cons, Complex.ofReal_add, Complex.ofReal_natCast]

theorem norm_center_le (l : List (Glyph k)) : ‖center l‖ ≤ 1 / 16 := by
  induction l with
  | nil =>
    rw [center_nil, norm_zero]; norm_num
  | cons a l ih =>
    rw [center, norm_div, Real.norm_of_nonneg (D_pos k 1).le,
      div_le_div_iff₀ (D_pos k 1) (by norm_num), one_mul]
    have h := norm_add_le (digit a : ℝ) (center l)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
    have hb := h.trans (add_le_add le_rfl (ih.trans (by norm_num : (1 : ℝ) / 16 ≤ 1)))
    exact (mul_le_mul_of_nonneg_right hb (by norm_num)).trans (digit_small a)

theorem center_bits (l : List (Glyph k)) : Two.DyadAt (r k * l.length) (center l) := by
  induction l with
  | nil => exact .zero
  | cons a l ih =>
    rw [List.length_cons, Nat.mul_add]
    exact ((Two.DyadAt.natCast (digit a)).add ih).div_two_pow _

/-! ## Stacks -/

structure Stack (d k : ℕ) where
  get : Axis d → List (Glyph k)

namespace Stack

variable (S : Stack d k) (x : Axis d) (a : Glyph k)

@[ext] theorem ext {S T : Stack d k} (h : ∀ x, S.get x = T.get x) : S = T :=
  congrArg Stack.mk (funext h)

def push : Stack d k := ⟨Function.update S.get x (a :: S.get x)⟩
def pop : Stack d k := ⟨Function.update S.get x (S.get x).tail⟩

@[simp] theorem get_push_self : (S.push x a).get x = a :: S.get x :=
  Function.update_self ..

theorem get_push_other {y : Axis d} (h : y ≠ x) : (S.push x a).get y = S.get y :=
  Function.update_of_ne h ..

@[simp] theorem pop_push : (S.push x a).pop x = S := by
  rw [pop, get_push_self, push, Function.update_idem, List.tail_cons, Function.update_eq_self]

theorem push_pop (h : (S.get x).head? = some a) : (S.pop x).push x a = S := by
  have e : a :: (S.get x).tail = S.get x := by
    revert h
    cases S.get x with
    | nil => nofun
    | cons => intro h; cases h; rfl
  rw [push, pop]
  dsimp only
  rw [Function.update_self, Function.update_idem, e, Function.update_eq_self]

def size : ℕ := ∑ x, (S.get x).length

theorem length_le : (S.get x).length ≤ S.size :=
  Finset.single_le_sum (f := fun y => (S.get y).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)

@[simp] theorem size_push : (S.push x a).size = S.size + 1 := by
  have e (y) : ((S.push x a).get y).length = (S.get y).length + if y = x then 1 else 0 := by
    split
    · subst y; rw [get_push_self, List.length_cons]
    · rename_i h
      rw [get_push_other _ _ _ h, Nat.add_zero]
  simp [size, e, Finset.sum_add_distrib]

variable (l : List (Glyph k))

def single : Stack d k := ⟨fun y => if y = x then l else []⟩

theorem get_single (y) : (single x l).get y = if y = x then l else [] := rfl

@[simp] theorem size_single : (single x l).size = l.length := by
  unfold size
  rw [Finset.sum_eq_single x]
  · rw [get_single, ite_eq_left rfl]
  · intro y _ h
    rw [get_single, ite_eq_right h, List.length_nil]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-! ## Frame -/

def depth (i : Fin d) := (S.get (.inl i)).length

/-- Offset due to the stored digits (center). -/
def offset : Pairs d ℂ := fun x => center (S.get x)

def frame : Lift d ℂ :=
  Lift.translate S.offset * diag (fun i => -((r k * S.depth i : ℕ) : ℤ))

theorem aff : Aff S.frame := (Aff.translate _).mul (Aff.diag _)

variable (z : Pairs d ℂ) (i : Fin d)

theorem frame_q :
    S.frame.f z (.inl i) =
      (D k (S.depth i) : ℂ)⁻¹ * z (.inl i) + center (S.get (.inl i)) := by
  simp [frame, offset, D, -Int.natCast_mul, -Nat.cast_mul]

theorem frame_p :
    S.frame.f z (.inr i) =
      (D k (S.depth i) : ℂ) * z (.inr i) + center (S.get (.inr i)) := by
  simp [frame, offset, D, -Int.natCast_mul, -Nat.cast_mul]

theorem frame_zero : S.frame.f 0 = S.offset := by
  simp [frame, diag]

def Clear (i : Fin d) : Prop := S.get (.inl i) = [] ∧ S.get (.inr i) = []

theorem clear_offset (h : S.Clear x.pair) : S.offset x = 0 := by
  have h' : S.get x = [] := by
    cases x with
    | inl => exact h.1
    | inr => exact h.2
  simp [offset, h']

theorem frame_clear (h : S.Clear x.pair) : S.frame.f z x = z x := by
  cases x with
  | inl i =>
    rw [Axis.pair_inl] at h
    simp [frame_q, depth, h.1]
  | inr i =>
    rw [Axis.pair_inr] at h
    simp [frame_p, depth, h.1, h.2]

theorem clear_single (h : i ≠ x.pair) : (single x l).Clear i := by
  constructor <;> rw [get_single] <;> apply ite_eq_right <;> intro e <;> subst x <;> exact h rfl

theorem commute_diag (j : Fin d → ℤ) (hj : ∀ i, j i = 0 ∨ S.Clear i) :
    Commute S.frame (diag j) := by
  unfold frame
  refine Commute.mul_left ?_ ?_
  · have e : (diag j).f S.offset = S.offset := by
      funext y
      rcases hj y.pair with h | h
      · cases y <;> simp only [Axis.pair_inl, Axis.pair_inr] at h <;> simp [h]
      · cases y <;> simp [S.clear_offset _ h]
    apply Commute.symm
    unfold Commute SemiconjBy diag
    rw [Lift.linear_translate]
    rw [diag, Lift.f_linear] at e
    rw [e]
  · unfold Commute SemiconjBy
    rw [← diag_add, ← diag_add, add_comm]

/-- No digits in momenta. -/
def Dry : Prop := ∀ i, S.get (.inr i) = []

theorem dry_single : (single (.inl i) l).Dry := fun _ => by simp [get_single]

theorem dry_push (h : S.Dry) : (S.push (.inl i) a).Dry := fun m =>
  (get_push_other _ _ _ (by nofun)).trans (h m)

theorem dry_frame (h : S.Dry) : S.frame =
    place (fun i => center (S.get (.inl i))) (fun i => r k * S.depth i) := by
  have e : S.offset = qvec (fun i => center (S.get (.inl i))) := by
    funext y
    cases y with
    | inl => rfl
    | inr => simp [offset, h _]
  rw [frame, e]
  rfl

theorem single_q_frame :
    (single (.inl i) l).frame =
      place (Pi.single i (center l)) (Pi.single i (r k * l.length)) := by
  rw [dry_frame _ (dry_single l i)]
  refine congrArg₂ place (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : j = i <;> simp [get_single, h]
  · by_cases h : j = i <;> simp [depth, get_single, h]

theorem single_kick : Kickable (single x l).frame := by
  cases x with
  | inl j =>
    rw [single_q_frame, place]
    exact .mul (.qtrans_single _ (center_bits l).isDyad) (.diag _)
  | inr j =>
    let v : Fin d → ℝ := Pi.single j (-(center l))
    have h : Sp.turn j (qvec v) = (single (.inr j) l).offset := by
      funext y
      by_cases e : y.pair = j
      · cases y <;> rw [Axis.pair] at e <;> simp [offset, get_single, e, v]
      rw [Sp.turn_off _ _ _ e, clear_offset _ _ (clear_single _ _ _ e)]
      cases y with
      | inl => rw [Axis.pair] at e; simp [v, e]
      | inr => rfl
    have g := Kickable.qtrans_single j (center_bits l).isDyad.neg
    rw [frame, ← h]
    refine .mul ?_ (.diag _)
    rw [← mul_inv_cancel_right (Lift.translate _) (Lift.linear (Sp.turn j)),
      ← Lift.linear_translate]
    exact .mul (.mul (.turn _) g) (.inv (.turn _))

/-! ## Moving a digit

To position a pair with one extra digit, modify the base placement
by dividing the momentum **center** by the radix, then apply the
fixed frame of the new digit. It's the same modification of the
base placement whether pushing onto position or momentum.
This only specifies reduced maps, not shifts.

Hence a **crossing** from either axis to the other, rewriting the
digit on the way, is local and uniform: pop old digit by inverse
of its frame, push new digit by its frame. A central shift is allowed.
-/

private theorem center_cons' :
    (center (a :: l) : ℂ) = (D k 1 : ℂ)⁻¹ * center l + center [a] := by
  apply mul_left_cancel₀ (D_ne k 1)
  rw [mul_center_cons', mul_add, mul_inv_cancel_left₀ (D_ne k 1), mul_center_cons',
    center_nil, Complex.ofReal_zero, add_zero, add_comm]

private def base (i : Fin d) (z : Pairs d ℂ) : Pairs d ℂ
  | .inl j => S.frame.f z (.inl j)
  | .inr j => if j = i
    then D k (S.depth j) * z (.inr j) + (D k 1 : ℂ)⁻¹ * center (S.get (.inr j))
    else S.frame.f z (.inr j)

private theorem push_f :
    (S.push x a).frame.f z = (single x [a]).frame.f (S.base x.pair z) := by
  funext y
  by_cases h : y.pair = x.pair
  · rcases y with (j | j) <;> rcases x with (i | i) <;>
      simp only [Axis.pair_inl, Axis.pair_inr] at h <;> subst j
    · rw [frame_q, frame_q, base, frame_q]
      simp only [depth, get_push_self, List.length_cons, get_single, ite_eq_left, List.length_nil]
      rw [D_add, Complex.ofReal_mul, mul_inv_rev, center_cons', mul_add, mul_assoc, add_assoc]
    · simp [frame_q, depth, base, get_single, get_push_other]
    · simp [frame_p, depth, base, get_single, get_push_other]
      rw [D_add, Complex.ofReal_mul, mul_comm _ (D k 1 : ℂ), mul_assoc, mul_add,
        mul_inv_cancel_left₀ (D_ne k 1)]
    · simp [frame_p, depth, base, get_single, get_push_other]
      rw [center_cons', add_assoc]
  · rw [frame_clear _ _ _ (clear_single _ _ _ h)]
    cases y with
    | inl j =>
      have hq : Sum.inl j ≠ x := by rintro rfl; exact h rfl
      rw [frame_q, base, frame_q, depth, depth, get_push_other _ _ _ hq]
    | inr j =>
      have hq : Sum.inl j ≠ x := by rintro rfl; exact h rfl
      have hp : Sum.inr j ≠ x := by rintro rfl; exact h rfl
      rw [frame_p, base, ite_eq_right (show j ≠ _ from h), frame_p, depth, depth,
        get_push_other _ _ _ hq, get_push_other _ _ _ hp]

private theorem push_q (h : S.Dry) :
    (S.push (.inl i) a).frame = (single (.inl i) [a]).frame * S.frame := by
  refine Lift.ext_cot (fun v => ?_) (fun v => ?_)
  · rw [push_f, Lift.f_mul, Equiv.Perm.mul_apply]
    apply congrArg
    funext y
    cases y with
    | inl => rfl
    | inr => simp [base, frame_p, h _]
  · rw [Lift.cot_mul, dry_frame _ (dry_push _ _ _ h), dry_frame _ (dry_single _ _), S.dry_frame h]
    simp

def cross (x : Axis d) (a : Glyph k) (y : Axis d) (b : Glyph k) : Lift d ℂ :=
  (single y [b]).frame * (single x [a]).frame⁻¹

theorem cross_aff (y : Axis d) (b : Glyph k) : Aff (cross x a y b) :=
  (aff _).mul (aff _).inv

theorem cross_same (y : Axis d) (b : Glyph k) (h : x.pair = y.pair) :
    ∃ c, (S.push y b).frame⁻¹ * (cross x a y b * (S.push x a).frame) =
      Lift.central c := by
  have ha := (S.push y b).aff.inv.mul ((cross_aff x a y b).mul (S.push x a).aff)
  refine ⟨_, ha.central_of_id (fun v => ?_)⟩
  rw [Lift.f_mul, Lift.f_inv, Equiv.Perm.mul_apply, Lift.f_mul, Equiv.Perm.mul_apply]
  apply (S.push y b).frame.f.injective
  simp [push_f, h, cross]

theorem cross_dry (j : Fin d) (b : Glyph k) (h : S.Dry) :
    (S.push (.inl j) b).frame⁻¹ *
      (cross (.inl i) a (.inl j) b * (S.push (.inl i) a).frame) =
      Lift.central 0 := by
  rw [push_q _ _ _ h, push_q _ _ _ h, cross,
    mul_assoc _ _ (_ * S.frame), inv_mul_cancel_left, inv_mul_cancel, Lift.central_zero]

end Stack

/-! ## Margins -/

/-- There's room to encode the tape on this pair. -/
structure Room (B : ℝ) (k N : ℕ) (i : Fin d) (z : Pairs d ℂ) : Prop where
  bound : ‖z‖ ≤ B
  q : ‖z (.inl i)‖ ≤ 1 / 16
  p : D k N * ‖z (.inr i)‖ ≤ 1 / 16

variable {B : ℝ} {N : ℕ} {i : Fin d} {z : Pairs d ℂ}

theorem Room.change (h : Room B k N i z)
    {z' : Pairs d ℂ} (hb : ‖z'‖ ≤ B)
    (hq : z' (.inl i) = z (.inl i)) (hp : z' (.inr i) = z (.inr i)) :
    Room B k N i z' :=
  ⟨hb, by rw [hq]; exact h.q, by rw [hp]; exact h.p⟩

private theorem add_center_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 16) (l : List (Glyph k)) :
    ‖w + center l‖ ≤ 1 / 4 := by
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real]
  exact (add_le_add hw (norm_center_le l)).trans (by norm_num)

private theorem Room.placed_q (h : Room B k N i z) (n : ℕ) :
    ‖(D k n : ℂ)⁻¹ * z (.inl i)‖ ≤ 1 / 16 := by
  rw [norm_mul, norm_inv, norm_D]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_D ..))).trans h.q

private theorem Room.placed_p (h : Room B k N i z) {n} (hn : n ≤ N) :
    ‖(D k n : ℂ) * z (.inr i)‖ ≤ 1 / 16 := by
  rw [norm_mul, norm_D]
  exact (mul_le_mul_of_nonneg_right (D_mono k hn) (norm_nonneg _)).trans h.p

namespace Stack
variable {S : Stack d k}

theorem frame_bound (hB : 1 ≤ B) (hz : ‖z‖ ≤ B) (hN : S.size ≤ N)
    (hs : ∀ i, Room B k N i z ∨ S.Clear i) :
    ‖S.frame.f z‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hB)).mpr (fun x => ?_)
  rcases hs x.pair with h | h
  · refine le_trans ?_ ((by norm_num : (1 : ℝ) / 4 ≤ 1).trans hB)
    cases x with
    | inl =>
      rw [frame_q]
      exact add_center_le (h.placed_q _) _
    | inr =>
      rw [frame_p]
      exact add_center_le (h.placed_p ((length_le ..).trans hN)) _
  · rw [S.frame_clear x z h]
    exact (norm_le_pi_norm z x).trans hz

theorem frame_bound_single {x : Axis d} {l : List (Glyph k)} (hB : 1 ≤ B)
    (hr : Room B k N x.pair z) (hn : l.length ≤ N) :
    ‖(single x l).frame.f z‖ ≤ B := by
  refine frame_bound (N := N) hB hr.bound (by rw [size_single]; exact hn) (fun j => ?_)
  by_cases h : j = x.pair
  · subst j; exact .inl hr
  · exact .inr (clear_single _ _ _ h)

theorem visible (x : Axis d) (a : Glyph k) (hN : S.size < N)
    (hr : Room B k N x.pair z) :
    ‖D k 1 * (S.push x a).frame.f z x - digit a‖ ≤ 1 / 4 := by
  cases x with
  | inl j =>
    rw [frame_q, depth, get_push_self, List.length_cons, mul_add,
      mul_center_cons', add_sub_assoc, add_sub_cancel_left,
      D_add, Complex.ofReal_mul, mul_inv_rev, mul_assoc _ _ (z _),
      mul_inv_cancel_left₀ (D_ne k 1)]
    exact add_center_le (hr.placed_q _) _
  | inr j =>
    rw [frame_p, depth, get_push_self, get_push_other _ _ _ (by nofun), mul_add,
      mul_center_cons', add_sub_assoc, add_sub_cancel_left,
      ← mul_assoc, ← Complex.ofReal_mul, ← D_add]
    have h : (S.get (.inl j)).length < N := (length_le ..).trans_lt hN
    exact add_center_le (hr.placed_p (by omega)) _

end Stack

/-! ## Diagonal scales -/

def scale (m : Fin d → ℤ) (t : ℕ) : Lift d ℂ := diag (t • m)

section
variable (m : Fin d → ℤ) (s t : ℕ)

@[simp] theorem scale_zero : scale m 0 = 1 := by simp [scale]
@[simp] theorem scale_one : scale m 1 = diag m := by simp [scale]
@[simp] theorem zero_scale : scale (d := d) 0 t = 1 := by simp [scale]

theorem scale_add : scale m (s + t) = scale m s * scale m t := by
  simp only [scale, add_smul, diag_add]

theorem neg_scale : scale (-m) t = (scale m t)⁻¹ := by
  simp only [scale, smul_neg, diag_neg]

def slope : Axis d → ℤ
  | .inl j => m j
  | .inr j => -m j

theorem scale_f (z : Pairs d ℂ) (x : Axis d) :
    (scale m t).f z x = 2 ^ ((t : ℤ) * slope m x) * z x := by
  cases x <;> simp [scale, slope]

theorem norm_scale (z : Pairs d ℂ) (x : Axis d) :
    ‖(scale m t).f z x‖ = 2 ^ ((t : ℤ) * slope m x) * ‖z x‖ := by
  rw [scale_f, norm_mul, norm_zpow, Complex.norm_ofNat]

end

variable {m : Fin d → ℤ} {s t : ℕ}

theorem scale_off {x : Axis d} (h : m x.pair = 0) :
    (scale m t).f z x = z x := by
  cases x <;> rw [Axis.pair] at h <;> simp [scale_f, slope, h]

theorem scale_shrink {x : Axis d} (h : slope m x ≤ 0) :
    ‖(scale m t).f z x‖ ≤ ‖z x‖ := by
  have hn := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg t) h
  rw [norm_scale]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((zpow_le_zpow_right₀ one_le_two hn).trans_eq (zpow_zero _))

theorem Room.scale (h : Room B k N i z) (zero : m i = 0)
    (hb : ‖(scale m t).f z‖ ≤ B) :
    Room B k N i ((scale m t).f z) :=
  h.change hb (scale_off zero) (scale_off zero)

theorem scale_between (h : ‖z‖ ≤ B) (ht : ‖(scale m t).f z‖ ≤ B) (hs : s ≤ t) :
    ‖(scale m s).f z‖ ≤ B := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr
  intro x
  rcases le_total (slope m x) 0 with hx | hx
  · exact (scale_shrink hx).trans ((norm_le_pi_norm _ x).trans h)
  · apply le_trans _ ((norm_le_pi_norm _ x).trans ht)
    rw [norm_scale, norm_scale]
    exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two
      (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hs) hx)) (norm_nonneg _)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys
