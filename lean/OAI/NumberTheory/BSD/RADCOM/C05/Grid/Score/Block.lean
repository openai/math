module

public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Numeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Block arithmetic for the four-curve score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

variable {S : Subfield ℝ}

namespace Block

variable (U V : Block)

@[simp] theorem of_a (a b x) : (ofEntries a b x).a = a := sub_add_cancel ..
@[simp] theorem of_b (a b x) : (ofEntries a b x).b = b := sub_add_cancel ..
@[simp] theorem of_x (a b x) : (ofEntries a b x).x = x := rfl

theorem coord₀ : U 0 = U.a - U.x := (add_sub_cancel_right ..).symm
theorem coord₁ : U 1 = U.b - U.x := (add_sub_cancel_right ..).symm
theorem coord₂ : U 2 = U.x := rfl

theorem eta : ofEntries U.a U.b U.x = U := by
  funext i
  fin_cases i
  · exact U.coord₀.symm
  · exact U.coord₁.symm
  · rfl

theorem ext {U V : Block} (a : U.a = V.a) (b : U.b = V.b) (x : U.x = V.x) : U = V := by
  rw [← U.eta, a, b, x, V.eta]

@[simp] theorem zero_a : (0 : Block).a = 0 := add_zero _
@[simp] theorem zero_b : (0 : Block).b = 0 := add_zero _
@[simp] theorem zero_x : (0 : Block).x = 0 := rfl

@[simp] theorem add_a : (U + V).a = U.a + V.a := add_add_add_comm ..
@[simp] theorem add_b : (U + V).b = U.b + V.b := add_add_add_comm ..
@[simp] theorem add_x : (U + V).x = U.x + V.x := rfl

@[simp] theorem smul_a (t : ℝ) : (t • U).a = t * U.a := (mul_add ..).symm
@[simp] theorem smul_b (t : ℝ) : (t • U).b = t * U.b := (mul_add ..).symm
@[simp] theorem smul_x (t : ℝ) : (t • U).x = t * U.x := rfl

theorem det_smul (t : ℝ) : (t • U).det = t ^ 2 * U.det := by
  simp only [det, smul_a, smul_b, smul_x]
  ring

variable {U V} {m n : ℝ}

theorem In.a (h : U.In S) : U.a ∈ S := S.add_mem (h _) (h _)
theorem In.b (h : U.In S) : U.b ∈ S := S.add_mem (h _) (h _)
theorem In.x (h : U.In S) : U.x ∈ S := h _

theorem In.add (h : U.In S) (k : V.In S) : (U + V).In S :=
  fun i => S.add_mem (h i) (k i)

theorem In.smul (h : U.In S) {t : ℝ} (ht : t ∈ S) : (t • U).In S :=
  fun i => S.mul_mem ht (h i)

theorem Small.mono (h : U.Small n) (le : m ≤ n) : U.Small m :=
  ⟨h.toPSD,
    (by linarith [h.left, mul_le_mul_of_nonneg_right le (abs_nonneg U.x)]),
    (by linarith [h.right, mul_le_mul_of_nonneg_right le (abs_nonneg U.x)])⟩

theorem Small.flat (h : U.Small m) (x : U.x = 0) (n : ℝ) : U.Small n :=
  ⟨h.toPSD, by simpa [x] using h.left, by simpa [x] using h.right⟩

theorem Small.le_a (h : U.Small 1) : U.a ≤ 1 := by linarith [h.left, abs_nonneg U.x]
theorem Small.le_b (h : U.Small 1) : U.b ≤ 1 := by linarith [h.right, abs_nonneg U.x]

theorem Small.le_det (h : U.Small 1) : U.det ≤ 1 :=
  (sub_le_self _ (sq_nonneg _)).trans (OAI.OrderedMultiplication.mul_le_one_of_nonneg_right h.le_a h.b h.le_b)

theorem PSD.factor (h : U.PSD) : ∀ i, 0 ≤ U.factor i
  | (false, false) => zero_le_one
  | (true, false) => h.a
  | (false, true) => h.b
  | (true, true) => h.det

theorem Small.factor (h : U.Small 1) : ∀ i, U.factor i ≤ 1
  | (false, false) => le_rfl
  | (true, false) => h.le_a
  | (false, true) => h.le_b
  | (true, true) => h.le_det

end Block

namespace Ray

theorem in_vec : ∀ d : Ray, d.vec.In S
  | axis i => by
    intro j
    by_cases e : j = i <;> simp [vec, e]
  | anti => by
    intro j
    fin_cases j <;> simp [vec, Block.ofEntries, S.add_mem]

theorem zero : ∀ d : Ray, d.vec.det = 0
  | axis i => by
    fin_cases i <;> simp [vec, Block.det, Block.a, Block.b, Block.x]
  | anti => by norm_num [vec, Block.det]

theorem diag_cost {x : ℝ} (h : x ∈ S) :
    |x| ∈ S ∧ ∃ d : Ray, |x| • d.vec = Block.ofEntries |x| |x| (-x) := by
  rcases le_total 0 x with p | p
  · rw [abs_of_nonneg p]
    exact ⟨h, .anti, by apply Block.ext <;> simp [vec]⟩
  · rw [abs_of_nonpos p]
    refine ⟨S.neg_mem h, .axis 2, ?_⟩
    apply Block.ext <;> simp [vec] <;> simp [Block.a, Block.b, Block.x]

end Ray

namespace Block

/-- Diagonalization ends with a sign-reflected block. -/
theorem diag_small {m : ℝ} (hm : 1 ≤ m) {U : Block} (h : U.Small (m + 2))
    {V : Block} (hv : V = ofEntries |U.x| |U.x| (-U.x)) :
    (U + V).x = 0 ∧ (U + V).Small (m + 2) ∧ (U + V + V).Small m := by
  subst V
  have p := abs_nonneg U.x
  have pa := h.a
  have pb := h.b
  have pd := h.det
  have l := h.left
  have r := h.right
  unfold det at pd
  refine ⟨by simp, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩ <;>
    simp only [det, add_a, add_b, add_x, of_a, of_b, of_x, add_neg_cancel,
      zero_add, neg_sq, abs_neg, abs_zero, mul_zero, add_zero]
  · exact add_nonneg pa p
  · exact add_nonneg pb p
  · simpa using mul_nonneg (add_nonneg pa p) (add_nonneg pb p)
  · linarith [mul_le_mul_of_nonneg_right hm p]
  · linarith [mul_le_mul_of_nonneg_right hm p]
  · exact add_nonneg (add_nonneg pa p) p
  · exact add_nonneg (add_nonneg pb p) p
  · apply pd.trans
    exact sub_le_sub (mul_le_mul (by linarith) (by linarith) pb (by linarith)) le_rfl
  · linarith
  · linarith

theorem factor_affine (U V : Block) (h : V.det = 0) (i : Mask) :
    U.factor i + (U + V + V).factor i = 2 * (U + V).factor i := by
  rcases i with ⟨_ | _, _ | _⟩ <;>
    simp only [factor, det, add_a, add_b, add_x]
  · ring
  · ring
  · ring
  · unfold det at h
    linarith

end Block

namespace Duo

variable {u v : Duo} {m n : ℝ}

theorem In.add (h : u.In S) (k : v.In S) : (u + v).In S :=
  fun b => (h b).add (k b)

theorem Small.mono (h : u.Small n) (le : m ≤ n) : u.Small m :=
  fun b => (h b).mono le

theorem Small.box (h : u.Small m) (k : u.In S) (le : 1 ≤ m) : u.Box S :=
  ⟨k, h.mono le⟩

theorem Box.nonneg (h : u.Box S) (i) : 0 ≤ u.cap i :=
  mul_nonneg ((h.2 false).toPSD.factor _) ((h.2 true).toPSD.factor _)

theorem Box.cap_le (h : u.Box S) (i) : u.cap i ≤ 1 :=
  OAI.OrderedMultiplication.mul_le_one_of_nonneg_right ((h.2 false).factor _) ((h.2 true).toPSD.factor _) ((h.2 true).factor _)

theorem Box.model (h : u.Box S) : -1 ≤ u.model := by
  unfold Duo.model
  linarith only [h.nonneg .X, h.nonneg .Y, h.nonneg .Z, h.cap_le .D]

theorem model_eq (u : Duo) :
    u.model = (u false).a * (u true).a + (u false).b * (u true).b -
      (u false).gap * (u true).gap := by
  change (u false).b * (u true).b + (u false).det * (u true).a +
    (u false).a * (u true).det - (u false).det * (u true).det = _
  unfold Block.gap
  ring

theorem Cost.mem (h : Cost S v) : v.In S := by
  rcases h with ⟨b, d, ht, _⟩
  intro a
  by_cases e : a = b
  · rw [cost, e, Pi.single_eq_same]
    exact d.in_vec.smul ht
  · rw [cost, Pi.single_eq_of_ne e]
    exact fun _ => S.zero_mem

theorem Cost.cap (h : Cost S v) (u : Duo) (i : Label) :
    u.cap i + (u + v + v).cap i = 2 * (u + v).cap i := by
  obtain @⟨b, d, t, _, _⟩ := h
  have z : (t • d.vec).det = 0 := by rw [Block.det_smul, d.zero, mul_zero]
  cases b <;> simp [Duo.cap, cost, Pi.add_apply]
  · rw [← add_mul, Block.factor_affine _ _ z, mul_assoc]
  · rw [← mul_add, Block.factor_affine _ _ z, mul_left_comm]

theorem Cost.model (h : Cost S v) (u : Duo) :
    u.model + (u + v + v).model = 2 * (u + v).model := by
  unfold Duo.model
  linarith only [h.cap u .X, h.cap u .Y, h.cap u .Z, h.cap u .D]

private theorem diag_cost (hm : 1 ≤ m) (h : u.In S) (hs : u.Small (m + 2)) (b : Bool) :
    ∃ v, Cost S v ∧
      ((u + v) b).x = 0 ∧ (∀ a, a ≠ b → (u + v) a = u a) ∧
      (u + v).Small (m + 2) ∧ (u + v + v).Small m := by
  obtain ⟨ht, d, e⟩ := Ray.diag_cost (h b).x
  obtain ⟨zero, mid, end_⟩ := Block.diag_small hm (hs b) e
  refine ⟨_, .step b d ht (abs_nonneg _), ?_, ?_, ?_, ?_⟩
  · simpa [cost] using zero
  · intro a n
    simp [cost, n]
  · intro a
    by_cases j : a = b
    · simpa [cost, j] using mid
    · simpa [cost, j] using hs a
  · intro a
    by_cases j : a = b
    · simpa [cost, j] using end_
    · simpa [cost, j] using (hs a).mono (show m ≤ m + 2 by linarith)

def Diagonal (u : Duo) : Prop := ∀ b, (u b).x = 0

/-- Propagate down from diagonal blocks. At each step one has three-term
progression in the given small box. Starting slightly smaller for room
at the endpoint. -/
theorem propagate (hm : 1 ≤ m) {P : Duo → Prop}
    (base : ∀ u : Duo, u.Box S → u.Diagonal → P u)
    (down : ∀ u v : Duo, Cost S v → u.In S →
      u.Small m → (u + v).Small m → (u + v + v).Small m → P (u + v) → P u)
    (hu : u.In S) (hs : u.Small (m + 2)) : P u := by
  have e : m ≤ m + 2 := by linarith
  obtain ⟨v, c, z, _, s, t⟩ := diag_cost hm hu hs false
  refine down _ _ c hu (hs.mono e) (s.mono e) t ?_
  have h := hu.add c.mem
  obtain ⟨w, d, z', same, s', t'⟩ := diag_cost hm h s true
  refine down _ _ d h (s.mono e) (s'.mono e) t' ?_
  refine base _ (s'.box (h.add d.mem) (hm.trans e)) ?_
  intro b
  cases b
  · rw [same false (by decide), z]
  · exact z'


end Duo

end OAI.NumberTheory.BSD.RADCOM.C05.Four
