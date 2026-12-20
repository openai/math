module

public import OAI.NumberTheory.BSD.C05.Gauss.Frame
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
public import OAI.NumberTheory.BSD.C11.B.Schedule

@[expose] public noncomputable section

open scoped Quaternion
namespace OAI.NumberTheory.BSD.C11

structure Table where
  P : Type
  [finP : Fintype P]
  [decP : DecidableEq P]
  [neP : Nonempty P]
  A : Type
  [finA : Fintype A]
  [decA : DecidableEq A]
  [neA : Nonempty A]
  Row : Type
  [finRow : Fintype Row]
  [decRow : DecidableEq Row]
  [neRow : Nonempty Row]
  sched : C10.Schedule A Row
  π : Row → Equiv.Perm P
  fst : A ↪ P
  snd : A ↪ P
  π_fst (s : Row) (i : A) : π s (fst i) = snd (sched.mate s i)

namespace Table

attribute [instance] finP decP neP finA decA neA finRow decRow neRow

variable (T : Table)

abbrev Ax := T.A × Bool
abbrev Both := T.P ⊕ T.P

def count : ℝ := Fintype.card T.P

lemma count_pos : 0 < T.count := Nat.cast_pos.mpr Fintype.card_pos

lemma card_le : (Fintype.card T.A : ℝ) ≤ T.count :=
  Nat.cast_le.mpr (Fintype.card_le_of_embedding T.fst)

def loss : ℝ := (T.count - Fintype.card T.A) / T.count

lemma loss_nonneg : 0 ≤ T.loss := div_nonneg (sub_nonneg.mpr T.card_le) T.count_pos.le

variable (q : QHerm Bool)

def amplitude : ℝ := ‖q false true‖

def scale : ℝ := √((2 * amplitude q * √T.count)⁻¹)

/-- Rotate right input phase to align the quaternionic off-diagonal pairing. -/
def direction (b : Bool) : ℍ :=
  if b then (amplitude q)⁻¹ • star (q false true) else 1

/-- Real Gaussian-frame probe into the variation's quaternionic block. -/
def hprobe : GFrame.Pair T.P →ₗ[ℝ] QCol T.Ax where
  toFun z := QCol.ofFun fun i =>
    (T.scale q * if i.2 then z.2 (T.snd i.1) else z.1 (T.fst i.1)) • direction q i.2
  map_add' x y := Matrix.ext fun i _ => by
    simp
    split <;> rw [mul_add, add_smul]
  map_smul' c x := Matrix.ext fun i _ => by
    simp
    split <;> rw [mul_left_comm, mul_smul]

lemma hprobe_apply (z : GFrame.Pair T.P) (i : T.Ax) (u : Unit) :
    T.hprobe q z i u =
      (T.scale q * if i.2 then z.2 (T.snd i.1) else z.1 (T.fst i.1)) • direction q i.2 := rfl

lemma amplitude_nonneg : 0 ≤ amplitude q := norm_nonneg _

lemma scale_nonneg : 0 ≤ T.scale q := Real.sqrt_nonneg _

lemma scale_sq : T.scale q ^ 2 = (2 * amplitude q * √T.count)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num)
    (amplitude_nonneg q)) (Real.sqrt_nonneg _)))

lemma direction_false : direction q false = 1 := rfl

lemma direction_norm (ha : 0 < amplitude q) (b : Bool) : ‖direction q b‖ = 1 := by
  cases b
  · rw [direction_false, norm_one]
  · rw [direction, ite_eq_left rfl, norm_smul, norm_star, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha), ← amplitude, inv_mul_cancel₀ ha.ne']

lemma alignment (ha : 0 < amplitude q) :
    q false true * direction q true = (amplitude q : ℍ) := by
  rw [direction, ite_eq_left rfl, mul_smul_comm, Quaternion.self_mul_star,
    Quaternion.normSq_eq_norm_mul_self, ← amplitude]
  rw [Quaternion.smul_coe, inv_mul_cancel_left₀ ha.ne']

end Table
end OAI.NumberTheory.BSD.C11
