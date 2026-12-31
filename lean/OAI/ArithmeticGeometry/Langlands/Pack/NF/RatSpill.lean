module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.RatMotor
public import OAI.ArithmeticGeometry.Langlands.Pack.Batch
public import OAI.ArithmeticGeometry.Langlands.Pack.Spill
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Number spill

A valid batch of packets gives a valid spill against any scalar
sequence given on a small band as the image of a sequence in the
fixed number field.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open Finset Real

variable {c : Batch Nat.Primes}
  {T ε A : ℝ} {y : Nat.Primes → Bill}

theorem encode (v : c.Valid tariff y T ε A) (w : Fin c.n → ℕ) :
    ∃ z : ℤ, |(z : ℝ)| ≤ exp (c.amount tariff) ∧
      ∀ i, (z : ZMod (pay (c.bill i))) = w i := by
  let r i := pay (c.bill i)
  have co (i j) (ne : i ≠ j) : (r i).Coprime (r j) := by
    have g := pay_coprime (v.apart i j ne)
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at g
    exact g
  let z := Nat.chineseRemainderOfFinset w r univ (fun _ _ ↦ (pay_pos _).ne')
    (fun i _ j _ ↦ co i j)
  refine ⟨z.val,?_,?_⟩
  · have hi : z.val < ∏ i, r i := Nat.chineseRemainderOfFinset_lt_prod ..
    rw [Int.cast_natCast,Nat.abs_cast,Batch.amount,exp_sum]
    simp only [exp_cost]
    exact_mod_cast hi.le
  · intro i
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (z.property i (mem_univ _))

variable {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K] [Ground K]

public theorem Motor.spill {f : E →+* K} {b : PhaseBase K} {C M : ℝ}
    (h : Motor f b C) {s : Seq K} {z : Nat.Primes → E} {d : Bill}
    (hz : ∀ p ∈ band (T-1) (T+1), f (z p) = s p 1 ∧ Ready (z p) d M)
    (i : Axis E) (v : c.Valid tariff (fun p ↦ due (coord (z p) i)) T ε A)
    (long : ε*T ≤ A) (shared : tariff.cost d ≤ M)
    (lo : c.amount tariff ≤ M) (t2 : T^2 ≤ M) (mc : C ≤ M) :
    ∃ a : Spill K, a.Valid b s T ε ∧ a.total = c.amount tariff ∧ a.depth = C*M := by
  obtain ⟨u,L,H⟩ := h.tune M mc
  have mpos := v.positive.trans_le lo
  let r j := pay (c.bill j)
  let nz (j) : NeZero (r j) := ⟨(pay_pos _).ne'⟩
  choose code vol rem using encode v
  choose sensor bound onC off using fun j ↦
    h.residue mc L shared i (z (c.prime j)) (hz _ (v.wide j)).2 (r j) (v.packet j) dvd_rfl
  let a : Spill K :=
    { J := c.n
      prime := c.prime
      digits := fun _ ↦ 1
      radix := r
      shift := fun w ↦ stroke u (code (fun j ↦ (w j 0).val))
      sensor := fun j _ ↦ sensor j
      depth := C*M }
  have ge (j) : a.g j = tariff.cost (c.bill j) := log_pay _
  have sz (j) : a.size j = tariff.cost (c.bill j) := by
    change ((1:ℕ) : ℝ) * _ = _
    rw [Nat.cast_one,one_mul,ge]
  have total : a.total = c.amount tariff := sum_congr rfl fun _ _ ↦ sz _
  have tol (j) : exp (-8*M) ≤ a.tol T j := by
    rw [Spill.tol,ge,exp_le_exp]
    linarith [c.cost_le tariff j]
  let raw (w : (j : Fin c.n) → Fin 1 → Fin (r j)) := code (fun j ↦ (w j 0).val)
  have range (w) : |(raw w : ℝ)| ≤ exp M :=
    (vol _).trans (exp_le_exp.mpr lo)
  refine ⟨a,?_,total,rfl⟩
  constructor
  · exact v.many
  · exact v.not_many
  · exact v.distinct
  · exact v.station
  · intro; exact Nat.zero_lt_one
  · intro j
    change 1 < pay (c.bill j)
    have g := v.base.trans (v.floor j)
    have lt : (1:ℝ) < pay (c.bill j) := by
      rw [← exp_cost, one_lt_exp_iff]
      linarith
    exact_mod_cast lt
  · intro j; rw [ge]; exact long.trans (v.floor _)
  · intro j
    change ((1:ℕ) : ℝ) ≤ _
    rw [Nat.cast_one,ge]; exact v.base.trans (v.floor _)
  · intro j k; rw [sz,sz]; exact v.pair _ _
  · rw [total]
    exact mul_le_mul (by linarith [h.large]) lo v.positive.le (by linarith [h.large])
  · intro w
    exact (stroke_bound H mpos.le (range w)).trans (exp_le_one_iff.mpr (by linarith))
  · intro _ _; exact bound _
  · intro w j k
    change Fin 1 at k
    have e : k = 0 := Subsingleton.elim _ _
    subst k
    have read : ZMod.toAddCircle (raw w : ZMod (r j)) = cell (w j 0) := by
      have rd : (raw w : ZMod (r j)) = digit (r j) (w j 0) := rem _ _
      rw [rd]
      exact cell_digit ..
    change dist (b (sensor j * (s (c.prime j) 1 * stroke u (raw w)))) _ ≤ _
    rw [← read, ← (hz _ (v.wide j)).1]
    exact (onC j _ (range w)).trans (tol j)
  · intro j
    obtain ⟨bad,small,far⟩ := v.light j
    refine ⟨bad,small,fun p hp good w k ↦ ?_⟩
    change dist (b (sensor j * (s p 1 * stroke u (raw w)))) 0 ≤ _
    rw [← (hz _ hp).1]
    exact (off j _ (hz p hp).2 (far p hp good) _ (range w)).trans (tol j)

end OAI.ArithmeticGeometry.Langlands.Pack.NF
