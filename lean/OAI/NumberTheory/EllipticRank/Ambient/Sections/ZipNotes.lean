module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Headroom

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open Gate Gems DeskTheory Real

namespace Production.Panel
variable {z : Production} {S : z.Shape} (p : z.Panel S)

variable {p}
variable {x y x' y' : p.Line} {u w : ℝ} {m : ℕ}

lemma box_smul (pos : 0 < m) :
    p.Box (u + log m) (m • x) ↔ p.Box u x := by
  simp only [Box,Scenery.Range,Pi.smul_apply,map_nsmul]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro v
  apply forall_congr'
  intro i
  rw [nsmul_eq_mul,exp_add,exp_log (by positivity),
    Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos (show (0:ℝ) < m by positivity),
    mul_comm (exp u),mul_le_mul_iff_right₀ (show (0:ℝ) < m by positivity)]

lemma Box.pack {x y : p.Line} (hx : p.Box u x) (hy : p.Box w y) (pos : 0 < m) :
    p.Box (max u (w + log m) + 1) (x + m • y) :=
  hx.add ((box_smul pos).mpr hy)

/-- Two compressed lines, each with its own strict bounds, concatenate injectively.
Recover integer sum from recording; any ambiguity in second line would be too small. -/
lemma separate (pos : 0 < m) (lo : u+4 ≤ log m)
    (hi : max u (w+log m) + 4 ≤ z.dial.k * log 2)
    (hx : p.Box u x) (hy : p.Box w y) (hx' : p.Box u x') (hy' : p.Box w y')
    (e : p.record (x + m • y) = p.record (x' + m • y')) :
    x = x' ∧ y = y' := by
  have l := (hx.pack hy pos).eq_of_record (hx'.pack hy' pos) (by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),log_pow,
        log_mul (by norm_num) (by positivity),log_exp]
    linarith only [hi,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) e
  have h : p.Box (u+1-log m) (y-y') := by
    rw [← box_smul pos, sub_add_cancel,smul_sub,show m • y = -x + (x' + m • y') by rw [← l]; abel,
      ← add_assoc,add_sub_cancel_right]
    simpa using hx.neg.add hx'
  obtain rfl := sub_eq_zero.mp (h.zero (by linarith))
  exact ⟨add_right_cancel l,rfl⟩
