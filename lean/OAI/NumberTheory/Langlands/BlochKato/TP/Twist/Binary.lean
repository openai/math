module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Rate

/-!
# Binary partition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

/-- Parameters of a finite dial. -/
structure Setting where
  d : ℚ
  pos : 0 < d
  w : Weights

namespace Setting
variable (D : Setting)

lemma hn : 0 ≤ D.d := D.pos.le

/-- Cheap charge, paying for a cell [0,d]. x is an upper bound for total power. -/
def cheap (R : Rate μ) (x : ℝ) : Base μ :=
  R.pay (x * D.w.l + D.d * D.w.k) D.d

/-- Charge for a whole interval. -/
def big (R : Rate μ) (x : ℝ) : Base μ :=
  R.pay (x * D.w.l + x * D.w.k) x

lemma cheap_nonneg (R : Rate μ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ D.cheap R x :=
  R.pay_nonneg (add_nonneg (mul_nonneg hx D.w.l_nonneg)
    (mul_nonneg (Rat.cast_nonneg.mpr D.hn) D.w.k_nonneg)) (Rat.cast_nonneg.mpr D.hn)

def part {r : ℚ} (hr : D.d ≤ r) : Partition r where
  n := 2
  time i := if i = 0 then 0 else if i = 1 then D.d else r
  pos := by decide
  mono := monotone_nat_of_le_succ (by
    rintro (_|_|n)
    · exact D.hn
    · exact hr
    · simp)
  zero := rfl
  last := rfl

end Setting

namespace Frame

variable (D : Setting) {R : Rate μ}
  {f g' : Poly (Option μ)}

lemma binary (hf : R.covers f) (hg : R.covers g') (hn : f + g' ≠ 0)
    {r : ℚ} (hr : D.d ≤ r) {x : ℝ} (hx : r ≤ x) (z I) :
    F.atMark (lane z I + dye (f + g') r) ≤
      F.atMark (lane (z + post (D.cheap R x)) (I + ((D.d : ℝ), 0)) + dye g' (r - D.d)) ⊔
      F.atMark (lane (z + post (D.big R x)) (I + ((r : ℝ) - D.d, 0)) + dye f D.d) := by
  refine (F.mesh _ D.w hf.good hg.good hn (D.hn.trans hr) (D.part hr)).trans ?_
  refine Finset.sup_le ?_
  rintro (_|_|i) hi
  · apply le_sup_of_le_left
    apply F.atMono
    refine (hf.lane_scrap hg D.w r D.hn z I).trans ?_
    rw [dye_zero hf.good, zero_add, Rat.cast_zero, sub_zero]
    exact add_le_add (pad_mono z (R.pay_mono (add_le_add
      (mul_le_mul_of_nonneg_right hx D.w.l_nonneg) le_rfl) le_rfl) le_rfl) le_rfl
  · apply le_sup_of_le_right
    apply F.atMono
    refine (hf.lane_scrap hg D.w r hr z I).trans ?_
    rw [sub_self, dye_zero hg.good, add_zero]
    exact add_le_add (pad_mono z (R.pay_mono (add_le_add
      (mul_le_mul_of_nonneg_right hx D.w.l_nonneg)
      (mul_le_mul_of_nonneg_right hx D.w.k_nonneg))
      ((sub_le_self _ (Rat.cast_nonneg.mpr D.hn)).trans hx)) le_rfl) le_rfl
  · have : i + 2 < 2 := Finset.mem_range.mp hi
    omega

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
