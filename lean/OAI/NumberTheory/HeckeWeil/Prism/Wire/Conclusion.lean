module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Ideal

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor Real

variable {R : Type} [Fintype R] [Nonempty R]
variable (v : Studio R)

/-- Universal comparison constant. -/
def universal := 26 + 2 * readingC + 2 * moment

lemma universal_nonneg : 0 ≤ universal := by
  unfold universal
  linarith [readingC_nonneg, moment_nonneg]

private lemma cost [WidthRules] (a b : Plane) {r : ℝ} (hr : 0 < r) :
    width {0, cloud r a, cloud r b} ≤ r * (‖a‖ + ‖b‖) := by
  have step (x : Site) (s : Finset Site) :
      ∑ z ∈ insert x s, ‖z‖ ≤ ‖x‖ + ∑ z ∈ s, ‖z‖ := by
    by_cases h : x ∈ s
    · rw [Finset.insert_eq_of_mem h]; simp
    · rw [Finset.sum_insert h]
  refine (width_le_sum _).trans ((step _ _).trans ?_)
  rw [norm_zero, zero_add]
  refine (step _ _).trans ?_
  simp [cloud, norm_smul, abs_of_pos hr, mul_add]

variable [KernelAPI] [WidthRules] [SaleAPI] [Price.ScoreRules] [MaskAPI] [Law.VolRules]

section

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] (P : Price Site T)

lemma wire_pair (pos : 0 < v.W) {x y} (hx : v.Covers x) (hy : v.Covers y) :
    v.V P x - v.quoteAt x √v.L ≤
      v.V P y - v.quoteAt y √v.L + universal * v.b := by
  have t : 12 * rexp v.Rlog ≤ 24 := by linarith [v.exp_R, v.ν_le]
  have w : v.W ≤ v.b := le_mul_of_one_le_right pos.le v.D_one
  unfold universal
  linarith [v.range P pos hx hy, v.readout_le hx hy,
    mul_le_mul_of_nonneg_right t pos.le, mul_le_mul_of_nonneg_right w readingC_nonneg]

lemma wire {x} (hx : v.Covers x) :
    |v.V P x - v.quoteAt x √v.L| ≤ universal * v.b := by
  have h : v.V P 0 = v.quoteAt 0 √v.L := by rw [quote_home, V, baseline]
  rcases v.W_nonneg.eq_or_lt with e | pos
  · have z : x = 0 := by
      funext i
      have g := norm_le_zero_iff.mp ((v.rod_le hx i).trans_eq e.symm)
      exact (smul_eq_zero.mp g).resolve_left v.hr.ne'
    rw [z, h]
    simp [b, ← e]
  · rw [abs_le]
    constructor <;> linarith [v.wire_pair P pos hx v.home, v.wire_pair P pos v.home hx]

end

instance wireAPI : WireAPI where
  vol_sub_call := by
    refine ⟨2 * universal, mul_nonneg (by norm_num) universal_nonneg, ?_⟩
    intro R fin ne K _ T hT P r hr a b s
    let : Quiet T := ⟨hT⟩
    let := Fintype.ofFinite R
    let v : Studio R := ⟨r, hr, s, {0, cloud r a, cloud r b}, by simp⟩
    let x : Setting := fun i => if i then b else a
    have h := v.wire P (x := x) (by rintro (_ | _) <;> simp [posn, v, x])
    rw [V, dial_eq, quote_call] at h
    refine h.trans ?_
    have e : v.W ≤ r * (‖a‖ + ‖b‖) := cost a b hr
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e v.D_pos.le)
      universal_nonneg).trans_eq ?_
    unfold D L d
    ring

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
