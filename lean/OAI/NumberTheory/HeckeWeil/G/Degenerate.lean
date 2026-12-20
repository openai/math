module
public import OAI.NumberTheory.HeckeWeil.G.Increment
public import OAI.NumberTheory.HeckeWeil.G.Unwrap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter Finset
open scoped Topology BigOperators

namespace Touch
variable {X : Type*} [Cone X] {D x y : X}

lemma large (h : Touch D x y) {a K c : ℝ}
    (event : ∀ L : ℝ, 1 ≤ L → ∀ᶠ t : ℝ in atTop,
      L * a ≤ K + c * dist (cadd (dil t D) (dil (L ^ 2) x)) (cadd (dil t D) (dil (L ^ 2) y)) ^ 2) :
    a ≤ 0 := by
  by_contra! pos
  obtain ⟨L, hL⟩ := exists_gt (max 1 (K / a))
  rw [max_lt_iff, div_lt_iff₀ pos] at hL
  have ht : 0 < L ^ 2 := sq_pos_of_pos (zero_lt_one.trans hL.1)
  apply hL.2.not_ge
  have e := (((h.const_mul (L ^ 2)).pow 2).const_mul c).const_add K
  rw [mul_zero, zero_pow (by decide), mul_zero, add_zero] at e
  apply ge_of_tendsto e
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_id.const_mul_atTop' ht).eventually (event L hL.1.le)] with t ht' p
  rwa [← dist_dil ht.le, dil_cadd, dil_cadd, ← dil_mul ht.le ht']

end Touch

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S}
variable {s : Finset P} {A : S.F} {D x y : S.X A} {a : ℝ}

namespace ChargeBound

private lemma moveTest (I : Slots) (y : S.X A) (r : I → ℝ)
    (g : S.F.copy I ▣ A ⟶ᵍ S.F.copy I ▣ A)
    (gy : g ▷ᵍ stack I (fun _ => y) = stack I (fun _ => y))
    {p} (gp : g ▷ᵍ stack I (fun i => anchor (r i)) = p)
    (s : Finset P) {m z} (hm : T.test (A := A) m z) :
    S.gain s (stack I (fun _ => y)) p = 0 ∧
    ∃ m' z', T.test m' z' ∧ S.fee s (stack I (fun _ => y)) m' z' = S.fee s y m z ∧
      dist p m' ^ 2 = size m ^ 2 ∧
      (∀ v, dist (S.R v p) (z' v) ^ 2 = size (z v) ^ 2) := by
  subst p
  constructor
  · rw [← gy, Bare.gain]
    simp only [S.R_act, S.fee_act]
    rw [← Bare.gain, S.gain_stack]
    simp [S.gain_anchor]
  · refine ⟨_, _, T.act g (T.stack I _ _ (fun i => T.shift hm (r i))), ?_, ?_, ?_⟩
    · rw [← gy, S.fee_act, S.fee_stack s I _ _ (fun i v => shift (z v) (r i))]
      simp [S.fee_ref_shift]
    · simp [dist_sq_stack, anchor, dist_origin_left]
    · intro v
      rw [S.R_act, S.R_stack]
      simp_rw [S.R_anchor]
      simp [dist_sq_stack, anchor, dist_origin_left]

private lemma estimate (h : ChargeBound T s x a) (hc : Clocked D y)
    {m z} (hm : T.test (A := A) m z) {L t : ℝ} (hL : 1 ≤ L) (ht : 0 ≤ t) :
    (L - 1) * S.gain s x (dil t D) -
      (∑ v ∈ s, 2 * ν v) *
        dist (cadd (dil t D) (dil (L ^ 2) x)) (cadd (dil t D) (dil (L ^ 2) y)) ^ 2 ≤
    (∑ v ∈ s, ν v * (2 * size (z v) ^ 2 + 2 * size m ^ 2)) + L * (a - S.fee s y m z) := by
  let u := dil (L ^ 2) x
  let v := dil (L ^ 2) y
  refine hc.unwrap
    (f := fun p => (L - 1) * S.gain s x p -
      (∑ i ∈ s, 2 * ν i) * dist (cadd p u) (cadd p v) ^ 2)
    (b := 0 - (∑ i ∈ s, 2 * ν i) * dist u v ^ 2)
    ?_ ?_ ?_ ?_ ht
  · have := S.continuous_gain s x
    fun_prop
  · intros; simp [S.gain_shift, cadd_shift_left]
  · intro p
    exact sub_le_sub
      (mul_nonneg (sub_nonneg.mpr hL) (S.gain_nonneg ..))
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (by simpa using dist_cadd_le p u p v) _)
        (sum_nonneg (fun i _ => mul_nonneg (by norm_num) (S.pos i).le)))
  · intro I g r p gy gp
    obtain ⟨zero, m', z', tm, e, r₁, r₂⟩ :=
      moveTest I y r g (by rwa [Blocks.stack_const]) gp s hm
    have vry := S.variation s (stack I p) (stack I (fun _ => y)) (stack I (fun _ => x)) m' z' hL
    rw [e, zero, S.gain_stack, dist_comm (cadd ..)] at vry
    simp only [r₁, r₂, ← stack_dil, ← stack_cadd, dist_sq_stack] at vry
    have b : S.fee s (stack I (fun _ => x)) m' z' ≤ a := by
      rw [Blocks.stack_const]; exact h I tm
    rw [expect_sub_distrib, ← mul_expect, ← mul_expect]
    linarith [mul_le_mul_of_nonneg_left b (zero_le_one.trans hL)]

/-- Fee transfer in the same array, paying radial correction. -/
lemma fee_degenerate (h : ChargeBound T s x a) (hc : Clocked D y) (hg : Touch D x y)
    {t : ℝ} (ht : 0 ≤ t) :
    FeeBound T s y (a - S.gain s x (dil t D)) := by
  intro m z hm
  rw [← sub_nonpos]
  refine hg.large
    (K := (∑ v ∈ s, ν v * (2 * size (z v) ^ 2 + 2 * size m ^ 2)) + S.gain s x (dil t D))
    (c := ∑ v ∈ s, 2 * ν v) ?_
  intro L hL
  filter_upwards [eventually_ge_atTop t] with u hu
  linarith [estimate h hc hm hL (ht.trans hu), mul_le_mul_of_nonneg_left
    (S.gain_mono s x D ht hu) (sub_nonneg.mpr hL)]

end OAI.NumberTheory.HeckeWeil.G.ChargeBound
