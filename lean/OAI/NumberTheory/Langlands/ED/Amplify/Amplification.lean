module

public import OAI.NumberTheory.Langlands.ED.Amplify.FourPhase

/-!
# Bound on the anomaly

Regard a horizontal family (or a tape) and a pair of rows x,y.
Set a,c their one-point moments; in general write q for the
two-point moment (here zero). The anomaly β against a given tape
and pair of rows u,v is bounded by

    |β|² ≤ b a c

where b is the tape self-anomaly (for two copies). Conjugation
shows b is real; the result also implies it is nonnegative, taking
the same tape and pair.

The trick is to adjoin many copies of the tape. At each step
differentiate in a positive rank-one mixed direction. The resulting
one-point moment must still be nonnegative; calculating its value
averaged over certain phases gives the key inequality here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Amplify

open scoped ComplexConjugate ComplexOrder

variable {d e : Type}

theorem one_scale {P : MatPoly d} (hp : Rect P) (x : d → ℂ) (c : ℂ) :
    onePt P (c • x) = c * conj c * onePt P x := by
  unfold onePt
  rw [hp.dxy_smul_left, hp.dxy_smul_right]
  simp [mul_assoc]

theorem two_scale {P : MatPoly d} (hp : Rect P) (x y : d → ℂ) (c : ℂ) :
    twoPt P x (c • y) = c * conj c * twoPt P x y :=
  one_scale (hp.deriv x x) y c

theorem anomaly_scale {Q : MatPoly (d ⊕ e)} (hq : Rect Q) (u v : d → ℂ)
    (x y : e → ℂ) (c : ℂ) :
    anomaly Q u v x (c • y) = conj c * anomaly Q u v x y := by
  rw [hq.anomaly_swap, hq.anomaly_smul, hq.anomaly_swap u v y x, mul_neg, neg_neg]

variable [Fintype d] [Fintype e]

theorem one_nonneg {P : MatPoly d} (hp : ConeState P) (x : d → ℂ) : 0 ≤ onePt P x :=
  (hp.deriv x).base

theorem one_conj {P : MatPoly d} (hp : ConeState P) (x : d → ℂ) : conj (onePt P x) = onePt P x :=
  Complex.conj_eq_iff_im.mpr (one_nonneg hp x).2.symm

open ArithmeticIntersections

namespace Live

variable [Division] [Division.Laws] [PencilExtension.{0}]
  {R : Arith} [R.Coherent] {s : Scalar R}
  {A : Arena s d} {P : MatPoly e} {Q : MatPoly (d ⊕ e)}
variable (h : Live A P Q) (u v : d → ℂ) (x y : e → ℂ)
  (ht : twoPt (rk A) u v = 0)
include h ht

/-- General inequality on live states. -/
theorem test (hB : onePt (rk A) u ≠ 0) (n : ℕ) :
    0 ≤ onePt (rk A) u ^ 2 * onePt P y +
      n * onePt (rk A) u * (
        onePt (rk A) v * onePt P x + (rk A) 0 * twoPt P x y +
        -anomaly Q u v x y + -conj (anomaly Q u v x y)) +
      n * ((n : ℂ)-1) * anomaly (rk (A ⍟ A)) u v u v * onePt P x := by
  induction n generalizing e with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact mul_nonneg (pow_nonneg (one_nonneg (rk_state _) _) _) (one_nonneg h.base _)
  | succ n ih =>
    obtain ⟨U,hf⟩ := h.fresh
    have k := avg_nonneg (fun z => ih (hf.next_step u x z) (rightRow x) (second v y z))
    rw [avg_add, avg_add, avg_mul, h.avg_second _ _ _ _ ht, avg_mul, avg_add, avg_add,
      avg_add, avg_mul, avg_mul, avg_neg, avg_neg, avg_conj, avg_mul,
      hf.avg_anomaly, h.avg_first, h.avg_two _ _ _ _ ht, map_sub, map_mul, map_mul,
      one_conj h.base, one_conj (rk_state _), anomaly_conj] at k
    have b := one_nonneg (rk_state A) u
    refine le_trans (div_nonneg k b) (le_of_eq ((div_eq_iff hB).mpr ?_))
    push_cast
    ring


/-- Put y → (n/B)y and read the leading coefficient. -/
theorem leading (hq : twoPt P x y = 0) (hB : onePt (rk A) u ≠ 0) :
    0 ≤ onePt P y - anomaly Q u v x y - conj (anomaly Q u v x y) +
      anomaly (rk (A ⍟ A)) u v u v * onePt P x := by
  let a := onePt (rk A) u * onePt (rk A) v * onePt P x -
    anomaly (rk (A ⍟ A)) u v u v * onePt P x
  let b := onePt P y - anomaly Q u v x y - conj (anomaly Q u v x y) +
    anomaly (rk (A ⍟ A)) u v u v * onePt P x
  change 0 ≤ b
  apply Rect.nonneg_ray (a := a+b)
  intro n
  let N := n+1
  have k := h.test u v x (((N:ℂ) / onePt (rk A) u) • y) ht hB N
  rw [one_scale h.base.toRect, two_scale h.base.toRect, hq,
    anomaly_scale h.next.toRect, map_mul, starRingEnd_self_apply, map_div₀,
    one_conj (rk_state _), map_natCast] at k
  have hn : (N : ℂ) ≠ 0 := by unfold N; exact_mod_cast Nat.succ_ne_zero n
  rw [add_assoc, ← one_add_mul, add_comm 1, ← Nat.cast_succ]
  refine le_trans (div_nonneg k (show 0 ≤ (N : ℂ) by positivity))
    (le_of_eq ((div_eq_iff hn).mpr ?_))
  unfold a b
  field_simp
  ring


omit h ht [Division] [Division.Laws] [PencilExtension] [R.Coherent] in
private theorem cauchy {c z a : ℂ} (hc : 0 ≤ c)
    (h : ∀ t : ℂ, 0 ≤ t * conj t * c - conj t * z - t * conj z + a) :
    conj z * z ≤ a * c := by
  by_cases e : c = 0
  · rw [e, mul_zero]
    apply neg_nonneg.mp
    apply Rect.nonneg_ray (a := a)
    intro n
    have k := h ((n : ℂ)/2 * z)
    rw [map_mul, map_div₀, map_natCast, map_ofNat, e] at k
    convert k using 1
    ring
  · have k := h (z/c)
    rw [map_div₀, Complex.conj_eq_iff_im.mpr hc.2.symm] at k
    rw [← sub_nonneg]
    convert mul_nonneg k hc using 1
    field_simp
    ring

theorem bound_pos (hq : twoPt P x y = 0) (hB : onePt (rk A) u ≠ 0) :
    conj (anomaly Q u v x y) * anomaly Q u v x y ≤
    anomaly (rk (A ⍟ A)) u v u v * onePt P x * onePt P y := by
  apply cauchy (one_nonneg h.base _)
  intro t
  have k := h.leading u v x (t • y) ht (by rw [two_scale h.base.toRect, hq, mul_zero]) hB
  rw [one_scale h.base.toRect, anomaly_scale h.next.toRect,
    map_mul, starRingEnd_self_apply] at k
  exact k

theorem null (hq : twoPt P x y = 0) (hB : onePt (rk A) u = 0) :
    anomaly Q u v x y = 0 := by
  have k : conj (anomaly Q u v x y) * anomaly Q u v x y ≤
      (onePt (rk A) v * onePt P x) * 0 := by
    apply cauchy le_rfl
    intro t
    obtain ⟨U,hf⟩ := h.fresh
    have p := avg_nonneg (fun z =>
      one_nonneg (hf.next_step u x z).base (second v (t • y) z))
    rw [h.avg_second _ _ _ _ ht, hB, two_scale h.base.toRect, hq,
      anomaly_scale h.next.toRect, map_mul, starRingEnd_self_apply] at p
    convert p using 1
    ring
  rw [mul_zero, ← Complex.normSq_eq_conj_mul_self] at k
  have e : Complex.normSq (anomaly Q u v x y) ≤ 0 := by exact_mod_cast k
  exact Complex.normSq_eq_zero.mp (le_antisymm e (Complex.normSq_nonneg _))

theorem bound (hq : twoPt P x y = 0) :
    conj (anomaly Q u v x y) * anomaly Q u v x y ≤
    anomaly (rk (A ⍟ A)) u v u v * onePt P x * onePt P y := by
  by_cases hB : onePt (rk A) u = 0
  · have g : Live A (rk A) (rk (A ⍟ A)) :=
      .initial (show Ready A false (fun _ => false) from fun h => by cases h)
    rw [h.null u v x y ht hq hB, g.null u v u v ht ht hB, mul_zero, zero_mul, zero_mul]
  · exact h.bound_pos u v x y ht hq hB

end Live
end OAI.NumberTheory.Langlands.ED.Amplify
