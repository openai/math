module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Separated-frequency gains for matrices

An elementary gap lemma for frequency localization, in particular for
dyadic estimates. Compare the rapid decay between separated temporal
bands in ADS: one can iterate the commutator with the
time derivative, then pass back with an estimate on such a rectangle.

* `MBd.gap`: suppose matrix entries of `T` can only be nonzero for row
  frequency minus column frequency at least `D > 0`. Then
  ‖T‖ ≤ ‖ad T‖/D, where `ad` multiplies entries by that difference.
  No rectangle support hypothesis is needed.
* `MBd.ratio_gap`: related relative-frequency lemma.

The proof uses the change-of-weights estimate `MBd.change`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section
noncomputable section

open Micro Filter
open scoped Topology

section Ordinary
variable {I J : Type} {w : Wt I} {z : Wt J} {T S : MatOp I J}
  {c r D : ℝ}

/-! ## The relative gap lemma -/

open MatOp (weight_eq diag_mul_get mul_diag_get)

/-- Schur multiplication by the ratio column-price / row-price costs at
most the largest ratio on the support. -/
theorem MBd.ratio (hs : MBd w z S c) (p : Wt I) (q : Wt J) (hr : 0 ≤ r)
    (le : ∀ j i, S.get j i ≠ 0 → p i / q j ≤ r)
    (he : ∀ j i, T.get j i = (p i / q j : ℝ) * S.get j i) :
    MBd w z T (c * r) := by
  have key : MBd (w * p⁻¹) (z * q⁻¹) S (c * r) := by
    refine hs.change hr fun j i h => ?_
    simp only [Wt.mul_apply, Wt.inv_apply, mul_div_cancel_left₀ _ (z.ne_zero j),
      mul_div_cancel_left₀ _ (w.ne_zero i)]
    rw [← div_eq_mul_inv, le_div_iff₀ (p.pos i), mul_comm, ← div_eq_mul_inv]
    exact le j i h
  have e : T = MatOp.weight q⁻¹ ⊚ S ⊚ MatOp.weight p := by
    refine MatOp.ext fun j i => ?_
    rw [weight_eq, weight_eq, diag_mul_get, mul_diag_get, he,
      Complex.ofReal_div, Wt.inv_apply, Complex.ofReal_inv, div_eq_mul_inv]
    ring
  rw [e]
  have g : MBd w (w * p⁻¹) (MatOp.weight p) 1 := by
    simpa using MBd.weight p (w * p⁻¹)
  simpa only [mul_one, one_mul] using (MBd.weight q⁻¹ z).mul (key.mul g)

/-- A gap lemma in terms of positive ratios. -/
theorem MBd.ratio_gap (hs : MBd w z S c) (p : Wt I) (q : Wt J) (hr : 0 ≤ r) (hlt : r < 1)
    (le : ∀ j i, T.get j i ≠ 0 → p i / q j ≤ r)
    (he : ∀ j i, S.get j i = (1 - (p i / q j : ℝ)) * T.get j i) :
    MBd w z T (c / (1 - r)) := by
  let A (n : ℕ) : MatOp I J := ⟨fun j i => ((p i / q j : ℝ) : ℂ) ^ n * S.get j i⟩
  have off (n : ℕ) (j i) (h : T.get j i = 0) : (A n).get j i = 0 := by
    simp only [A, he, h, mul_zero]
  have est (n : ℕ) : MBd w z (A n) (c * r ^ n) := by
    induction n with
    | zero =>
      have e : A 0 = S := MatOp.ext fun j i => by simp [A]
      rwa [pow_zero, mul_one, e]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      apply ih.ratio p q hr (fun j i h => le j i fun e => h (off n j i e))
      intro j i
      simp only [A, pow_succ', mul_assoc]
  rw [div_eq_mul_inv]
  refine MBd.of_hasSum est (MatOp.hasSum_iff.mpr fun j i => ?_)
    ((hasSum_geometric_of_lt_one hr hlt).mul_left c)
  by_cases h : T.get j i = 0
  · rw [h]; exact hasSum_zero.congr_fun fun n => off n j i h
  have hl : p i / q j < 1 := (le _ _ h).trans_lt hlt
  have hl' : ‖((p i / q j : ℝ) : ℂ)‖ < 1 := by
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (p.pos i) (q.pos j))]
  have ha := (hasSum_geometric_of_norm_lt_one hl').mul_right (S.get j i)
  rwa [show (1 - ((p i / q j : ℝ) : ℂ))⁻¹ * S.get j i = T.get j i by
    rw [he, inv_mul_cancel_left₀ (sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hl.ne).symm)]] at ha

/-! ## Absolute additive gap

For gap `g` (row minus column), the ratio `exp (-t*g)` gives
a bound on division by `(1 - exp (-t*g))/t`.
Then let t → 0. This way we need no integration for the semigroup.
-/

private theorem tends_ratio (h : 0 < D) :
    Tendsto (fun t => t / (1 - Real.exp (t * (-D)))) (𝓝[>] 0) (𝓝 D⁻¹) := by
  have hd : HasDerivAt (fun t => 1 - Real.exp (t * (-D))) D 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (-D)).exp.const_sub 1)
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).inv₀ h.ne'
  refine Tendsto.mono_left ?_ (nhdsGT_le_nhdsNE _)
  simpa [slope_def_field] using ht

/-- Gain from a frequency gap, using the estimate on a commutator
(`S` is the commutator, `T` the operator to be estimated). -/
theorem MBd.gap (hs : MBd w z S c) (a : I → ℝ) (b : J → ℝ) (hd : 0 < D)
    (le : ∀ j i, T.get j i ≠ 0 → D ≤ b j - a i)
    (he : ∀ j i, S.get j i = (b j - a i : ℝ) * T.get j i) :
    MBd w z T (c / D) := by
  let A (t : ℝ) : MatOp I J :=
    ⟨fun j i => (t / (1 - Real.exp (t * -(b j - a i))) : ℝ) * S.get j i⟩
  have off (t : ℝ) (j i) (h : T.get j i = 0) : (A t).get j i = 0 := by
    simp only [A, he, h, mul_zero]
  have ha : Tendsto A (𝓝[>] 0) (𝓝 T) := by
    refine MatOp.tendsto_iff.mpr fun j i => ?_
    by_cases h : T.get j i = 0
    · rw [h]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun t => (off t _ _ h).symm)
    have hpos := hd.trans_le (le _ _ h)
    have ht := (tends_ratio hpos).ofReal.mul_const (S.get j i)
    have e : ((b j - a i)⁻¹ : ℝ) * S.get j i = T.get j i := by
      rw [Complex.ofReal_inv, he, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    rwa [e] at ht
  rw [div_eq_mul_inv]
  refine of_tendsto₂ ha ((tends_ratio hd).const_mul c) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  let p : Wt I := ⟨fun i => Real.exp (t * a i), fun _ => Real.exp_pos _⟩
  let q : Wt J := ⟨fun j => Real.exp (t * b j), fun _ => Real.exp_pos _⟩
  have e (j i) : p i / q j = Real.exp (t * -(b j - a i)) := by
    rw [neg_sub, mul_sub, Real.exp_sub]
  have hr (d : ℝ) (hd : 0 < d) : Real.exp (t * (-d)) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ht (neg_neg_of_pos hd))
  rw [← mul_div_assoc, mul_comm c]
  have hscale := hs.rsmul t
  rw [abs_of_pos ht] at hscale
  refine hscale.ratio_gap p q (Real.exp_pos _).le (hr _ hd) ?_ ?_
  · intro j i h
    rw [e]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (neg_le_neg (le _ _ fun g => h (off t _ _ g))) ht.le)
  intro j i
  rw [e, MatOp.smul_get, Complex.real_smul]
  by_cases h : T.get j i = 0
  · rw [off t _ _ h, he, h, mul_zero, mul_zero, mul_zero]
  dsimp only [A]
  have hlt := hr _ (hd.trans_le (le _ _ h))
  rw [← mul_assoc, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (sub_pos.mpr hlt).ne']

theorem MBd.gap' (hs : MBd w z S c) (a : I → ℝ) (b : J → ℝ) (hd : 0 < D)
    (le : (∀ j i, T.get j i ≠ 0 → D ≤ b j - a i) ∨
      (∀ j i, T.get j i ≠ 0 → D ≤ a i - b j))
    (he : ∀ j i, S.get j i = (b j - a i : ℝ) * T.get j i) :
    MBd w z T (c / D) := by
  rcases le with h | h
  · exact hs.gap a b hd h he
  · refine hs.neg.gap (-a) (-b) hd (fun j i hi => ?_) (fun j i => ?_)
    · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
      exact h j i hi
    · rw [MatOp.neg_get, he, ← neg_mul, ← Complex.ofReal_neg]
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, neg_sub]

theorem MBd.gap_pow (hs : MBd w z S c) (a : I → ℝ) (b : J → ℝ) (hd : 0 < D)
    (n : ℕ)
    (le : (∀ j i, T.get j i ≠ 0 → D ≤ b j - a i) ∨
      (∀ j i, T.get j i ≠ 0 → D ≤ a i - b j))
    (he : ∀ j i, S.get j i = ((b j - a i : ℝ) : ℂ) ^ n * T.get j i) :
    MBd w z T (c / D ^ n) := by
  induction n generalizing S c with
  | zero =>
    have e : S = T := MatOp.ext fun _ _ => by rw [he, pow_zero, one_mul]
    rwa [pow_zero, div_one, ← e]
  | succ n ih =>
    let U : MatOp I J := ⟨fun j i => ((b j - a i : ℝ) : ℂ) ^ n * T.get j i⟩
    rw [pow_succ', ← div_div]
    apply ih (S := U) _ (fun _ _ => rfl)
    have help (j i) (h : U.get j i ≠ 0) : T.get j i ≠ 0 :=
      fun ht => h (by simp [U, ht])
    refine hs.gap' a b hd ?_ (fun j i => ?_)
    · exact le.imp (fun h j i hh => h j i (help _ _ hh))
        (fun h j i hh => h j i (help _ _ hh))
    · rw [he, pow_succ', mul_assoc]

/-- Gap gain on a rectangle of the matrix. -/
theorem MBd.gap_rect (hs : MBd w z S c) (a : I → ℝ) (b : J → ℝ) (hd : 0 < D) (n : ℕ)
    (s : Set I) (t : Set J)
    (le : (∀ j ∈ t, ∀ i ∈ s, D ≤ b j - a i) ∨
      (∀ j ∈ t, ∀ i ∈ s, D ≤ a i - b j))
    (he : ∀ j ∈ t, ∀ i ∈ s, S.get j i = ((b j - a i : ℝ) : ℂ) ^ n * T.get j i) :
    MBd w z (MatOp.proj t ⊚ T ⊚ MatOp.proj s) (c / D ^ n) := by
  classical
  have h := (MBd.proj z t).mul (hs.mul (MBd.proj w s))
  rw [one_mul, mul_one] at h
  have mem (j i) (g : (MatOp.proj t ⊚ T ⊚ MatOp.proj s).get j i ≠ 0) :
      j ∈ t ∧ i ∈ s := by
    rw [MatOp.proj_mul_get, MatOp.mul_proj_get] at g
    split_ifs at g with hj hi
    · exact ⟨hj, hi⟩
    · exact (g rfl).elim
    · exact (g rfl).elim
  refine h.gap_pow a b hd n ?_ (fun j i => ?_)
  · exact le.imp (fun l j i g => l j (mem j i g).1 i (mem j i g).2)
      (fun l j i g => l j (mem j i g).1 i (mem j i g).2)
  · simp only [MatOp.proj_mul_get, MatOp.mul_proj_get]
    split_ifs with hj hi
    · exact he j hj i hi
    all_goals rw [mul_zero]

end Ordinary

/-! ## Large-scale gain -/

namespace RMB

open Ultra

variable {I J : Hy Type} {w : [UIdx] → Wt I} {z : [UIdx] → Wt J}
  {T S : [UIdx] → MatOp I J} {R : Hy ℝ → Hy ℝ → Prop} {k : Budget}
  {c D : Hy ℝ} [hr : GRel R k]
include hr

theorem gap_pow (hs : RMB R w z S c)
    (a : [UIdx] → I → ℝ) (b : [UIdx] → J → ℝ) (hd : Ev (0 < D))
    (n : Hy ℕ)
    (le : Ev ((∀ j i, T.get j i ≠ 0 → D ≤ b j - a i) ∨
      (∀ j i, T.get j i ≠ 0 → D ≤ a i - b j)))
    (he : Ev (∀ j i, S.get j i = ((b j - a i : ℝ) : ℂ) ^ n * T.get j i)) :
    RMB R w z T (c / D ^ n) := by
  obtain ⟨u, hu, hbound⟩ := hs
  refine ⟨u / D ^ n, ?_, ?_⟩
  · filter_upwards [hu, hd, le, he] with _ hu hd le he
    exact MBd.gap_pow hu a b hd n le he
  · simp only [div_eq_mul_inv]; exact GRel.mul_left hbound (.refl _)

theorem gap_rect (hs : RMB R w z S c)
    (a : [UIdx] → I → ℝ) (b : [UIdx] → J → ℝ) (hd : Ev (0 < D))
    (n : Hy ℕ) (s : [UIdx] → Set I) (t : [UIdx] → Set J)
    (le : Ev ((∀ j ∈ t, ∀ i ∈ s, D ≤ b j - a i) ∨
      (∀ j ∈ t, ∀ i ∈ s, D ≤ a i - b j)))
    (he : Ev (∀ j ∈ t, ∀ i ∈ s,
      S.get j i = ((b j - a i : ℝ) : ℂ) ^ n * T.get j i)) :
    RMB R w z (MatOp.proj t ⊚ T ⊚ MatOp.proj s) (c / D ^ n) := by
  obtain ⟨u, hu, hbound⟩ := hs
  refine ⟨u / D ^ n, ?_, ?_⟩
  · filter_upwards [hu, hd, le, he] with _ hu hd le he
    exact MBd.gap_rect hu a b hd n s t le he
  · simp only [div_eq_mul_inv]; exact GRel.mul_left hbound (.refl _)

end RMB

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
