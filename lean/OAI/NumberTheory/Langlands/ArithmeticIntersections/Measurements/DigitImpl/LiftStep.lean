module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitImpl.Stage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitImpl.Rect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.CellCuts.Support
import OAI.NumberTheory.Langlands.Tilt.Promote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.SubdivisionExists

/-!
# Splitting the leading digit

W projection lemma. For each cell, lift the projected negative-ghost residues
of a given tilt element to a Teichmüller element *exactly* supported there, by
approximate powers. Summing over a finite subdivision splits the leading digit
and yields a residual Witt vector divisible by p.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter
open scoped ENNReal

namespace DigitImpl

open ArithmeticGeometry.Langlands Langlands

attribute [local instance 1] digitQp

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)
local notation "F" => unitBall (Tilt p A)
local notation "W" => Ainf p A
local notation "L" => Real.log p

/-- Support at time i. -/
def ci (p : ℕ) (i : ℤ) (c : Cell E) := c.dilate ((p : ℝ)^i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ci_comp (c : Cell E) (i : ℤ) (k : ℕ) :
    (ci p i c).dilate ((p^k : ℕ) : ℝ) = ci p ((k : ℤ)+i) c := by
  rw [ci, ci, Nat.cast_pow, ← Cell.dilate_mul, zpow_add₀ (pp p).ne', zpow_natCast]

section
omit [NormPowClass A] [CompleteSpace A]
omit [NormedAlgebra (Cp p) A] [NormOneClass A] [IsUltrametricDist A] in
lemma grade_log (x : A) :
    Grade x (L) ↔ ‖x‖ ≤ (p : ℝ)⁻¹ * 1 := by
  rw [Grade, Real.exp_neg, Real.exp_log (pp p), mul_one]

private lemma grade_sum_pow {ι : Type} (s : Finset ι) {x : ι → A} (hx : ∀ i, Grade (x i) 0) :
    Grade ((∑ i ∈ s, x i)^p - ∑ i ∈ s, (x i)^p) (L) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    apply Grade.trans (y := (x i)^p + (∑ j ∈ s, x j)^p)
    · rw [grade_log, ← one_pow p]
      exact PadicAlg.norm_add_pow_sub_le p (grade_zero_iff.mp (hx i))
        (grade_zero_iff.mp (grade_sum fun j _ => hx j))
    · simpa

omit [NormOneClass A] [IsUltrametricDist A]
lemma proj_grade {x : A} {r} (hx : Grade x r) (c : Cell E) :
    Grade (S.cuts.proj c x) r :=
  hx.of_norm_le (S.norm_proj_le c x)

variable {s : Finset (Cell E)} {c : Cell E}

omit [Fact p.Prime] in
lemma ci_sub (hs : Cell.IsSubdivision s ⊤) (i : ℤ) :
    Cell.Subdivision s (ci p i) ⊤ :=
  Cell.Subdivision.dilate hs ((p : ℝ)^i)

lemma ci_sum (hs : Cell.IsSubdivision s ⊤) (i : ℤ) (x : A) :
    ∑ c ∈ s, S.cuts.proj (ci p i c) x = x :=
  (S.cuts.sum_proj (ci_sub hs i) x).trans (S.cuts.proj_top x)

lemma ci_proj (hs : Cell.IsSubdivision s ⊤) (hc : c ∈ s)
    (i : ℤ) {x : Cell E → A} (hx : ∀ d ∈ s, S.cuts.On (ci p i d) (x d)) :
    S.cuts.proj (ci p i c) (∑ d ∈ s, x d) = x c := by
  rw [map_sum, Finset.sum_eq_single_of_mem c hc]
  · exact hx c hc
  · intro d hd hne
    exact (hx d hd).disjoint ((ci_sub hs i).disjoint hd hc hne)

end

variable {s : Finset (Cell E)} {c : Cell E}
/-- Projected stage coordinates are compatible powers modulo p. -/
lemma compatible (hs : Cell.IsSubdivision s ⊤) (hc : c ∈ s) (z : F) (n : ℕ) :
    Grade (S.cuts.proj (ci p (-↑(n+1 : ℕ)) c) (z.val.val (n+1)) ^ p -
      S.cuts.proj (ci p (-↑n) c) (z.val.val n)) (L) := by
  have h := grade_sum_pow (p := p) s
    (fun d => proj_grade S (grade_val_int z (n+1)) (ci p (-↑(n+1 : ℕ)) d))
  rw [ci_sum S hs, Tilt.val_pow_p] at h
  have hp := proj_grade S h (ci p (-↑n) c)
  rw [map_sub, ci_proj S hs hc] at hp
  · exact hp.symm
  · intro d _
    have e := ci_comp (p := p) d (-↑(n+1 : ℕ)) 1
    rw [pow_one, show (↑(1:ℕ):ℤ) + -↑(n+1 : ℕ) = -↑n by omega] at e
    rw [← e]
    exact (S.cuts.on_proj _ _).pow_dilate (Fact.out : p.Prime).pos

lemma piece (hs : Cell.IsSubdivision s ⊤) (hc : c ∈ s) (z : F) :
    ∃ y : F, (∀ n : ℕ, Grade (y.val.val n - S.cuts.proj (ci p (-↑n) c) (z.val.val n)) (L)) ∧
      ∀ n : ℕ, S.cuts.On (ci p (-↑n) c) (y.val.val n) := by
  let u (n : ℕ) := S.cuts.proj (ci p (-↑n) c) (z.val.val n)
  have h (n) : ‖u n‖ ≤ 1 :=
    grade_zero_iff.mp (proj_grade S (grade_val_int z n) _)
  obtain ⟨y,hy⟩ := Tilt.exists_approx (fun _ => one_pow p) h
    (fun n => (grade_log _).mp (compatible S hs hc z n))
  have h' (n) := (grade_log _).mpr (hy n)
  refine ⟨⟨y, ?_⟩, h', fun n => ?_⟩
  · change ‖y‖ ≤ 1
    rw [← Tilt.norm_val_pow_eq_norm y 0, pow_zero, pow_one, ← grade_zero_iff,
      ← sub_add_cancel (y.val 0) (u 0)]
    exact ((h' 0).mono (lp p).le).add (grade_zero_iff.mpr (h 0))
  · refine (isClosed_eq (AddMonoidHomClass.continuous_of_bound (S.cuts.proj _) 1
      (fun x => (S.norm_proj_le _ x).trans (one_mul _).symm.le)) continuous_id).mem_of_tendsto
        (Tilt.tendsto_of_approx (fun _ => one_pow p) h hy n) (Eventually.of_forall fun k => ?_)
    have hu : S.cuts.On (ci p (-↑(n+k : ℕ)) c) (u (n+k)) := S.cuts.on_proj _ _
    have hp := hu.pow_dilate (pow_pos (Fact.out : p.Prime).pos k)
    rw [ci_comp, show (k : ℤ) + -↑(n+k : ℕ) = -↑n by omega] at hp
    exact hp

lemma gw_neg_teich (y : F) (n : ℕ) :
    gw (-↑n) (WittVector.teichmuller p y) = y.val.val n := by
  simpa using gw_teich y 0 n

lemma on_teich {y : F} (h : ∀ n : ℕ, S.cuts.On (ci p (-↑n) c) (y.val.val n)) (i : ℤ) :
    S.cuts.On (ci p i c) (gw i (WittVector.teichmuller p y)) := by
  have he (n k : ℕ) := (h n).pow_dilate (pow_pos (Fact.out : p.Prime).pos k)
  rw [show i = ↑i.toNat - ↑(-i).toNat by omega, gw_teich, sub_eq_add_neg, ← ci_comp]
  exact he _ _

lemma dvd_of_neg (x : W) (h : ∀ n : ℕ, Grade (gw (-↑n) x) (L)) : (p : W) ∣ x := by
  rw [← sub_zero x, dvd_one, WittVector.zero_coeff]
  refine zero_of_all_val _ fun n => ?_
  rw [← gw_neg_teich]
  simpa using (h n).sub (gw_near x (-↑n))

lemma split_step (c : Cell E) (x : W) :
    ∃ (y : F) (z : W), ∀ i,
      S.cuts.proj (ci p i c) (gw i x) =
        gw i (WittVector.teichmuller p y) + (p : A) * S.cuts.proj (ci p i c) (gw i z) := by
  obtain ⟨s,hs,hc⟩ := Cell.exists_isSubdivision_mem (show c ≤ ⊤ from le_top)
  choose! y hy ho using (fun d hd => piece S hs (c := d) hd (x.coeff 0))
  have dvd : (p : W) ∣ x - ∑ d ∈ s, WittVector.teichmuller p (y d) := by
    apply dvd_of_neg
    intro n
    rw [map_sub, map_sum]
    refine (gw_near x _).trans ?_
    rw [gw_neg_teich, ← ci_sum S hs (-↑n) ((x.coeff 0).val.val n), ← Finset.sum_sub_distrib]
    refine grade_sum fun d hd => ?_
    rw [gw_neg_teich]
    exact (hy d hd n).symm
  obtain ⟨z,hz⟩ := dvd
  refine ⟨y c, z, fun i => ?_⟩
  rw [sub_eq_iff_eq_add'.mp hz, map_add, map_sum, map_mul, map_natCast, map_add,
    ci_proj S hs hc i (fun d hd => on_teich S (ho d hd) i), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Closure of W under coordinatewise cell projections. -/
theorem lift_one (c : Cell E) (x : W) :
    ∃ y : W, ∀ i, gw i y = S.cuts.proj (ci p i c) (gw i x) := by
  choose d z hz using split_step S c
  let u (n : ℕ) := z^[n] x
  obtain ⟨y,hy⟩ := WittVector.exists_digit (p := p) (fun n => d (u n))
  refine ⟨y, fun i => sub_eq_zero.mp <| eq_zero_of_grade fun b => ?_⟩
  let f (w : W) := S.cuts.proj (ci p i c) (gw i w)
  have h (n : ℕ) : f x - ∑ j ∈ Finset.range n, (p : A)^j *
      gw i (WittVector.teichmuller p (y.digit j)) = (p : A)^n * f (u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hstep : f (u n) = _ + (p : A) * f (z (u n)) := hz (u n) i
      rw [Finset.sum_range_succ, ← sub_sub, ih, hy, hstep,
        show u (n+1) = z (u n) from Function.iterate_succ_apply' .., pow_succ]
      ring
  obtain ⟨n,hn⟩ := exists_nat_gt (b/L)
  refine ((gw_approx y i n).trans (Grade.symm ?_)).mono ((div_lt_iff₀ (lp p)).mp hn).le
  rw [show S.cuts.proj _ _ = f x from rfl, h, ← add_zero (n*L), grade_mul_p]
  exact proj_grade S (gw_integral _ _) _

end DigitImpl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
