module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Lens.Array
import Mathlib.RingTheory.Nakayama

/-!
# Smooth coordinate charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Pencil.Lens

open PowerSeries Filter Real
open scoped Classical

variable {P : Pencil}

/-- Partition of unity by coefficients on the square. -/
structure Guide (e : P.Lens) where
  B : P.Ray → e.R
  total : ∑ i, B i = 1
  dvd : ∀ i f, f ∈ e.J → e.delta i ∣ B i * f

variable (e : P.Lens)


lemma guide (full : P.IsFull) : Nonempty (Guide e) := by
  let T (i) : Ideal e.R := Submodule.colon (Ideal.span {e.delta i}) e.J
  let I := ⨆ i, T i
  suffices one : 1 ∈ I by
    obtain ⟨B,hB,h⟩ := (Submodule.mem_iSup_iff_exists_finsupp T 1).mp one
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    exact ⟨⟨_, h, fun i f hf ↦
      Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp (hB i) f hf)⟩⟩
  apply e.patch full I
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact le_iSup T i (Submodule.mem_colon.mpr (fun _ _ ↦
      Ideal.mem_span_singleton.mpr (dvd_mul_right ..)))
  intro x
  obtain ⟨i, hi⟩ := e.exists_regular x full
  have fg : Submodule.FG e.J := Submodule.fg_span (Set.finite_range _)
  obtain ⟨b,hb,hb'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := e.center x) fg le_rfl (e.cotangent full x hi)
  refine ⟨b, le_iSup T i (Submodule.mem_colon.mpr (fun f hf ↦
    hb' (Submodule.smul_mem_pointwise_smul f b e.J hf))), ?_⟩
  have h : e.value x x (b - 1) = 0 := hb
  rwa [map_sub, map_one, sub_eq_zero] at h


lemma value_height (f : e.R) :
    ∃ C : ℝ, ∀ x, e.scale x = 1 →
      hgt (e.value x x f) ≤ C * (1 + P.ht x) := by
  have hc (i) : ∃ C : ℝ, ∀ x, e.scale x = 1 →
      hgt (e.c x i) ≤ C * (1 + P.ht x) := by
    refine ⟨P.lLoss + P.very * P.deg, fun x hx ↦ ?_⟩
    rw [c, beam, constant_raw, hx, one_pow, inv_one, one_mul]
    apply (P.uMon_hgt x i).trans
    nlinarith [mul_nonneg P.lLoss_nonneg (P.ht_nonneg' x),
      show (0 : ℝ) ≤ P.very * P.deg by positivity]
  induction f using e.R_induction with
  | right i => exact hc i
  | left i => simpa only [value_left] using hc i
  | scalar a =>
    exact ⟨hgt a, fun x _ ↦ by
      rw [AlgHom.commutes]; exact le_mul_of_one_le_right (hgt_nonneg a)
        (le_add_of_nonneg_right (P.ht_nonneg' x))⟩
  | add f g hf hg =>
    obtain ⟨A,hA⟩ := hf
    obtain ⟨B,hB⟩ := hg
    refine ⟨A+B+log 2, fun x hx ↦ ?_⟩
    rw [map_add, add_mul, add_mul]
    exact (hgt_add_le ..).trans (add_le_add (add_le_add (hA x hx) (hB x hx))
      (le_mul_of_one_le_right (log_nonneg (by norm_num)) (le_add_of_nonneg_right (P.ht_nonneg' x))))
  | mul f g hf hg =>
    obtain ⟨A,hA⟩ := hf
    obtain ⟨B,hB⟩ := hg
    exact ⟨A+B, fun x hx ↦ by
      rw [map_mul, add_mul]
      exact (hgt_mul_le ..).trans (add_le_add (hA x hx) (hB x hx))⟩

namespace Guide

variable {e} (g : Guide e)

def b (x : e.FieldOfView) (i) := e.value x x (g.B i)

lemma total_b (x) : ∑ i, g.b x i = 1 := by
  unfold b; rw [← map_sum, g.total, map_one]

def S (i j) := (g.dvd i _ (e.delta_mem j)).choose

lemma relation (i j) : g.B i * e.delta j = e.delta i * g.S i j :=
  (g.dvd i _ (e.delta_mem j)).choose_spec

lemma local_eq (x i j) :
    e.eval x x (g.B i) * e.T x j = e.T x i * e.eval x x (g.S i j) := by
  rw [← eval_T, ← eval_T, ← map_mul, ← map_mul, relation]

lemma differential (x i j) :
    g.b x i * e.deriv x j = e.deriv x i * e.value x x (g.S i j) := by
  have h := congrArg (coeff 1) (g.local_eq x i j)
  rw [mul_comm]
  simpa only [coeff_one_mul, constant_T, coeff_one_T, constant_eval,
    mul_zero, zero_add, add_zero, b] using h


lemma regular (full : P.IsFull) {x i} (h : g.b x i ≠ 0) : e.deriv x i ≠ 0 := by
  obtain ⟨j,hj⟩ := e.exists_regular x full
  intro he
  exact mul_ne_zero h hj (by rw [g.differential, he, zero_mul])

lemma exists_b (x) : ∃ i, g.b x i ≠ 0 := by
  by_contra! h
  exact one_ne_zero ((g.total_b x).symm.trans (Finset.sum_eq_zero (fun i _ ↦ h i)))

private lemma vec_le {ι : Type} [Fintype ι] (z f : ι → Qbar) (a : Qbar)
    (h : ∀ i, z i = a * f i) :
    (Pole.vecGrowth z).width ≤ ∑ i, hgt (f i) := by
  unfold Pole.vecGrowth; dsimp
  split
  swap
  · simpa using Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ hgt_nonneg (f i))
  have he : (Pole.growth a + ∑ i, (Pole.growth (f i))⁺).width = ∑ i, hgt (f i) := by simp [hgt]
  rw [← he]
  apply Pole.width_le_width
  refine Finset.sup'_le _ _ (fun i hi ↦ ?_)
  have hn : z i ≠ 0 := (Finset.mem_filter.mp hi).2
  rw [h, mul_ne_zero_iff] at hn
  rw [h, Pole.growth_mul hn.1 hn.2]
  exact add_le_add le_rfl ((le_posPart _).trans
    (Finset.single_le_sum (f := fun j ↦ (Pole.growth (f j))⁺) (fun j _ ↦ posPart_nonneg _) (Finset.mem_univ i)))


lemma height (i) :
    ∃ C : ℝ, ∀ x, e.scale x = 1 → g.b x i ≠ 0 →
      P.omegaHt x ≤ C * (1 + P.ht x) := by
  let f (jk : P.Ray × P.Ray) := e.right jk.1 * g.S i jk.2 - e.right jk.2 * g.S i jk.1
  choose C hC using fun jk ↦ e.value_height (f jk)
  refine ⟨∑ jk, C jk, fun x hx hi ↦ ?_⟩
  rw [omegaHt, beta, Pole.width_sub, Pole.width_smul, Finset.sum_mul]
  refine (sub_le_self _ (mul_nonneg (by positivity)
    (Pole.width_nonneg (P.baseGrow_nonneg x)))).trans ?_
  refine (vec_le _ (fun jk ↦ e.value x x (f jk)) (e.deriv x i / g.b x i) ?_).trans
    (Finset.sum_le_sum (fun jk _ ↦ hC jk x hx))
  rintro ⟨j,k⟩
  dsimp only [f]
  rw [e.wr x, hx, one_pow, one_mul, map_sub, map_mul, map_mul,
    value_right, value_right, div_mul_eq_mul_div, eq_div_iff hi]
  linear_combination e.c x j * g.differential x i k -
    e.c x k * g.differential x i j

end Guide
end BSD.P2.Pencil.Lens

namespace BSD.P2.Pencil

theorem IsFull.omegaHt_le {P : Pencil} (h : P.IsFull) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (P.omegaHt x)⁺ ≤ C * (1 + P.ht x) := by
  let g (e : P.Lens) := (e.guide h).some
  choose C hC using fun p : P.Lens × P.Ray ↦ (g p.1).height p.2
  obtain ⟨c,hc⟩ := (Set.finite_range C).bddAbove
  refine ⟨c⁺, posPart_nonneg _, fun x ↦ ?_⟩
  obtain ⟨e,he⟩ : ∃ e : P.Lens, P.uVal x e.edge = 1 := by
    rcases P.y0_cases x with hy|⟨hx,_⟩
    · refine ⟨.y0,(P.uVal_uY x).trans hy⟩
    · refine ⟨.x0,(P.uVal_uX x).trans hx⟩
  let y : e.FieldOfView := ⟨x,by rw [he]; exact one_ne_zero⟩
  obtain ⟨i,hi⟩ := (g e).exists_b y
  have hh := add_nonneg zero_le_one (P.ht_nonneg' x)
  exact max_le ((hC (e,i) y he hi).trans (mul_le_mul_of_nonneg_right
    ((hc (Set.mem_range_self _)).trans (le_posPart _)) hh)) (mul_nonneg (posPart_nonneg _) hh)

end BSD.P2.Pencil

namespace BSD.P2.Pencil.Lens.Guide

open PowerSeries Real
variable {P : Pencil} {e : P.Lens} (g : Guide e)

lemma pick (x : e.FieldOfView) (v : AbsPlace) :
    ∃ i, g.b x i ≠ 0 ∧
      v.abs (g.b x i)⁻¹ ≤ exp (log (Fintype.card P.Ray) * Pole.H (.inl v)) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ v.abs (g.b x j)) Finset.univ_nonempty
  obtain ⟨j,hj⟩ := g.exists_b x
  have hp := (v.abs.pos hj).trans_le (hi j (Finset.mem_univ _))
  refine ⟨i, v.abs.pos_iff.mp hp, ?_⟩
  rw [map_inv₀, ← one_div, div_le_iff₀ hp, ← map_one v.abs, ← g.total_b x]
  rw [Pole.H_inl]
  split
  · rw [mul_one, exp_log (by exact_mod_cast Fintype.card_pos)]
    exact (v.abs.sum_le ..).trans (by simpa using Finset.sum_le_sum hi)
  · rw [mul_zero, exp_zero, one_mul]
    exact AbsPlace.abs_sum_le_of_not_isArch ‹_› hp.le hi

def inv (x : e.FieldOfView) (i) := (e.eval x x (g.B i))⁻¹

def tail (x : e.FieldOfView) (i) := 1 - C (g.b x i) * g.inv x i

variable {x : e.FieldOfView} {i : P.Ray}

lemma mul_inv (hi : g.b x i ≠ 0) :
    e.eval x x (g.B i) * g.inv x i = 1 :=
  PowerSeries.mul_inv_cancel _ hi


lemma inv_eq (hi : g.b x i ≠ 0) :
    g.inv x i = C (g.b x i)⁻¹ * (1 - g.tail x i) := by
  rw [tail, sub_sub_cancel, ← mul_assoc]
  change _ = (C ((g.b x i)⁻¹) * C (g.b x i)) * _
  rw [← map_mul, inv_mul_cancel₀ hi, map_one, one_mul]

/-- A finite alphabet: coordinate differences, plus the tail of the
localized denominator. -/
def glyph (x : e.FieldOfView) (i : P.Ray) : Option P.Ray → Qbar⟦X⟧
  | none => g.tail x i
  | some j => e.T x j

lemma glyph_eq (k : Option P.Ray) :
    ∃ w, ∀ x, g.b x i ≠ 0 →
      g.glyph x i k = e.T x i * (e.eval x x w * g.inv x i * g.inv x i) := by
  cases k with
  | some j =>
    refine ⟨g.S i j * g.B i, fun x hi ↦ ?_⟩
    rw [glyph, map_mul, mul_assoc (e.eval x x _), g.mul_inv hi, mul_one,
      ← mul_assoc, ← g.local_eq]
    rw [mul_comm (e.eval x x _), mul_assoc, g.mul_inv hi, mul_one]
  | none =>
    obtain ⟨f,hf,ef⟩ := e.retract (g.B i)
    obtain ⟨w,hw⟩ := g.dvd i _ hf
    refine ⟨w, fun x hi ↦ ?_⟩
    rw [glyph, ← mul_assoc, ← mul_assoc, ← eval_T, ← map_mul, ← hw, map_mul, map_sub, ef]
    rw [mul_comm (e.eval x x _), mul_assoc _ (e.eval x x _) (g.inv x i), g.mul_inv hi]
    rw [mul_one, sub_mul, g.mul_inv hi]
    rfl

end BSD.P2.Pencil.Lens.Guide

end OAI.NumberTheory.BirchSwinnertonDyer
