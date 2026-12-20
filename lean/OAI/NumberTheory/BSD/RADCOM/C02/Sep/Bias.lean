module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Leads
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Calibration

/-!
# Stacking tests with biased multiplicities

Charge the entropy loss only over distinct labels by grouping copies:
repetition itself costs nothing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep
open QBox OAI.NumberTheory.HeckeWeil G T Real

namespace Fare
variable (f : Fare) {I : Type} [Fintype I] {E : Type}

lemma rcard_sum (A : I → Type) [∀ i, Finite (A i)] :
    rcard (Σ i, A i) = ∑ i, rcard (A i) := by
  let := fun i => Fintype.ofFinite (A i)
  simp [rcard, Nat.card_eq_fintype_card]

private lemma spread_entropy {y : ℝ} (m w : I → ℝ) (z : ℝ)
    (h : y = ∑ i, m i) :
    ((∑ i, m i * w i) + z * (y * log y - ∑ i, m i * log (m i))) =
      ∑ i, m i * (w i + z * (log y - log (m i))) := by
  rw [show y * log y = ∑ i, m i * log y by rw [← Finset.sum_mul, ← h],
    ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {A : Type}

private lemma stack_iso (x : I → QBox A E) (n : I → Slots) :
    (stack (Σ i, n i) (fun p => x p.1)).Iso
      (pile fun i => (x i).repeatOn (n i)) (.sigmaProdDistrib ..) (.refl _) := by
  refine ⟨Equiv.sigmaAssoc (fun i _ => (x i).C), fun _ => rfl, ?_⟩
  rintro ⟨⟨i,j⟩,c⟩ ⟨⟨i',j'⟩,a⟩ b
  by_cases h : i' = i
  · subst i'; simp [QBox.stack, Equiv.sigmaAssoc, pile, repeatOn]
    split_ifs with he; all_goals first | rfl | (cases he; contradiction) | (subst j'; contradiction)
  · simp [QBox.stack, Equiv.sigmaAssoc, pile, h]
    exact fun he => (h he).elim

lemma w_bias [Price.ScoreRules] [WidthRules] [VolAPI]
    [Nonempty I] [Finite A] [Nonempty A] [Finite E]
    {x : I → QBox A E} (hx : ∀ i, (x i).Full) (n : I → Slots) :
    rcard (Σ i, n i) * f.w (stack (Σ i, n i) (fun p => x p.1)) ≤
      (∑ i, rcard (n i) * f.w (x i)) +
      f.h / 2 * (rcard (Σ i, n i) * log (rcard (Σ i, n i)) -
        ∑ i, rcard (n i) * log (rcard (n i))) := by
  have hi (i) : rcard (n i × A) = rcard (n i) * rcard A := by simp [rcard]
  have h : rcard (Σ i, n i × A) = rcard (Σ i, n i) * rcard A := by
    rw [rcard_sum, rcard_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => hi _)
  have ha := rcard_pos A
  rw [spread_entropy (fun i => rcard (n i)) (fun i => f.w (x i)) _ (rcard_sum _),
    f.w_iso (stack_iso x n), ← mul_le_mul_iff_right₀ ha, ← mul_assoc, mul_comm (rcard A), ← h,
    Finset.mul_sum]
  have hx' := fun i => (hx i).repeatOn (n i)
  inhabit I
  have : Nonempty (Σ i, n i × A) := ⟨⟨default, Classical.ofNonempty⟩⟩
  have : Nonempty (Σ i, n i) := ⟨⟨default, Classical.ofNonempty⟩⟩
  refine (mul_le_mul_of_nonneg_left (f.w_pile_blocks hx') (rcard_pos _).le).trans ?_
  rw [f.w_blocks hx', spread_entropy (fun i => rcard (n i × A))
    (fun i => f.w ((x i).repeatOn (n i))) _ (rcard_sum _)]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [hi, h, f.w_repeat (hx i),
      log_mul (rcard_pos _).ne' ha.ne', log_mul (rcard_pos _).ne' ha.ne']
    ring)

end Fare

namespace Plan
open Fare
variable (r : Plan)

abbrev Label := Option (Menu r.p)

def copies : r.Label → Slots
  | none => Hall.fins r.L
  | some _ => Slots.of Unit

abbrev sheets : Slots where
  idx := Σ i, r.copies i
  ne := ⟨⟨none, Classical.ofNonempty⟩⟩

lemma copies_none : rcard (r.copies none) = r.L := by
  change rcard (Fin r.L) = _
  simp [rcard]

lemma copies_some (i) : rcard (r.copies (some i)) = 1 := by
  change rcard Unit = _
  simp [rcard]

lemma sheets_total : rcard r.sheets = r.L + r.N := by
  rw [show r.sheets.idx = (Σ i, r.copies i) from rfl, rcard_sum,
    Fintype.sum_option, copies_none]
  simp [copies_some, N, count]

lemma sheets_card : (Fintype.card r.sheets : ℝ) = r.L + r.N := by
  rw [← sheets_total, rcard, Nat.card_eq_fintype_card]

def tally (v : r.Label → ℝ) : ℝ := ∑ p : r.sheets, v p.1

lemma tally_weight (v) : r.tally v = ∑ i, rcard (r.copies i) * v i := by
  unfold tally; change ∑ p : (Σ i, r.copies i), v p.1 = _
  simp [Fintype.sum_sigma, rcard, Nat.card_eq_fintype_card]

private lemma tally_bound (v : r.Label → ℝ) (a : ℝ) (h : ∀ i, v (some i) ≤ a) :
    r.tally v ≤ r.L * v none + r.N * a := by
  rw [tally_weight, Fintype.sum_option, copies_none]
  simp only [copies_some, one_mul, add_le_add_iff_left]
  simpa [N,count] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

lemma tally_compare (v w : r.Label → ℝ) (h : ∀ i, w i ≤ v i)
    (ht : r.tally v ≤ r.tally w + r.ρ) (i : r.Label) :
    v i ≤ w i + r.ρ := by
  rw [← sub_le_iff_le_add']
  exact le_trans (by
    unfold tally; rw [← Finset.sum_sub_distrib]
    exact Finset.single_le_sum (f := fun p : r.sheets => v p.1 - w p.1)
      (fun _ _ => sub_nonneg.mpr (h _)) (Finset.mem_univ ⟨i, Classical.ofNonempty⟩)
  ) (sub_le_iff_le_add'.mpr ht)

private lemma log_cost (L N : ℝ) (hl : 0 < L) (hn : 0 ≤ N) :
    (L+N) * log (L+N) - L * log L ≤ N * (1 + log (L+N)) := by
  have h := log_le_sub_one_of_pos (show 0 < (L+N)/L by positivity)
  rw [log_div (by positivity) hl.ne'] at h
  linear_combination L*h + div_mul_cancel₀ (L+N) hl.ne'

lemma w_stack [Price.ScoreRules] [WidthRules] [VolAPI]
    {A E : Type} [Finite A] [Nonempty A] [Finite E]
    {x : r.Label → QBox A E} (hx : ∀ i, (x i).Full)
    {f : Fare} (hf : f.h = r.h) :
    (r.L + r.N) * f.w (QBox.stack r.sheets (fun p => x p.1)) ≤
      r.tally (fun i => f.w (x i)) + r.ρ := by
  rw [← sheets_total, tally_weight]
  refine (f.w_bias hx r.copies).trans (add_le_add le_rfl ?_)
  rw [show rcard (Σ i, r.copies i) = _ from sheets_total r, hf,
    Fintype.sum_option, copies_none]
  simp only [copies_some, log_one, mul_zero, Finset.sum_const_zero, add_zero]
  have := r.L_one
  have := r.h_pos
  refine (mul_le_mul_of_nonneg_left (log_cost _ _ (by positivity) r.N_nn)
    (by positivity)).trans ?_
  rw [← mul_assoc]
  exact r.fine

lemma tally_decay (v : r.Label → ℝ) (h : ∀ i, v (some i) ≤ 100)
    {q : ℝ} (hq : -1 ≤ q) (hq' : q ≤ r.M)
    (hv : (2+q)^4 * v none ≤ 1e-9)
    {w : ℝ} (hw : (r.L + r.N) * w ≤ r.tally v + r.ρ) :
    (2+q)^4 * w ≤ 1e-8 := by
  have hn := r.N_nn
  have hl : 0 < (r.L : ℝ) := zero_lt_one.trans_le r.L_one
  rw [← mul_le_mul_iff_right₀ (show 0 < r.L + r.N by positivity)]
  have hb : (2+q)^4 * (100*r.N + r.ρ) ≤ r.L * (1e-9 : ℝ) := by
    refine le_trans ?_ r.reserve
    have := r.ρ_pos
    have : 0 ≤ 2+q := by linarith
    gcongr
    linarith [r.ρ_small]
  linear_combination (2+q)^4 * hw + (2+q)^4 * r.tally_bound v _ h +
    (r.L:ℝ) * hv + hb + 1e-8 * hn + 8e-9 * hl.le

lemma tally_apart (v : r.Label → ℝ) (h : ∀ i, v (some i) ≤ (2*r.M)^2)
    (hv : (r.L + r.N) * (0.2 : ℝ)^2 ≤ r.tally v) :
    (0.19 : ℝ)^2 ≤ v none := by
  have hn := r.N_nn
  have hl : 0 < (r.L : ℝ) := zero_lt_one.trans_le r.L_one
  have hm := r.M_pos
  have hb : r.N * (2*r.M)^2 ≤ r.L * (1e-9 : ℝ) := by
    refine le_trans ?_ r.reserve
    rw [mul_comm, show (2+r.M)^4 = ((2+r.M)^2)^2 from by ring]
    apply mul_le_mul _ _ hn (sq_nonneg _)
    · gcongr 1; nlinarith
    · linarith
  rw [← mul_le_mul_iff_right₀ hl]
  linarith [r.tally_bound v _ h]

end Plan
end OAI.NumberTheory.BSD.RADCOM.Sep
