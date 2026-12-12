module

public import OAI.NumberTheory.ABC.Rational.ListAux

/-!
# From finite lists to Theorem A -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

/-- Reorder an abc triple. -/
theorem reorder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (hcop : a.Coprime b) :
    ∃ t : Triple, t.c = c ∧ t.a * t.b = a * b := by
  rcases le_total a b with h | h
  · exact ⟨⟨a, b, c, ha, h, hab, hcop⟩, rfl, rfl⟩
  · exact ⟨⟨b, a, c, hb, h, (add_comm ..).trans hab, hcop.symm⟩, rfl, mul_comm ..⟩

private theorem one_le_radical (n : ℕ) : 1 ≤ radical n :=
  Nat.succ_le_of_lt (Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- If there is no long finite list, then all exceptional heights are bounded.
Otherwise one could greedily form even an infinite list. -/
private theorem exceptional_bound (hf : Forbidden) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1 - η) * t.H → t.H ≤ B := by
  obtain ⟨P, hP, rfl, _⟩ := Param.choose hη hη'
  by_contra! hu
  have h : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B, hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y, hyR, hyH⟩ := hu (max ((P.k : ℝ) ^ 3) B)
    exact ⟨y, ⟨le_trans (le_max_left ..) hyH.le, hyR⟩, fun t ht =>
      le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hyH.le)⟩
  obtain ⟨t, hbad, hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) h
  exact hf P hP (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

/-- The exceptional heights, if bounded, can be absorbed into one constant.
This is deliberately ineffective; the finite-list argument does not locate
the largest exceptional height. -/
theorem of_forbidden (hf : Forbidden) : Conjecture := by
  intro ε hε
  have hd : 0 < 1 + ε := by positivity
  let η := ε / (1 + ε)
  obtain ⟨B, hB⟩ := exceptional_bound hf (η := η)
    (div_pos hε hd) ((div_le_one hd).mpr (by linarith))
  refine ⟨Real.exp (max B 0), Real.exp_pos _, ?_⟩
  intro a b c ha hb hc hab hcop
  have hr : 1 ≤ (radical (a * b * c) : ℝ) := by exact_mod_cast one_le_radical _
  have hr' : 0 < (radical (a * b * c) : ℝ) := zero_lt_one.trans_le hr
  have hp := Real.rpow_pos_of_pos hr' (1 + ε)
  rw [← Real.log_le_log_iff (by exact_mod_cast hc) (mul_pos (Real.exp_pos _) hp),
      Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, Real.log_rpow hr']
  obtain ⟨t, rfl, ht⟩ := reorder ha hb hab hcop
  rw [← ht] at hr ⊢
  change t.H ≤ max B 0 + (1 + ε) * t.R
  rcases le_total t.R ((1 - η) * t.H) with h | h
  · exact ((hB t h).trans (le_max_left ..)).trans
      (le_add_of_nonneg_right (mul_nonneg hd.le (Real.log_nonneg hr)))
  · calc
      _ = (1 + ε) * ((1 - η) * t.H) := by unfold η; field_simp; ring
      _ ≤ (1 + ε) * t.R := mul_le_mul_of_nonneg_left h hd.le
      _ ≤ _ := le_add_of_nonneg_left (le_max_right ..)

end OAI.NumberTheory.ABC.Rational
