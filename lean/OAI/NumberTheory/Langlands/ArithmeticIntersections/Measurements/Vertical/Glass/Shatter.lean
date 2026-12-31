module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass.Pane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Tame

/-!
Expand a polynomial in bank variables and bill removed powers via the
difference of endpoint scores.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass

open OC Oscillator Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {N L : Type}

open MvPolynomial

/-- Shared also for splitting exponents into blocks and residues. -/
theorem bound_piece {σ : Type} {Q : Poly p σ}
    {E : IntermediateField ℚ_[p] (QpBar p)} {n : ℕ} (h : PolyBound E n Q)
    {d : σ →₀ ℕ} (hd : d ∈ Q.support) {r} (hr : r ≤ d) :
    PolyBound E n (monomial r (Q.coeff d)) := by
  refine ⟨?_, gauss_monomial ?_, ?_⟩
  · refine (totalDegree_monomial_le ..).trans ((le_trans ?_ (le_totalDegree hd)).trans h.degree)
    refine (Finset.sum_le_sum (fun o _ ↦ hr o)).trans (Finset.sum_le_sum_of_subset ?_)
    intro o ho
    simpa using ne_of_gt ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ho)).trans_le (hr o))
  · simpa using h.gauss d
  · exact defined_monomial (h.defined d)

namespace Pane

variable (P : Pane) (M : Osc p L)

def Moves (a b d : Ix) : Prop :=
  ∀ o ∈ P.bank, if (M.port o).rowFirst = P.low then b o + d o = a o else b o = a o + d o

def rest (d : Ix) := put P.bank d 0

theorem rest_add (d) : P.rest d + keep P.bank d = d := by
  ext o
  by_cases ho : o ∈ P.bank <;> simp [rest,ho]

theorem rest_le (d) : P.rest d ≤ d :=
  fun o ↦ le_of_le_of_eq (Nat.le_add_right _ _) (DFunLike.congr_fun (P.rest_add d) o)

open Classical

def shard (a b : Ix) (Q : Poly p Var) :=
  ∑ d ∈ Q.support.filter (P.Moves M a b), monomial (P.rest d) (Q.coeff d)

theorem tame_shard {C : s.ι → Set (Poly p Var)} (h : Tame s C) :
    Tame s (fun i ↦ {q | ∃ a b Q, Q ∈ C i ∧ q = P.shard M a b Q}) := by
  obtain ⟨n,hn⟩ := h.bound.exists
  apply tame_of_bound n
  filter_upwards [hn] with E hE
  filter_upwards [hE] with i hi
  rintro _ ⟨a,b,Q,hQ,rfl⟩
  exact bound_sum fun d hd ↦ bound_piece (hi Q hQ) (Finset.mem_filter.mp hd).1 (P.rest_le d)

theorem shard_uses (a b) {S : Set Var} {Q : Poly p Var}
    (h : Uses Q (S ∪ P.bank)) : Uses (P.shard M a b Q) S := by
  apply uses_sum
  intro d hd
  apply uses_monomial
  intro o ho
  rw [Finset.mem_coe, Finsupp.mem_support_iff, rest, put_apply] at ho
  split at ho
  · exact (ho rfl).elim
  · exact (h.support (Finset.mem_filter.mp hd).1 (Finsupp.mem_support_iff.mpr ho)).resolve_right ‹_›

/-- Weight the endpoint variables more highly than their defaults if desired,
never more than what a uniform score difference can pay for. -/
structure Budget (d : Penalty) (w : Var → ℝ) : Prop where
  away : ∀ o ∉ P.bank, w o = M.base o
  row : ∀ o ∈ P.bank, (M.port o).rowFirst = P.low → w o ≤ (M.port o).bRow
  power : ∀ o ∈ P.bank, (M.port o).rowFirst ≠ P.low →
      w o ≤ (M.port o).bPower ∧ (d o ≠ none → w o ≤ (M.port o).base)

theorem Budget.base (d : Penalty) (hm : M.Valid) (h : P.bank ⊆ M.dom) :
    P.Budget M d M.base where
  away _ _ := rfl
  row o ho _ := by have := (hm.good o (h ho)).row; unfold Osc.base; linarith
  power o ho _ := ⟨by have := (hm.good o (h ho)).power; unfold Osc.base; linarith,
    fun _ ↦ le_rfl⟩

theorem port_score (r : Port) (d low) :
    r.score d low = if r.rowFirst = low then r.rowScore else r.powerScore d := by
  cases low <;> cases h : r.rowFirst <;> simp [Port.score,Port.inScore,Port.outScore,h]

private theorem power_ge (r : Port) (d : Option ℕ) (w x y : ℝ) (hxy : x ≤ y)
    (h : w ≤ r.bPower) (h' : d ≠ none → w ≤ r.base) :
    w * (y-x) ≤ r.powerScore d y - r.powerScore d x := by
  cases d with
  | none =>
    simp only [Port.powerScore, ← mul_sub]
    exact mul_le_mul_of_nonneg_right h (by linarith)
  | some n =>
    have h₁ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr
      (min_le_min_left (n : ℝ) hxy))
    rw [min_comm _ x, min_comm _ y] at h₁
    have h₂ : x - min x (n : ℝ) ≤ y - min y (n : ℝ) := by
      simp only [min_def]; split_ifs <;> linarith
    simp only [Port.powerScore]
    linarith [mul_le_mul_of_nonneg_right (h' (by simp)) (sub_nonneg.mpr h₂)]

variable {P M} {d : Penalty} {w : Var → ℝ}

private theorem moves_unit (h : P.Budget M d w)
    (f : Frame s) (i) {a b t} (ht : P.Moves M a b t) (o) (ho : o ∈ P.bank) :
    (t o : ℝ) * w o ≤
      ((M.port o).score (d o) P.low (f.pos i (b o)) -
        (M.port o).score (d o) P.low (f.pos i (a o))) * f.k i := by
  have hk : 0 < (f.k i : ℝ) := by exact_mod_cast f.k_pos i
  have ha (x y : ℕ) : f.pos i (x+y) = f.pos i x + f.pos i y := by
    simp [Frame.pos, add_div]
  have ht0 : 0 ≤ f.pos i (t o) := by unfold Frame.pos; positivity
  rw [port_score, mul_comm (t o : ℝ), ← div_le_iff₀ hk, mul_div_assoc]
  change w o * f.pos i (t o) ≤ _
  have hh := ht o ho
  split
  · rw [ite_eq_left ‹_›] at hh
    rw [← hh, ha]
    exact (mul_le_mul_of_nonneg_right (h.row o ho ‹_›) ht0).trans
      (by unfold Port.rowScore; exact (by ring : _ = _).le)
  · rw [ite_eq_right ‹_›] at hh
    obtain ⟨h₁,h₂⟩ := h.power o ho ‹_›
    rw [hh, ha]
    simpa using power_ge _ _ _ (f.pos i (a o)) _ (le_add_of_nonneg_right ht0) h₁ h₂

theorem Moves.weight {a b t} (ht : P.Moves M a b t) (h : P.Budget M d w)
    (f : Frame s) (i) :
    weight w t ≤ weight M.base (P.rest t) +
      (P.toll f M d i b - P.toll f M d i a) * f.k i := by
  have he : Oscillator.weight w (P.rest t) = Oscillator.weight M.base (P.rest t) := by
    apply weight_congr
    intro o ho
    apply h.away
    intro hx
    apply Finsupp.mem_support_iff.mp ho
    simp [rest,hx]
  nth_rw 1 [← P.rest_add t]
  rw [weight_add, he]
  have hs : (keep P.bank t).support ⊆ P.bank := by
    intro o ho
    by_contra hx
    exact Finsupp.mem_support_iff.mp ho (by simp [hx])
  rw [add_le_add_iff_left, toll, toll, ← Finset.sum_sub_distrib, Finset.sum_mul,
    Oscillator.weight, Finsupp.sum_of_support_subset _ hs _ (by simp)]
  apply Finset.sum_le_sum
  intro o ho
  rw [keep_apply, ite_eq_left ho]
  exact moves_unit h f i ht o ho

theorem shard_gauss (h : P.Budget M d w) (f : Frame s) (i) {Q : Poly p Var}
    {C : ℝ} (hg : Gauss w Q C) (a b) :
    Gauss M.base (P.shard M a b Q)
      (C - (P.toll f M d i b - P.toll f M d i a) * f.k i) := by
  apply gauss_sum
  intro t ht
  apply gauss_monomial
  exact (hg t).mono (by linarith [(Finset.mem_filter.mp ht).2.weight h f i])

end Pane
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Glass
