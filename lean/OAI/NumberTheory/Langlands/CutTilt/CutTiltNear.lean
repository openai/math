module

public import OAI.NumberTheory.Langlands.CutTilt
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import Mathlib.Tactic.Linarith

/-!
# Moving the references of a finite tilt

If the total motion (weighted rank distance) is at most ε, the
bonus function changes by at most ε uniformly. Thus so does the
profit function.
-/

public section

namespace OAI.NumberTheory.Langlands.CutTilt

open scoped NNReal

theorem exists_refMap_eq {L M : Type*} (J : CutTilt L) (f : M → L)
    (h : J.Uses (· ∈ Set.range f)) :
    ∃ K : CutTilt M, K.refMap f = J := by
  induction J with
  | nil => exact ⟨[], rfl⟩
  | cons p J ih =>
    rcases p with ⟨w, x⟩
    obtain ⟨⟨y, hy⟩, hJ⟩ := (uses_cons ..).mp h
    obtain ⟨K, hk⟩ := ih hJ
    refine ⟨(w, y) :: K, ?_⟩
    rw [refMap_cons, hk]
    change f y = x at hy
    simp only [hy]

theorem bonus_refMap_eq {L M : Type*} [Lattice L] [Ranked L] [Lattice M] [Ranked M]
    (J : CutTilt L) (f : L → M) (x : L) (y : M)
    (h : J.Uses (fun p => rk (y ⊓ f p) = rk (x ⊓ p))) :
    (J.refMap f).bonus y = J.bonus x := by
  induction J with
  | nil => simp
  | cons p J ih =>
    obtain ⟨hp, hJ⟩ := (uses_cons ..).mp h
    rw [refMap_cons, bonus_cons, bonus_cons, ih hJ]
    exact congrArg (fun r => (p.1 : ℝ) * r + bonus J x) hp

section

variable {L M : Type*} [Lattice L] [Ranked L]

/-- Same weights, total weighted motion at most ε. -/
inductive Near : CutTilt L → CutTilt L → ℝ → Prop where
  | nil {ε} (h : 0 ≤ ε) : Near [] [] ε
  | cons {J K : CutTilt L} {δ} (h : Near J K δ)
      {w : ℝ≥0} {x y : L} {ε} (le : w * rdist x y + δ ≤ ε) :
      Near ((w, x) :: J) ((w, y) :: K) ε

namespace Near

variable {J K : CutTilt L} {ε : ℝ}

theorem nonneg (h : Near J K ε) : 0 ≤ ε := by
  induction h with
  | nil h => exact h
  | cons h le ih =>
    exact (add_nonneg (mul_nonneg (NNReal.coe_nonneg _) (rdist_nonneg ..)) ih).trans le

theorem mono (h : Near J K ε) {δ} (hεδ : ε ≤ δ) : Near J K δ := by
  cases h with
  | nil h => exact .nil (h.trans hεδ)
  | cons h le => exact .cons h (le.trans hεδ)

theorem refl (J : CutTilt L) : Near J J 0 := by
  induction J with
  | nil => exact .nil le_rfl
  | cons _ _ ih => exact .cons ih (by simp)

theorem symm (h : Near J K ε) : Near K J ε := by
  induction h with
  | nil h => exact .nil h
  | cons _ le ih => exact .cons ih (by rwa [rdist_comm])

theorem append (h : Near J K ε) {J' K' : CutTilt L} {δ} (h' : Near J' K' δ) :
    Near (J ++ J') (K ++ K') (ε + δ) := by
  induction h with
  | nil h => exact h'.mono (le_add_of_nonneg_left h)
  | cons _ le ih =>
    rw [List.cons_append, List.cons_append]
    exact .cons ih (by rw [← add_assoc]; exact add_le_add le le_rfl)

theorem map [Lattice M] [Ranked M] (h : Near J K ε)
    (f : L → M) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x y, rdist (f x) (f y) ≤ rdist x y * c) :
    Near (J.refMap f) (K.refMap f) (ε * c) := by
  induction h with
  | nil h => exact .nil (mul_nonneg h hc)
  | cons _ le ih =>
    refine .cons ih (le_trans ?_ (mul_le_mul_of_nonneg_right le hc))
    rw [add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf _ _) (NNReal.coe_nonneg _)) le_rfl

theorem isometry [Lattice M] [Ranked M] (h : Near J K ε)
    (f : L → M) (hf : ∀ x y, rdist (f x) (f y) = rdist x y) :
    Near (J.refMap f) (K.refMap f) ε := by
  simpa only [mul_one] using h.map f zero_le_one (by intro x y; rw [hf, mul_one])

private theorem inter_le (z x y : L) :
    rk (z ⊓ x) - rk (z ⊓ y) ≤ rdist x y := by
  refine (le_abs_self _).trans ((abs_rk_sub_le_rdist ..).trans ?_)
  have h := rdist_sup_add_rdist_inf z x z y
  rw [rdist_self, zero_add] at h
  exact (le_add_of_nonneg_left (rdist_nonneg ..)).trans h

theorem bonus_sub_le (h : Near J K ε) (z : L) :
    J.bonus z - K.bonus z ≤ ε := by
  induction h with
  | nil h => rwa [sub_self]
  | cons _ le ih =>
    rw [bonus_cons, bonus_cons, add_sub_add_comm, ← mul_sub]
    exact (add_le_add (mul_le_mul_of_nonneg_left (inter_le ..) (NNReal.coe_nonneg _)) ih).trans le

theorem abs_bonus_sub_le (h : Near J K ε) (z : L) :
    |J.bonus z - K.bonus z| ≤ ε :=
  abs_sub_le_iff.mpr ⟨h.bonus_sub_le z, h.symm.bonus_sub_le z⟩

end Near

variable [MetricSpace L] [RankMetric L]

theorem exists_near_map (J : CutTilt L) (f : M → L)
    (h : J.Uses (· ∈ closure (Set.range f))) {ε : ℝ} (he : 0 < ε) :
    ∃ K : CutTilt M, J.Near (K.refMap f) ε := by
  induction J generalizing ε with
  | nil => exact ⟨[], .nil he.le⟩
  | cons p J ih =>
    rcases p with ⟨w, x⟩
    obtain ⟨hx, hJ⟩ := (uses_cons ..).mp h
    obtain ⟨K, hk⟩ := ih hJ (half_pos he)
    have hw : 0 < (w : ℝ) + 1 := add_pos_of_nonneg_of_pos w.2 zero_lt_one
    obtain ⟨_, ⟨y, rfl⟩, hyd⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / (w + 1))
      (div_pos (half_pos he) hw)
    change dist x (f y) < _ at hyd
    rw [dist_eq_rdist, lt_div_iff₀ hw] at hyd
    refine ⟨(w, y) :: K, .cons hk ?_⟩
    change (w : ℝ) * rdist x (f y) + ε / 2 ≤ ε
    linarith only [hyd, rdist_nonneg x (f y)]

theorem exists_near_uses (J : CutTilt L) (s : Set L)
    (h : J.Uses (· ∈ closure s)) {ε : ℝ} (he : 0 < ε) :
    ∃ K, J.Near K ε ∧ K.Uses (· ∈ s) := by
  obtain ⟨K, hk⟩ := J.exists_near_map ((↑) : s → L) (by simpa) he
  exact ⟨_, hk, (uses_refMap ..).2 fun p _ => p.2.property⟩

end

namespace Near

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {J K : CutTilt L} {ε : ℝ}

theorem profit_sub_le (h : Near J K ε) (D : Degree L) (t : ℝ) :
    (D + J.degree).profit t - (D + K.degree).profit t ≤ ε := by
  rw [sub_le_iff_le_add']
  refine Degree.profit_le _ fun x => ?_
  rw [EReal.coe_add]
  refine le_trans ?_ (add_le_add ((D + K.degree).net_le_profit t x) le_rfl)
  rw [Degree.net, Degree.net, Degree.add_apply, Degree.add_apply, degree_apply, degree_apply,
    sub_eq_add_neg, sub_eq_add_neg, add_right_comm _ (-_), add_assoc (D x) _ (ε : EReal),
    ← EReal.coe_add]
  exact add_le_add (add_le_add le_rfl
    (EReal.coe_le_coe_iff.mpr (sub_le_iff_le_add'.mp (h.bonus_sub_le x)))) le_rfl

theorem abs_profit_sub_le (h : Near J K ε) (D : Degree L) (t : ℝ) :
    |(D + J.degree).profit t - (D + K.degree).profit t| ≤ ε :=
  abs_sub_le_iff.mpr ⟨h.profit_sub_le D t, h.symm.profit_sub_le D t⟩

end Near
end OAI.NumberTheory.Langlands.CutTilt
