module
public import OAI.NumberTheory.BSD.C02.Model.Local
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.BSD.C02.Model.Cell

/-!
# Active frequency cells for a band
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open Filter RankCircuits Real

variable {p : Nat.Primes} {I I' : Band} {j j' : ℤ} {r : ℝ}

private lemma one_lt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt

private lemma ppos (p : Nat.Primes) : 0 < (p.val : ℝ) := one_pos.trans (one_lt p)

lemma band_ell_lt_log (p : Nat.Primes) (I : Band) : I.ell < Real.log p.val :=
  I.ell_le.trans_lt (((by norm_num : (0.54 : ℝ) < 0.6931471803).trans log_two_gt_d9).trans_le
    (Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le)))

lemma active_iff (hr : 0 < r) :
    Active p I j r ↔ -((j:ℝ) * Real.log p.val + Real.log r) ∈ I.Ioc := by
  have a := zpow_pos (ppos p) j
  have b := mul_pos a hr
  rw [Active, Set.mem_Ico, ← Real.log_le_log_iff (inv_pos.mpr I.upper_pos) b,
    ← Real.log_lt_log_iff b (inv_pos.mpr I.lower_pos),
    Real.log_inv, Real.log_inv, I.log_upper, I.log_lower,
    Real.log_mul a.ne' hr.ne', Real.log_zpow, and_comm, ← lt_neg, ← neg_le]
  rfl

lemma Active.pos (h : Active p I j r) : 0 < r :=
  pos_of_mul_pos_right ((inv_pos.mpr I.upper_pos).trans_le h.1) (zpow_pos (ppos p) j).le

lemma Active.mono (h : Active p I j r) (hle : I ≤ I') : Active p I' j r :=
  (active_iff h.pos).mpr <| (Band.Ioc_subset.mpr hle) <| (active_iff h.pos).mp h

lemma Active.unique (h : Active p I j r) (h' : Active p I j' r) : j = j' := by
  have e := (active_iff h.pos).mp h
  have e' := (active_iff h'.pos).mp h'
  have hp := Real.log_pos (one_lt p)
  have b := band_ell_lt_log p I
  unfold Band.ell at b
  have dj : (j:ℝ) < j' + 1 := by
    rw [← mul_lt_mul_iff_left₀ hp]
    linarith [e.1, e'.2]
  have dj' : (j':ℝ) < j + 1 := by
    rw [← mul_lt_mul_iff_left₀ hp]
    linarith [e.2, e'.1]
  norm_cast at dj dj'
  omega

lemma Active.shift (h : Active p I j r) (i : ℤ) :
    Active p (I.shift (i * Real.log p.val)) (j - i) r := by
  rw [active_iff h.pos, Band.Ioc, Set.mem_Ioc, Band.shift_lo, Band.shift_hi, Int.cast_sub]
  have t := (active_iff h.pos).mp h
  exact ⟨by linarith [t.1], by linarith [t.2]⟩

lemma Active.not_apart (h : Active p I j r) (h' : Active p I' j r) : ¬ I.Apart I' :=
  fun e => Set.disjoint_left.mp (Band.disjoint_Ioc.mpr e)
    ((active_iff h.pos).mp h) ((active_iff h'.pos).mp h')

lemma active_parts {s : Finset Band} (hs : Band.Parts s I.lo I.hi) :
    Active p I j r ↔ ∃ I' ∈ s, Active p I' j r := by
  constructor
  · intro h
    have t := (active_iff h.pos).mp h
    rw [Band.Ioc, ← hs.cover] at t
    obtain ⟨I', hI', e⟩ := Set.mem_iUnion₂.mp t
    exact ⟨I', hI', (active_iff h.pos).mpr e⟩
  · rintro ⟨I', hI', e⟩
    exact e.mono (hs.sub hI')

/-- Only finitely many shifts are active (for the given band). -/
lemma finite_active (p : Nat.Primes) (I : Band) :
    {j | ∃ r ∈ Set.Icc 1 (p.val : ℝ), Active p I j r}.Finite := by
  obtain ⟨a, ha⟩ := exists_int_lt ((-I.hi - Real.log p.val) / Real.log p.val)
  obtain ⟨b, hb⟩ := exists_int_gt (-I.lo / Real.log p.val)
  refine (Set.finite_Ioo a b).subset ?_
  rintro j ⟨r, hr, h⟩
  have hp := Real.log_pos (one_lt p)
  rw [lt_div_iff₀ hp] at ha
  rw [div_lt_iff₀ hp] at hb
  have t := (active_iff h.pos).mp h
  constructor
  · rw [← Int.cast_lt (R := ℝ), ← mul_lt_mul_iff_left₀ hp]
    linarith [t.2, Real.log_le_log h.pos hr.2]
  · rw [← Int.cast_lt (R := ℝ), ← mul_lt_mul_iff_left₀ hp]
    linarith [t.1, Real.log_nonneg hr.1]

namespace Tower

variable {F K : NF} {v : K.Pl} (T : Tower v)

lemma eventually_active_le (I : Band) :
    ∀ᶠ n in divF, ∀ (c : Cell n) j,
      Active v.1 I j (c.left v.1) → j ≤ (T.P n).J := by
  obtain ⟨j, hj⟩ := (finite_active v.1 I).bddAbove
  filter_upwards [T.tendsto_J.eventually (eventually_ge_atTop j)] with n hn c k hk
  exact (hj ⟨_, Set.Ico_subset_Icc_self (c.left_mem v.1), hk⟩).trans hn

variable (leF : F ≤ K) (B : Box) (A : Finset F.Gal) {n : ℕ+} (c : Cell n)

lemma slotβ_of_active {j : WPrism.Shift (T.P n).J}
    (h : Active v.1 B.band j.val (c.left v.1)) :
    T.slotβ leF B A n c = ∏ σ ∈ A, (T.packet n leF).β (j, σ) := by
  rw [slotβ]
  split
  · rename_i e
    rw [show e.choose = j from Subtype.ext (e.choose_spec.unique h)]
  · rename_i e
    exact (e ⟨j, h⟩).elim

lemma slotβ_of_inactive
    (h : ¬ ∃ j : WPrism.Shift (T.P n).J, Active v.1 B.band j.val (c.left v.1)) :
    T.slotβ leF B A n c = 1 := by rw [slotβ, dite_eq_right h]

lemma slotIdeal_of_inactive (D : ℝ)
    (h : ¬ ∃ j : WPrism.Shift (T.P n).J, Active v.1 B.band j.val (c.left v.1)) :
    T.slotIdeal leF B A D n c = ⊤ := by
  rw [slotIdeal, slotβ_of_inactive _ _ _ _ _ h, one_pow, Ideal.eq_top_iff_one]
  exact Ideal.subset_span (Set.mem_insert ..)

end Tower
end OAI.NumberTheory.BSD.C02
