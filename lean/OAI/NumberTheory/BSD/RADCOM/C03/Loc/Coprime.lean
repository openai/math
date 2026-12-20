module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Red

/-!
# Coprime places

Their reductions are disjoint.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Place
open Sheet Arr Ob Cut

-- API for strict categories.
set_option linter.unusedSectionVars false

variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B : W.C.Ob} {U : W.C.Cut} {h k : ℝ}

namespace Coprime

@[symm] theorem symm (c : v.Coprime w) : w.Coprime v := by
  intro _ _ p q
  rw [sup_comm, c q p]

theorem sup_mul (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (U : W.C.Cut) :
    v.power h 1 * U ⊔ w.power k 1 * U = U := by
  rw [← sup_mul_cut, c p q, full_one, one_mul]

theorem sup (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (A : W.C.Ob) :
    v.power h A ⊔ w.power k A = A.full := by
  rw [← power_one_mul, ← power_one_mul w, c.sup_mul p q]

theorem crt (c : v.Coprime w) (p : 0 ≤ h) (q : 0 ≤ k) (u : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  rw [ker_reduce, ker_reduce, ← power_one_mul, ← power_one_mul w]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ((c.sup_mul p q U).symm.trans_le ?_)
  exact sup_le_sup
    (le_inf (v.power_one_mul_le ..) (mul_le_mul_right u _))
    (le_inf (w.power_one_mul_le ..) (mul_le_mul_right u _))

theorem eq_zero (c : v.Coprime w) (a : v.Local A) (b : w.Local A) : A = 0 := by
  obtain ⟨h, a⟩ := a
  obtain ⟨k, b⟩ := b
  rw [← full_eq_bot, ← c.sup a.nonneg b.nonneg, a.power, b.power, sup_idem]

theorem iso_incoming (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) :
    (v.incoming h A).Iso := by
  apply W.iso_of_epi (v.incoming_on h A)
  · obtain ⟨k, b⟩ := a
    rw [Epi, tgt_incoming, ← c.sup p b.nonneg, b.power, sup_bot_eq]
    rfl
  · rw [v.eta_incoming p]; wt
  · rw [d_shift, a.tor.r_eq, mul_zero, add_zero]

theorem iso_step (c : v.Coprime w) (le : h ≤ k) (a : w.Local A) :
    (v.step h k A).Iso := by
  rw [step_eq_incoming]
  exact c.iso_incoming (sub_nonneg.mpr le) (a.shift _ _)

theorem iso_outgoing (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) :
    (v.outgoing h A).Iso := by
  rw [outgoing_eq]; exact c.iso_step p a

theorem iso_redArr_step (c : v.Coprime w) (p : 0 ≤ h) {s t} (le : s ≤ t) (A) :
    (v.redArr h (w.step s t A)).Iso := by
  rw [redArr_step]
  exact c.symm.iso_step le (v.local_red p A)

theorem mul_eq_zero (c : v.Coprime w) (a : v.Local A) (b : w.Local B) : A * B = 0 :=
  c.eq_zero (a.mul_right B) (b.mul_left A)

theorem red_eq_zero (c : v.Coprime w) (p : 0 ≤ h) (a : w.Local A) : v.red h A = 0 :=
  c.eq_zero (v.local_red p A) (a.mul_left _)

theorem ne (c : v.Coprime w) : v ≠ w := by
  rintro rfl
  have a := v.local_red (show (0:ℝ) ≤ 1 by norm_num) 1
  have d := v.d_red (h := 1) (by norm_num) W.bundle_one
  rw [c.eq_zero a a, W.d_zero, W.r_one, mul_one, mul_one] at d
  exact v.pos.ne d

end Coprime

theorem coprime_of_disjoint (d : ∀ A, v.Local A → w.Local A → A = 0) : v.Coprime w := by
  intro h k p q
  let U := v.power h 1 ⊔ w.power k 1
  let X : W.C.Ob := 1
  have u : U ≤ X.full := sup_le (v.power_le ..) (w.power_le ..)
  have vz := ((v.killed_quot_iff p u).mpr le_sup_left).isLocal
  have wz := ((w.killed_quot_iff q u).mpr le_sup_right).isLocal
  exact (quot_eq_zero u).mp (d _ vz wz)

private theorem sup_full_any (p : 0 < h) (u : U ≤ (1 : W.C.Ob).full)
    (e : v.power h 1 ⊔ U = (1 : W.C.Ob).full) (q : 0 ≤ k) :
    v.power k 1 ⊔ U = (1 : W.C.Ob).full := by
  have en (n : ℕ) : v.power (n * h) 1 ⊔ U = (1 : W.C.Ob).full := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, power_zero, sup_of_le_left u]
    | succ n ih =>
      apply le_antisymm (sup_le (v.power_le ..) u)
      rw [Nat.cast_succ, add_mul, one_mul, v.power_add (by positivity) p.le]
      refine ih.symm.trans_le ?_
      refine sup_le ?_ le_sup_right
      calc
        v.power (n * h) 1 = v.power (n * h) 1 * (v.power h 1 ⊔ U) := by rw [e, full_one, mul_one]
        _ ≤ _ := by
          rw [mul_sup_cut]
          exact sup_le_sup le_rfl (v.power_one_mul_le ..)
  obtain ⟨n, hn⟩ := exists_nat_gt (k/h)
  exact le_antisymm (sup_le (v.power_le ..) u)
    ((en n).symm.trans_le (sup_le_sup (v.power_anti q ((div_lt_iff₀ p).mp hn).le _) le_rfl))

theorem coprime_of_pos (p : 0 < h) (q : 0 < k)
    (e : v.power h 1 ⊔ w.power k 1 = (1 : W.C.Ob).full) : v.Coprime w := by
  intro h' k' p' q'
  refine sup_full_any p (w.power_le ..) ?_ p'
  rw [sup_comm]
  exact sup_full_any q (v.power_le ..) ((sup_comm ..).trans e) q'

end OAI.NumberTheory.BSD.RADCOM.Coh.Place
