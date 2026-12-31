module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Tac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Countable saturation in leakage filtering

Rules for `plateau` with the faint/coarse budgets.
Typical usage:
```
open ADS.Leak.ResPlateau
... := by plateau [deep, faint_bound, coarse_unbound, coarse_strict]
```
(Be careful with polarity and dependent pane quantifiers;
`all_pane` helps replace a pane variable with a hypernatural.)
Also a short helper `overspill_segment`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.ResPlateau

set_option autoImplicit false

public section
noncomputable section

open scoped Ultra.Plateau.Tac

open Ultra RM
variable {A : Type*}

open Filter

theorem overspill_segment {P : Hy ℕ → Prop} (h : Plateau P) (hp : ∀ n : ℕ, P n) :
    ∃ b : Hy ℕ, Near atTop b ∧ ∀ n : Hy ℕ, Ev (n ≤ b) → P n := by
  have k : Plateau (fun b : Hy ℕ => ∀ n : Hy ℕ, Ev (n ≤ b) → P n) :=
    Plateau.all ((by plateau : Plateau
        (fun z : Hy (ℕ × ℕ) => ¬ Ev (z.2 ≤ z.1))).imp (h.pull Prod.snd))
  refine k.overspill (Frequently.of_forall ?_)
  intro b n e
  induction b with
  | zero => exact (h.ev_congr (by simpa using e)).mpr (hp 0)
  | succ b ih =>
    rcases ev_or.mp (e.mono fun i => Nat.lt_or_eq_of_le i) with e|e
    · exact ih (e.mono fun i => Nat.le_of_lt_succ i)
    · exact (h.ev_congr e).mpr (hp _)

variable [Request] [Design] [Scene]

private theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  refine ((log_infinite a).and ha).mono ?_
  intro i hi
  obtain ⟨h, he⟩ := hi
  rw [he]
  calc
    a ≤ Real.log d⁻¹ := by rwa [Real.log_inv]
    _ < d⁻¹ := (Real.log_le_sub_one_of_pos (inv_pos.mpr d_pos)).trans_lt (sub_one_lt _)
    _ < m⁻¹ := (inv_lt_inv₀ d_pos m_pos).mpr (m_lt_M.trans (M_lt_h.trans h_lt_d))

theorem faint_bound (f g : Hy (A → ℝ)) :
    Plateau (fun x : Hy A => f x ≲[faint] g x) := by
  have p : Plateau (fun x : Hy A => ∀ q : ℚ, (0 : ℝ) < q →
      Ev (|f x| ≤ m⁻¹ ^ (q : ℝ) * |g x|)) := by plateau
  refine p.congr fun x => ?_
  rw [huge.bound_subpow_iff]
  refine ⟨fun h ε hε pos => ?_, fun h q hq => h _ (.const _) (.of_forall hq)⟩
  obtain ⟨a, ha⟩ := std_zero_iff.mp hε
  have ha0 : 0 < a :=
    ev_const.mp ((pos.and ha).mono fun z => z.1.trans_eq z.2)
  obtain ⟨q, hq, hqa⟩ := exists_rat_btwn ha0
  refine (((h q hq).and ha).and huge.one_lt).mono ?_
  intro i hi
  exact hi.1.1.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hi.2.le (hqa.le.trans_eq hi.1.2.symm)) (abs_nonneg _))

theorem coarse_strict (f g : Hy (A → ℝ)) :
    Plateau (fun x : Hy A => f x ≺[coarse] g x) := by
  have p : Plateau (fun x : Hy A => ∀ n : ℕ, Ev (m⁻¹ ^ (n : ℝ) * |f x| < |g x|)) := by
    plateau
  refine p.congr fun x => ?_
  rw [huge.strict_poly_iff]
  refine ⟨fun h r hr => ?_, fun h n => h _ (.const _)⟩
  obtain ⟨a, ha⟩ := std_zero_iff.mp hr
  obtain ⟨n, hn⟩ := exists_nat_gt a
  refine (((h n).and ha).and huge.one_lt).mono ?_
  intro i hi
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hi.2.le (hi.1.2.trans_le hn.le)) (abs_nonneg _)).trans_lt
    hi.1.1

theorem coarse_unbound (f g : Hy (A → ℝ)) :
    Plateau (fun x : Hy A => ¬ f x ≲[coarse] g x) :=
  coarse_strict g f

theorem not_farArc (s t : Hy (A → ℝ)) :
    Plateau (fun x : Hy A => ¬ FarArc (s x) (t x)) := by
  have p : Plateau (fun x : Hy A => ¬ ∃ q : ℚ, (0 : ℝ) < q ∧
      Ev (d ^ (-(q : ℝ)) ≤ arc (s x) (t x))) := by plateau
  refine p.congr fun x => not_congr ⟨?_, ?_⟩
  · rintro ⟨q, hq, h⟩; exact ⟨_, hq, h⟩
  · rintro ⟨a, ha, h⟩
    obtain ⟨q, hq, hqa⟩ := exists_rat_btwn ha
    exact ⟨q, hq, h.mono fun h =>
      (Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le (neg_le_neg hqa.le)).trans h⟩

/-- Present a pane by a natural number. -/
@[expose] def paneOf [UIdx] (n : ℕ) : Pane :=
  if h : n < paneCount then ⟨n, h⟩ else Classical.arbitrary _

theorem all_pane {P : HPane → Prop} :
    (∀ i, P @i) ↔ ∀ n : Hy ℕ, P (paneOf n) := by
  refine ⟨fun h _ => h _, fun h i => ?_⟩
  have e : ((paneOf i.val) : HPane) = @i := by
    funext j
    simp [paneOf, i.isLt]
  exact e ▸ h i.val

theorem deep {I J : Type} (T : Hy (A → COp I J)) :
    Plateau (fun x : Hy A => Deep (T x)) := by
  unfold Deep
  simp only [all_pane]
  plateau [not_farArc, coarse_strict]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.ResPlateau
