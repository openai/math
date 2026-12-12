module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Base
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice

open Tuning

private def price (n) := load elliptic.choose n * (n+1)

private theorem budget : Budgeted price := by
  have s : Budgeted (fun p : ℕ × ℕ => steps elliptic.choose p.1 p.2) := by
    refine Budgeted.recursion (f := steps elliptic.choose)
      ?_ (fun p => Tuning.next elliptic.choose p.1 p.2.2) ?_ ?_
    · simp only [steps]; fun_prop
    · unfold Tuning.next; fun_prop
    intro; intros; rw [steps]
  have h : Budgeted (load elliptic.choose) :=
    s.comp (g := fun n => ((n+1)^2,n+n+1)) (by fun_prop)
  unfold price
  fun_prop

private theorem afford : ∀ᵂ M, ∀ k : ★ ℝ, Huge k →
    ∃ n : ★ ℕ, Huge n ∧ ☆(↑(price n) ≤ Real.log k ^ (2/5:ℝ)) := by
  eventually M =>
  intro k hk
  suffices ∃ n : ★ ℕ, ∀ i : ℕ,
      (i : ★ ℝ) < n ∧ ☆(↑(price n) ≤ Real.log k ^ (2/5:ℝ)) by
    exact let ⟨n,h⟩ := this; ⟨n,fun i => (h i).1,(h 0).2⟩
  saturate
  intro s
  let c := s.sup id + 1
  let n : ★ ℕ := c
  have lim : Limited (☆(price n) : ★ ℕ) :=
    standard_iff_limited.mp (‡budget n (standard_natCast c))
  have pow : Huge (sLog k ^ (2/5 : ★ ℝ)) := by
    simpa using hk.log.rpow_rat (by norm_num : (0:ℚ)<2/5)
  refine ⟨n,fun i hi => ⟨?_,?_⟩⟩
  · have eq : (n : ★ ℝ) = c := by transfer +zeta; rfl
    rw [eq]
    exact Nat.cast_lt.mpr (Nat.lt_succ_iff.mpr (Finset.le_sup (f := id) hi))
  transfer [lim.lt pow]
  simpa using ‹(price n:ℝ) < _›.le

theorem select [Nonempty Arena] :
    ∀ᵂ M, ∀ k : ★ ℝ, Huge k →
      ∃ n : ★ ℕ, Huge n ∧ ∃ s : ★ ScaleFamily,
        ∀ e, engineK e = k → Cert e n (sheet s e) := by
  eventually M =>
  intro k hk
  obtain ⟨n,hn,h⟩ := ‡afford k hk
  refine ⟨n,hn,?_⟩
  have g := hk elliptic.choose
  have l := hk.log.one_le
  transfer [h,g,l]
  have exists_sheet (e : Engine) : ∃ W : LocalScale e.arena,
      e.k = k → ∃ x, Ellipse e n x ∧ wave x = W := by
    by_cases a : e.k = k
    · subst k
      have p : 0 < rho e := zero_lt_one.trans_le l
      obtain ⟨x,hx⟩ := elliptic.choose_spec e g.le l n (by
        rw [le_div_iff₀ (by positivity),mul_right_comm]
        unfold price at h
        push_cast at h
        rw [localShift]
        exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
          (by rw [← Real.rpow_add p]; norm_num))
      exact ⟨_,fun _ => ⟨x,hx,rfl⟩⟩
    exact ⟨Classical.ofNonempty,fun b => False.elim (a b)⟩
  exact Classical.axiomOfChoice exists_sheet

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
