module

public import OAI.NumberTheory.ShaFiniteness.Edge.Bound
public import OAI.NumberTheory.ShaFiniteness.Flags.Canonical

/-! Transporting distances and exponential bounds through a partial price rule. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Edge
open scoped BigOperators

variable {M : Type*} [RankLat M] {R : Type*} [Fintype R]

structure Tariff (q : (R → F M) → F M → Prop) : Prop where
  mean {x y} : q x y → len y = 𝔼 r, len (x r)
  mono {x y x' y'} : q x y → q x' y' → (∀ r, x r ≤ x' r) → y ≤ y'
  shift {x y} : q x y → ∀ t, q (fun r => shift (x r) t) (shift y t)
  sup {x y x' y'} : q x y → q x' y' → ∃ z, q (fun r => x r ⊔ x' r) z

namespace Tariff
variable {q : (R → F M) → F M → Prop} (T : Tariff q)
  {x x' : R → F M} {y y' : F M}
include T


theorem unique (h : q x y) (k : q x y') : y = y' :=
  le_antisymm (T.mono h k fun _ => le_rfl) (T.mono k h fun _ => le_rfl)

theorem sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x : ι → R → F M} {y : ι → F M} (h : ∀ i ∈ s, q (x i) (y i)) :
    ∃ z, q (fun r => s.sup' hs (fun i => x i r)) z := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using (show ∃ z, q (x i) z from ⟨_, h i (by simp)⟩)
  | cons i s hi hs ih =>
    obtain ⟨z, hz⟩ := ih (fun j hj => h j (by simpa using Or.inr hj))
    simpa only [Finset.sup'_cons hs] using T.sup (h i (by simp)) hz

theorem gap_le (h : q x y) (k : q x' y') :
    gap y y' ≤ 𝔼 r, gap (x r) (x' r) := by
  obtain ⟨z, hz⟩ := T.sup h k
  simp only [gap_eq_sup, Finset.expect_sub_distrib]
  rw [← T.mean k, ← T.mean hz]
  exact sub_le_sub (len_mono (sup_le (T.mono h hz fun _ => le_sup_left)
    (T.mono k hz fun _ => le_sup_right))) le_rfl

theorem call_le (h : q x y) (k : q x' y') (s : ℝ) :
    call y y' s ≤ 𝔼 r, call (x r) (x' r) s := by
  simp only [call_left]
  exact T.gap_le (T.shift k _) h

open MeasureTheory

omit T in
private theorem avg {μ : Measure ℝ} {f : R → ℝ → ℝ} {a : R → ℝ}
    (h : ∀ r, Bill μ (f r) (a r)) :
    Bill μ (fun s => 𝔼 r, f r s) (𝔼 r, a r) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (Bill.sum h).scale (by positivity)

theorem dist_sq_le (h : q x y) (k : q x' y') :
    dist y y'^2 ≤ 𝔼 r, dist (x r) (x' r) ^ 2 := by
  simp only [← area_bt, area, ← Finset.mul_expect]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have b := avg (f := fun r => call (x r) (x' r) + call (x' r) (x r))
    (fun r => ⟨(integrableOn_call (x r) (x' r) 0).add
      (integrableOn_call (x' r) (x r) _), le_rfl⟩)
  refine b.bound.trans' ?_
  refine integral_mono ((integrableOn_call _ _ _).add (integrableOn_call _ _ _))
    b.int (fun s => ?_)
  simp only [Pi.add_apply, Finset.expect_add_distrib]
  exact add_le_add (T.call_le h k s) (T.call_le k h s)

variable [Nonempty R]

theorem bnd {t a b : ℝ} (h : q x y) (k : q x' y') (pos : 0 < t)
    (cost : ∀ r, Bnd (dil t (x r)) (dil t (x' r)) a b) :
    Bnd (dil t y) (dil t y') a b := by
  have c := avg (fun r => (cost r).bill)
  rw [Finset.expect_const Finset.univ_nonempty] at c
  refine (Bnd.bill_iff (cost (Classical.arbitrary R)).pos).mpr
    (c.mono (tent_meas ..) (tent_nonneg _ _ _ _) (fun s => ?_))
  simp only [tent, ← Finset.mul_expect]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← mul_div_cancel₀ (a * s + b) pos.ne']
  simp only [call_dil _ _ pos.le, ← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (T.call_le h k _) pos.le
end Tariff
end OAI.NumberTheory.BSD.RADCOM.C14
