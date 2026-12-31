module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Resort
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure

/-!
# Paying for one interval in a volley

`TrayTariff.item`: applying the Apron solver through successive slots
and **telescoping** its payouts (stress increments), we get
an Item: an actual payout, a leader, the leadership cost,
and — crucially — their discrepancy bound.

All on symbol level, before passing to the sheet.
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField DifferentialLayer Motor
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable {J : ℕ} {lo hi : Node J} {slots : Finset (Slot J)}

/-- Price arithmetic for one interval, with a possible unsold tail.
Sold slots: wavelength squared times

* full stress at leadership price;
* solver error at discrepancy price.

On the tail: full stress at discrepancy price;
only check at the first unsold slot.
-/
def TrayTariff [Scale] (r : Terms J) (slots : Finset (Slot J)) (lo hi : Node J)
    (price discount : ℝ) : Prop :=
  ∃ edge,
    (lo ≤ edge ∧ edge ≤ hi ∧ ∀ i, i ∈ slots ↔ lo < i.succ ∧ i.succ ≤ edge) ∧
    (∀ i ∈ slots,
      -2 * r.w i.castSucc + r.total ≤ price ∧
      -2 * r.w i.castSucc + (-(r.h i)) / 3 ≤ discount) ∧
    (edge < hi → -2 * r.w edge + r.total ≤ discount)

namespace TrayTariff

private lemma tally {M : Type} [AddCommGroup M]
    {R : M → M → Prop} (zero : R 0 0)
    (add : ∀ {a b c d}, R a b → R c d → R (a + c) (b + d))
    {S : Node J → M} {f : Slot J → M}
    (le : lo ≤ hi) (range : ∀ i ∈ slots, lo < i.succ ∧ i.succ ≤ hi)
    (step : ∀ i : Slot J, lo < i.succ → i.succ ≤ hi →
      R (S i.succ - S i.castSucc) (if i ∈ slots then f i else 0)) :
    R (S hi - S lo) (∑ i ∈ slots, f i) := by
  let F n := ∑ i ∈ slots, if i.succ ≤ n then f i else 0
  have start : R (S lo - S lo) (F lo) := by
    rwa [sub_self, show F lo = 0 from Finset.sum_eq_zero fun i h => ite_eq_right (range i h).1.not_ge]
  rw [← show F hi = _ from Finset.sum_congr rfl fun i h => ite_eq_left (range i h).2]
  suffices ∀ n, lo ≤ n → n ≤ hi → R (S n - S lo) (F n) from this hi le le_rfl
  intro n
  induction n using Fin.induction with
  | zero =>
    intro h _
    rwa [← le_antisymm h (Fin.zero_le _)]
  | succ i ih =>
    intro h e
    rcases h.eq_or_lt with eq | lt
    · rwa [← eq]
    have prev := ih (Nat.le_of_lt_succ lt) (Fin.castSucc_lt_succ.le.trans e)
    have plus : F i.succ = (if i ∈ slots then f i else 0) + F i.castSucc := by
      unfold F
      rw [← Finset.sum_ite_eq', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.succ_le_succ_iff, Fin.succ_le_castSucc_iff, lt_iff_le_and_ne]
      by_cases eq : j = i <;> simp [eq]
    rw [plus, ← sub_add_sub_cancel _ (S i.castSucc)]
    exact add (step i lt e) prev

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
  {w : World I} {s : Score w J} {l : Pantry w} {r : Terms J}
  {price discount : ℝ}

variable (h : Setup s.stack l.stock r)
include h

private theorem item_zero : Item s l 0 0 price discount where
  loc := (Stack.Structure.compact_inv h.toStructure 0).zeroM
  locL := (Stack.Structure.compact_inv h.toStructure 0).zeroM
  cost := l.stock.S.zero
  error := l.stock.S.refl

private theorem item_add {A L A' L' : DifferentialLayer.Mat3 w.Sym}
    (u : Item s l A L price discount) (u' : Item s l A' L' price discount) :
    Item s l (A + A') (L + L') price discount where
  loc := (Stack.Structure.compact_inv h.toStructure 0).addM u.loc u'.loc
  locL := (Stack.Structure.compact_inv h.toStructure 0).addM u.locL u'.locL
  cost := u.cost.add u'.cost
  error := by rw [add_sub_add_comm]; exact u.error.add u'.error

variable {y : DifferentialLayer.Mat3 w.Sym}

private theorem wave_loc (c : 𝓡) (hy : DifferentialLayer.MPred (s.stack.compactAt 0) y) :
    DifferentialLayer.MPred (s.stack.compactAt 0) (c • y) := by
  intro i j
  rw [Matrix.smul_apply, Algebra.smul_def]
  exact Stack.Structure.compact_mul h.toStructure (h.constants _ _) (hy i j)

private theorem wave_bill {p} (hy : l.stock.S.B y p) (n : Node J) :
    l.stock.S.B ((r.ell n) ^ 2 • y) (-2 * r.w n + p) := by
  have hl : ‖(r.ell n) ^ 2‖ ≤ exp (-2 * r.w n) := by
    rw [norm_pow, h.terms.norm_ell, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  exact fun i j => h.stock.smul hl (hy i j)

theorem item [SolverTheory] {B}
    (H : TrayTariff r slots lo hi price discount)
    (ready : Ready s.stack l.stock r B hi)
    (f : Slot J → DifferentialLayer.Mat3 w.Sym)
    (sold : ∀ i ∈ slots, f i = (r.ell i.castSucc) ^ 2 • lead s.stack B i) :
    Item s l (stress s.stack B hi - stress s.stack B lo) (∑ i ∈ slots, f i) price discount := by
  obtain ⟨edge, ⟨le, end_, range⟩, bill, tail⟩ := H
  apply tally (R := fun A L => Item s l A L price discount)
      (item_zero h) (item_add h) (le.trans end_)
  · intro i e
    obtain ⟨a, b⟩ := (range i).mp e
    exact ⟨a, b.trans end_⟩
  intro i a b
  have t := h.facts.telescope (ready.mono b)
  rw [h.stress_step]
  have loc := wave_loc h ((r.ell i.castSucc) ^ 2) t.coin_bound.loc
  split
  · rename_i yes
    rw [sold i yes]
    obtain ⟨price, error⟩ := bill i yes
    refine ⟨loc, wave_loc h _ t.lead_bound.loc,
      (wave_bill h t.lead_bound.bound _).mono price, ?_⟩
    rw [← smul_sub]
    exact (wave_bill h t.error _).mono error
  · rename_i no
    refine ⟨loc, (Stack.Structure.compact_inv h.toStructure 0).zeroM, l.stock.S.zero, ?_⟩
    rw [sub_zero]
    apply (wave_bill h t.coin_bound.bound _).mono
    have late : edge < i.succ := not_le.mp fun e => no ((range i).mpr ⟨a, e⟩)
    have e : edge ≤ i.castSucc := Nat.le_of_lt_succ late
    linarith only [h.terms.w_increasing.monotone e, tail (late.trans_le b)]

end TrayTariff
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
