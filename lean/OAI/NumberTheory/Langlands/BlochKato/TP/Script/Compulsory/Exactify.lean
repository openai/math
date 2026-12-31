module

public import OAI.NumberTheory.Langlands.ULPlan.Columns
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Payload
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.ULPlan.ColumnsBasic
import OAI.NumberTheory.Langlands.Length.EGap

/-!
# Exactifying approximate incidence and positivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic Filter
open scoped Ac

namespace Compulsory

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {U : UFrame I}

private theorem small {f : I → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, f i ≤ ε) :
    Tendsto (fun i => ENNReal.ofReal (f i)) U.f (nhds 0) := by
  have hv : Tendsto (fun i => max (f i) 0) U.f (nhds 0) := by
    apply tendsto_order.2
    refine ⟨fun _ b => Eventually.of_forall fun _ => b.trans_le (le_max_right ..), ?_⟩
    intro a ha
    obtain ⟨b, hb, e⟩ := exists_between ha
    filter_upwards [h b hb] with i hi
    exact (max_le hi hb.le).trans_lt e
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hv

variable [Serre.Available.{0}] (Q : ULPlan U C) (wt : ∀ i, Q.weight i = (len (C i)).en)
include wt

theorem sub_eq_bot (X : Q.cat) (s : ∀ i, Sb (X.rep i))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (len _).sb (s i) ≤ ε) :
    Q.sub X s = ⊥ := by
  rw [← (elen_faithful _).sb_eq_zero]
  refine tendsto_nhds_unique (Q.transfers.sb X s) ?_
  simp_rw [wt]
  exact small h

theorem positive (X : Q.cat) (s : ∀ i, Sb (X.rep i)) (h : Q.sub X s ≠ ⊥) :
    ∃ ε > 0, ∀ᶠ i in U.f, ε ≤ (len _).sb (s i) := by
  by_contra! h'
  apply h
  refine sub_eq_bot Q wt _ _ fun ε hε => ?_
  exact (h' ε hε).mono fun _ => le_of_lt

theorem monic (X : Q.cat) (f : ∀ i, Mor (X.rep i) (X.rep i))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (len _).sb (f i).ker ≤ ε) :
    (Q.map X X f).Monic := by
  rw [Mor.monic_iff_ker, ← Q.sub_ker]
  exact sub_eq_bot Q wt _ _ h
variable {J : Type} [Finite J] (X : Q.cat)

theorem sends_lift (f : ∀ i, J → Mor (X.rep i) (X.rep i))
    (s : ∀ i, Sb (X.rep i)) (t : ∀ i, Sb (Vec J (X.rep i)))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, leak (bipro.lift (f i)) (s i) (t i) ≤ ε) :
    (bipro.lift fun j => Q.map X X (fun i => f i j)).Sends (Q.sub X s) (Q.columns X t) := by
  have hl := ULPlan.Console.sends_lift (f := f) (fun _ => Q.unitConsole X) (Q.unitConsole X)
    (fun _ => Q.unitConsole_sends _ _ _)
  change Q.sub X s ≤ (bipro.lift _).pull ((Q.rowConsole J X).take t)
  rw [← hl.pull t, Q.unitConsole_take, Q.sub_le_iff]
  simp_rw [← Length.eGap_gc, Length.eGap_push_eq_rk, wt]
  exact small h

omit wt [∀ i, Measured (C i)] in
theorem columns_proj (t : ∀ i, Sb (Vec J (X.rep i))) (j : J) :
    (proj X j).push (Q.columns X t) = Q.sub X (fun i => (proj (X.rep i) j).push (t i)) := by
  rw [← Q.unitConsole_take]
  exact ((ULPlan.Console.sends_proj (fun _ => Q.unitConsole X) j).push t).symm

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
