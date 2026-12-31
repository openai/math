module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Rich.Link
public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.PlacesBoxBound
import OAI.NumberTheory.Langlands.OC.Payment
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.SectorAPI

/-!
# Other ordinary references

A supplement to mixed:richness, if allowing references not designated
as a field place, but whose twist path comes from ordinary coordinates.
Aim only at transported sections (line isomorphisms one width at a time)
here, not their coherence.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Rich
open Arith OC
open scoped Ac

-- Compare OC.Links's integral step.
private lemma step {R : Arith} {v w : R.Place} {t f}
    (h : R.unit.Budget R.unit f (w.twist t - v.twist t)) :
    (v.lineBundle t).Integral (w.lineBundle t) f := by
  have align (u : R.Place) : (R.unit.twist (u.twist t)).form = (u.lineBundle t).form := by
    rw [Bundle.form_twist, u.form_lineBundle]
    exact add_zero (u.path t)
  rw [← Bundle.integral_form, ← align, ← align, Bundle.integral_form]
  exact sub_add_cancel (w.twist t) (v.twist t) ▸ h.move (v.twist t)

variable {B : Base} [B.Regular] [AdeleBoxBound]

theorem Spare.other_line {v} (h : Spare B v) (w : B.R.Place) (hw : w.weight = 1)
    (oc : ∀ t, ∃ (s : OC.Scale) (d : Realization s B) (F : LField) (m : Divisor s F),
      d.twist m = w.twist t) :
    {i | ¬ (v i).Coprime w}.Countable ∧
    ∀ i t, Nonempty (IsoA ((v i).line t) (w.line t)) := by
  refine ⟨h.countable w, fun i t => ?_⟩
  obtain ⟨s, d, F, m, hm⟩ := oc t
  let a : Place ℚ := Classical.ofNonempty
  let u := B.rat a
  have hu : u.weight = 1 := B.weight_rat_place a
  let n : Divisor s F := Divisor.pull (.single s (botPlace a) t) bot_le
  have hn : d.twist n = u.twist t := (d.full.pull ..).trans (d.path ..)
  have g := d.good F
  have hd : (m - n).deg = 0 := by
    rw [Divisor.deg_sub, ← g.twistLaw.deg, ← g.twistLaw.deg, hm, hn]
    change (w.path t).deg - (u.path t).deg = _
    rw [w.path_deg, u.path_deg, hw, hu, sub_self]
  obtain ⟨p⟩ := Payment.exists_payment (Wire.one : Wire s).space hd
  let e : IsoA (u.lineBundle t).gen (w.lineBundle t).gen := p.iso d .one
  refine ⟨((h.link i a).some.iso (congrArg (· * t) ((h.weight i).trans hu.symm))).trans
    (Bundle.Integral.liftIso (e := e) (step ?_) (step ?_))⟩
  · rw [← hm, ← hn, ← g.twistLaw.sub]
    exact g.budget (A := .one) (B := .one) p.budget
  · rw [← neg_sub, ← hm, ← hn, ← g.twistLaw.sub, ← g.twistLaw.neg]
    exact g.budget (A := .one) (B := .one) p.returnBudget

omit [B.Regular] [AdeleBoxBound] in
open Cardinal in
theorem Spare.many {v} (h : Spare B v) (w : B.R.Place) :
    #{i | (v i).Coprime w} = #ℝ := by
  rw [← compl_compl {i | (v i).Coprime w}]
  apply mk_compl_of_infinite
  exact (mk_le_aleph0_iff.mpr (h.countable w)).trans_lt (by simp)

end Rich

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
