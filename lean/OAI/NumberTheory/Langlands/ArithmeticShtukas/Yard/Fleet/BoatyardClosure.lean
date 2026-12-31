module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boathouse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Stowage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard.Crossing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet.Boatyard.Whisk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Cache

/-!
# Annual trade

This completes the proof plan (also
reuse buying with identity endpoint arrow to get the fresh ticket).

* Hatch: upper projector h onto high, board via s, issue via exit.
* Sale: actual sale after taking through-arrows n,d; buyer loss budget.
* Crossing: cabin limit on cost; buy after arbitrary endpoint arrow
  by taking a right fraction.
* Here: buy after action of β, charging only high-vs-high discrepancies;
  include the ticket against the same β.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
open LatticeModifications PIT Cloud Boatyard
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable {q : Fleet} {w : Height} {U g V : Grade}
variable {β : q.EFee w g}

private lemma ticket (stow : q.Stowage w) (p : q.Buoy w)
    (ok : Furnished p.lamp) (T)
    {r : q.I → q.a.S.Region} (bank : q.d.S.Bank (q.U.cls r))
    (s : (q.E.eye w).store.Supports (q.U.cls r) β.arr) :
    ∃ u : Purse q T, u.funded r ∧ p.affords u.money 0 ∧
      β.thenTo (u.lift w) rfl = (u.lift w).thenTo β (add_comm ..) := by
  obtain ⟨t,tiny,-,st⟩ := s.shrink
  obtain ⟨r',hr⟩ := q.U.cls_surjective (q.U.cls r \ t)
  have bank' : q.d.S.Bank (q.U.cls r') := hr.symm ▸ bank.sdiff tiny
  obtain ⟨u,-,hu,-,su,-,c⟩ := buy (g := T) (h := T) stow p ok bank' (aid _)
    ((q.E.eye w).store.supports_aid ..)
  rw [Mor.aid_push, gap_self, mul_zero] at c
  have le : q.U.cls r' ≤ q.U.cls r := hr.trans_le sdiff_le
  rw [hr] at su
  exact ⟨u,(hu.and ((q.U.cls_le _ _).mp le)).mono (fun _ h => h.1.mono h.2),
    c,interchange _ _ _ _ (st.commute su disjoint_sdiff_self_right)⟩

private lemma cost (p : q.Buoy w) (step : U + g = V)
    {f : q.DFee g} (lift : q.LiftD w f β) :
    p.factor * gap ((β.act step).push (q.hiA w (tUnit _) U))
      (q.hiA w (tUnit _) V) ≤ p.ask U V := by
  obtain ⟨a,rep,s⟩ := lift
  have h : (β.act step).push (q.hiD w (tUnit _) U) ≤ q.hiD w (tUnit _) V :=
    (s.act step).follows.inc (rep.square (q.D.eye w) step).carries.hi
  exact mul_le_mul_of_nonneg_left
    ((gap_triangle ..).trans (add_le_add (Mor.gap_push ..) (gap_mono_left h _))) p.pos.le

public lemma trades (q : Fleet) (w : Height) (stow : q.Stowage w) : q.Trades w := by
  intro p ok r bank T U g V step f hf sf
  obtain ⟨β,lift,s⟩ := q.hasD_bank w bank hf sf
  obtain ⟨e,se,ce,comm⟩ := ticket stow p ok T bank s
  obtain ⟨u,v,su,sv,-,square,c⟩ := buy (g := U) (h := V) stow p ok bank (β.act step)
    ((s.wr _).seq ((q.E.eye w).store.supports_passive ..))
  exact ⟨e.money,u.money,v.money,ce,fun _ h => c _ ((cost p step lift).trans_lt h),
    se.and (su.and sv),β,_,_,_,lift,e.lifted w,u.lifted w,v.lifted w,comm,Car.ext square⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
