module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable.Correct.Across
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel.ActiveHeat
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Naturality of installed flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Meters Lab EN Arith
open scoped NNReal

variable {L : Lab finiteKit} (r : Reading) (e : Gate r.lab L)

namespace Meters
/-- Same reading after relabeling. -/
@[implicit_reducible] def Reading.renameLetters : Reading where
  lab := L
  F := r.F
  y i := r.y (e.symm i)
  active v := by
    obtain ⟨f,hf,g⟩ := r.active v
    refine ⟨fun i => e (f (e.symm i)),fun i => ?_,fun i => ?_⟩
    · simp [hf _]
    · simpa using g (e.symm i)
  a := r.a
  b := r.b
  a_pos := r.a_pos
  lt := r.lt
  le := r.le

lemma PhysicalModel.IsReading.renameLetters {G : Geo finiteKit} {p}
    {M : PhysicalModel p G} {ι t} {x} (h : M.IsReading r ι t x) :
    M.IsReading (r.renameLetters e) ι t (push e x) := by
  intro D _ d z hm s hs
  have mt : r.Match ι t d (fun i => z (e i)) := by
    intro i
    simpa [Reading.renameLetters] using hm (e i)
  have k : (back r.lab D (fun i => z (e i))).trans (e.prod (.refl _)) =
      (e.prod (.refl _)).trans (back L D z) := by ext ⟨i,y⟩; rfl
  have hv := h D d _ mt s hs
  rw [← dist_push (e.prod (.refl _)), ← push_trans,k,push_trans,
    push_prod,push_prod,push_zero,push_refl,push_refl] at hv
  exact hv

end Meters

namespace Persistence.Portable.Correct

variable [HaveSun] [EvalRank] [Meters.Narrow]
    {B : Base} [B.Regular] [Full B.R] [Grouping B.R] [GroupingEval B.R]
    {T : PlaceTower} {P : Portable B T} (h : P.Correct) (w : PosReal)
include h

lemma installation_rename [LMS.JTheory.{0}] :
    B.R.generic.act ((P.regs.pull (PhysSG.slot w)).iso e) (P.installation w r) =
      P.installation w (r.renameLetters e) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨n,s⟩ := T.cofinal r.F
  apply h.determined w p (r.renameLetters e)
  intro t ht ω
  let v : AbovePrime (T.K n) p := ⟨B.sector p ω _, B.p_sector ..⟩
  have a := (h.installed w r).catalyst p ω t s v ht rfl
  have b := (h.installed w (r.renameLetters e)).catalyst p ω t s v ht rfl
  have eq := (a.renameLetters r e).unique b
  rw [← eq,Print.map_push, ← LMS.act_dilate, LMS.Solar.map_act,
    (h.installed w r).evalSpecializes]

end Persistence.Portable.Correct
end OAI.NumberTheory.Langlands.ArithmeticIntersections
