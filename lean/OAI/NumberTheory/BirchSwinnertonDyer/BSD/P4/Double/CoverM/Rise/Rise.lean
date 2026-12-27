module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Germ.Direct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.OpsPorts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal

/-!
# Unary Tate cutoff rise and marker detection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short
open Germ

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

namespace Rise

variable {lo hi : α → ℝ}

abbrev word (lo : α → ℝ) : α → Wrd Unit := fun i => C () (lo i)

abbrev op (lo hi : α → ℝ) (i : α) : WOp (word lo i) (word hi i) :=
  WOp.cutoff plus () (lo i) (hi i)

variable (R B) (le : lo ≤ hi)

include le in
lemma vote (p : Panel b Unit) (x : OTb b Unit) :
    Vote R B p x x (op lo hi) := by
  refine ⟨fun s => ⟨?_, by simp [op]⟩⟩
  have a := WOp.cutoff_avail (a := plus) () (le s.i)
  have b : (op lo hi s.i).Single .glob := by simp [op,WOp.Single]
  exact b.heard (a.ready _) (by simp)

/-- Cutoff map of unary wires. -/
abbrev wire (x : OTb b Unit) :
    Wire R B (word lo) x ⟶ Wire R B (word hi) x :=
  (vote R B le .nil x).arrow

abbrev pin (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    Pin R B (word lo) x t ⟶ Pin R B (word hi) x t :=
  (vote R B le (pinPanel t) x).arrow

lemma read_pin (x : OTb b Unit) (t : Cut (Ctrl b.u ℝ)) :
    Germ.read R B (word lo) x t ≫ pin R B le x t =
      wire R B le x ≫ Germ.read R B (word hi) x t :=
  let s := ShelfSpot.step R B (ShelfSpot.rd () x t)
  (vote R B le .nil x).step (vote R B le (pinPanel t) x) s s

variable {R B}
variable (hl : Direct N.catalog b B (word lo)) (hh : Direct N.catalog b B (word hi))

include hl hh le in
private lemma works : (N.station b B).Works .glob 0 (op lo hi) :=
  Station.Ports.cutoff plus () lo hi le hl.ok hh.ok

lemma lift (x : OTb b Unit) : (hl.wire x).Lift (hh.wire x) (wire R B le x) :=
  (vote R B le .nil x).lift (works le hl hh).has (add_zero _).le

variable {t : Cut (Ctrl b.u ℝ)} (hp : Bound.Poly b.u fun i => t.val i / Real.exp (lo i))

include hp hl hh le in
private lemma evalIso :
    IsIso ((N.station b B).eval0 (pinPanel t).cuts (op lo hi)) := by
  have e : (Gate.arch () t).cuts (.ord b Unit) = (pinPanel t).cuts := by
    simp [pinPanel,iarch_eq,archMark_eq]
    rfl
  rw [← e]
  have f := (works le hl hh).of_glob (Gate.wf_arch () t)
  apply f.isIso
    ((Station.Ports.bettiOut (S := N.station b B) plus () hi t hh.ok (by simp [plus])).comp0
      (Station.Ports.bettiIn (S := N.station b B) plus () lo t hl.ok (fun _ => hp))) <;>
    simp [op, smul_smul]

include hp in
lemma pin_iso (x : OTb b Unit) :
    (hl.pin x t).LSM (hh.pin x t) (pin R B le x t) ∧
    (hl.pin x t).LSE (hh.pin x t) (pin R B le x t) := by
  have := evalIso le hl hh hp
  have i : IsIso ((Γmap ((N.station b B).eval0 (pinPanel t).cuts (op lo hi))).app x) := by
    infer_instance
  have h := (works le hl hh).has.qslot (hl.pinSlot t) (hh.pinSlot t)
  rw [pin, ← (vote R B le _ x).ap h (add_zero _).le]
  have : IsIso (((N.station b B).eval (pinPanel t).cuts 0 (op lo hi)).Γ.app x x (add_zero _).le) := i
  exact ⟨Rig.lsm_ap ..,Rig.lse_ap ..⟩

include hp in
lemma lsm {x : OTb b Unit} (hw : hl.cost ≤ x.width ())
    (hd : x.width () + hl.cost ≤ t.val) :
    (hl.wire x).LSM (hh.wire x) (wire R B le x) := by
  have s := (hl.lsm hw hd).comp (pin_iso le hl hh hp x).1
  rw [read_pin] at s
  exact s.of_comp (lift le hl hh x) (hh.lift ..)

end Rise
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
