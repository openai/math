module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Bound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Sat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.APD.Engine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic

/-!
# Two-axis control of the refined phase action — endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open _root_.CategoryTheory CategoryTheory SharedCat P2 Log

variable {R R' : Realization} [R.World] [R'.World] {z z' : ℝ} {p : Nat.Primes}
    (M : Refinement R z p p) (M' : Refinement R' z' p p) (n : ℕ)
    {I : Type} [Finite I] [LinearOrder I] (B : AxBlock (Axis z) I) (B' : AxBlock (Axis z') I)
    [Nontrivial I]

set_option quotPrecheck false in
local notation "X" => (M.fplus n).mat B
local notation "diagram" => wideTwists p I ⋙ Γ X
set_option quotPrecheck false in
local notation "X'" => (M'.fplus n).mat B'
local notation "diagram'" => wideTwists p I ⋙ Γ X'

/-- The phase actions compare even between systems, after evaluation. -/
lemma apd_compare (i : I) (D) (hw : Twist.Wide D) (ps)
    (he : Epi ((Γmap (QSlot.π X ps)).app D))
    (hl : QSlot.Live X [expPin p i 1] ps)
    (hl' : QSlot.Live X' [expPin p i 1] ps) (b r r') :
    CompareAfter (Obj.eval r) (Obj.eval r') diagram diagram' ⟨D, hw⟩
      ((Γmap (QSlot.π X ps)).app D) ((Γmap (QSlot.π X' ps)).app D)
      ((Γmap (TowerEnd.slot ps hl ((M.phaseActions n B).act i b))).app D)
      ((Γmap (TowerEnd.slot ps hl' ((M'.phaseActions n B').act i b))).app D) := by
  exact (APD.shiftedPhase M M' n B B' i b).bound r r' ((M.fplus n).isSheaf B)
      ((M'.fplus n).isSheaf B') (Atlas.wide_high _) D hw ps he hl hl'

/-- Variant for any additive functors when both slot values are represented. -/
lemma apd_compare_additive (i : I) (D) (hw : Twist.Wide D) (ps)
    (he : Epi ((Γmap (QSlot.π X ps)).app D))
    (hr : (reps _).essImage ((Γ (QSlot X ps)).obj D))
    (hr' : (reps _).essImage ((Γ (QSlot X' ps)).obj D))
    (hl : QSlot.Live X [expPin p i 1] ps)
    (hl' : QSlot.Live X' [expPin p i 1] ps) (b)
    {C : Type*} [Category.{0} C] [Preadditive C]
    (F : Obj (RawOver (M.palettePlus n B.s)) ⥤ C) [F.Additive]
    (F' : Obj (RawOver (M'.palettePlus n B'.s)) ⥤ C) [F'.Additive] :
    CompareAfter F F' diagram diagram' ⟨D, hw⟩
      ((Γmap (QSlot.π X ps)).app D) ((Γmap (QSlot.π X' ps)).app D)
      ((Γmap (TowerEnd.slot ps hl ((M.phaseActions n B).act i b))).app D)
      ((Γmap (TowerEnd.slot ps hl' ((M'.phaseActions n B').act i b))).app D) :=
  .of_eval (V := diagram) (V' := diagram')
    (fun d => ⟨_, ⟨((M.fplus n).wideIso B d.2).symm⟩⟩) hr
    (fun d => ⟨_, ⟨((M'.fplus n).wideIso B' d.2).symm⟩⟩) hr'
    (M.apd_compare M' n B B' i D hw ps he hl hl' b) F F'

/-- The phase action passes the additive-test criterion over the
refined wide sections, on live slots with surjective readout. -/
lemma apd (i : I) (D) (hw : Twist.Wide D) (ps)
    (he : Epi ((Γmap (QSlot.π X ps)).app D))
    (hl : QSlot.Live X [expPin p i 1] ps) (b r) :
    BoundAfter (Obj.eval r) diagram ⟨D, hw⟩ ((Γmap (QSlot.π X ps)).app D)
      ((Γmap (TowerEnd.slot ps hl ((M.phaseActions n B).act i b))).app D) :=
  M.apd_compare M n B B i D hw ps he hl hl b r r

/-- Also the shifted commutation on sections/charts. -/
lemma phase_central (i : I) {d} (f : Sat X X d) (b) :
    TowerEnd.CommSat ((M.phaseActions n B).act i b) f := by
  exact (APD.shiftedPhase M M n B B i b).central f

/-- Variant for any additive functor when the slot value is represented. -/
lemma apd_additive (i : I) (D) (hw : Twist.Wide D) (ps)
    (he : Epi ((Γmap (QSlot.π X ps)).app D))
    (hr : (reps _).essImage ((Γ (QSlot X ps)).obj D))
    (hl : QSlot.Live X [expPin p i 1] ps) (b)
    {C : Type*} [Category.{0} C] [Preadditive C]
    (F : Obj (RawOver (M.palettePlus n B.s)) ⥤ C) [F.Additive] :
    BoundAfter F diagram ⟨D, hw⟩ ((Γmap (QSlot.π X ps)).app D)
      ((Γmap (TowerEnd.slot ps hl ((M.phaseActions n B).act i b))).app D) :=
  M.apd_compare_additive M n B B i D hw ps he hr hr hl hl b F F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
