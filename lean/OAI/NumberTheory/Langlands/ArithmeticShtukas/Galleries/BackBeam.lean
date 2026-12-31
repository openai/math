module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries.Sidelight
public import OAI.NumberTheory.Langlands.LocalWindow
public import OAI.NumberTheory.Langlands.LowFlip

/-!
# Component reading for the reverse realization too

Every width, flipped tensorator. With the through-width formulas
for windows/width arrows. Thus even if using slot batteries
in reverse orientation all the way down on components.

This is about reading on the mixed category; not claiming to
identify any other realization independently chosen on the reverse
side.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries

open CategoryTheory.Langlands

open scoped Ac WindowOp
open Filter MeasureTheory

open Depths
section

variable {I : Type} (U : UFrame I)
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C] (e : Eval C)

/-- Families admitted by the mixed-width Dirac recipe. -/
theorem mixed (x : I → C) :
    (U.repeating (Measure.dirac e)).plan.ok x ↔
      (∃ d, ∀ᶠ i in U.f, Killed d (x i)) ∧
      ∃ b, ∀ᶠ i in U.f, (evlen e).profile (x i) 0 ≤ b := by
  change ((_ ∧ ∃ b, ∀ᶠ i in U.f, ∀ᵐ a ∂(Measure.dirac e),
    (evlen a).profile (x i) 0 ≤ b) ↔ _)
  apply and_congr_right'
  simp

/-- These are the desired families in opposite orientation as well. -/
theorem mixed_op [Abel C.op] (x : I → C) :
    (U.repeating (Measure.dirac e)).plan.ok x ↔
      (∃ d, ∀ᶠ i in U.f, Killed d (x i).op) ∧
      ∃ b, ∀ᶠ i in U.f, (evlen e).op.profile (x i).op 0 ≤ b := by
  rw [mixed]; simp

end

variable [Serre.Available.{0}] [LocalLimitsKit.{0,0}] [WindowLimitsKit.{0,0}]
variable {I : Type} (U : UFrame I)
variable {C : Ac.{0}} [Abel C] [Abel C.op] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C] (e : Eval C)
variable {K : Ac.{0}} [Tensor K] (S : SpoolData K) (F : TFun K (FB C))
  (h : ∀ X, evlen e (win 1 (F X)) = S.mass X)

local notation "R" => U.repeating (Measure.dirac e)
local notation "P" => LocalRecipe.plan R
local notation "D" => U.evalLimit e
local notation "N" => U.spool (fun _ => S)
local notation "cast" => U.lowSpool e S F h
local notation "pick" => U.spoolEval (fun _ => S)

variable [Abel (U.evalLimit e).op]
local notation "B" => Low.flip F
local notation "J" => Low.flip cast

structure BackBeam : Prop where
  glass (d : ℝ) (X : N) (i : I) :
    ((win d (J X.op)).unop.rep i).op = win d (B (X.1 i).op)
  tensor (d : ℝ) (X Y : N) :
    ((win d).map ((J).mul X.op Y.op).hom).unop =
      (P).map _ _ (fun i => ((win d).map ((B).mul (X.1 i).op (Y.1 i).op).hom).unop)
  unit (d : ℝ) :
    ((win d).map (J).unit.hom).unop =
      (P).map _ _ (fun _ => ((win d).map (B).unit.hom).unop)
  downwards {a b} (hab : a ≤ b) (X : N) :
    (down (J X.op) hab).unop =
      (P).map _ _ (fun i => (down (B (X.1 i).op) hab).unop)
  upwards {a b} (hab : a ≤ b) (X : N) :
    (up (J X.op) hab).unop =
      (P).map _ _ (fun i => (up (B (X.1 i).op) hab).unop)
  arrow (d : ℝ) {X Y : N} (f : Mor X Y) :
    ((win d).map ((J).map f.op)).unop =
      (P).map _ _ (fun i => ((win d).map ((B).map ((pick i).map f).op)).unop)

theorem backBeam : BackBeam U e S F h where
  glass _ _ _ := rfl
  arrow _ _ _ _ := rfl
  downwards hab X := (daylight U e S F h).upwards hab X
  tensor d X Y := by
    change (win d).map ((cast).mul X Y).inv ≫ₐ
      winComp d (win d (cast X)) (win d (cast Y)) = _
    rw [← (R).map_winComp d _ _
      (Eventually.of_forall (fun i => killed_win d (F (X.1 i))))
      (Eventually.of_forall (fun i => killed_win d (F (Y.1 i))))]
    exact ((P).map_seq (win d (cast (X ⊗ₒ Y)))
      (win d (cast X) ⊗ₒ win d (cast Y)) (win d (cast X) ⋆ₒ win d (cast Y))
      (fun i => (win d).map (F.mul (X.1 i) (Y.1 i)).inv)
      (fun i => winComp d (win d (F (X.1 i))) (win d (F (Y.1 i))))).symm
  unit d := ((P).map_seq (win d (cast (tUnit _))) (win d (winUnit D)) _
    (fun _ => (win d).map F.unit.inv) (fun _ => aid _)).symm
  upwards hab X := by
    change (up (FB.onOp (cast X).op) hab).unop =
      (P).map _ _ (fun i => (up (FB.onOp (F (X.1 i)).op) hab).unop)
    simp_rw [up_onOp]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galleries
