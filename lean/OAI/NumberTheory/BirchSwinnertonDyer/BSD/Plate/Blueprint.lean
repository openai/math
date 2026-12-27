module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHSSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Print
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LogQI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmComparison
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TheoryF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvSub

/-!
# The holomorphic logarithmic print
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function CategoryTheory
local notation "r" => RingHom.id ℂ

namespace HolLog

abbrev onPt := stage ⋙ StageCat.space

/-- Holomorphic logarithmic period route. -/
@[instance_reducible]
def period : HolLog.Route ((Sing ℂ).pre onPt) :=
  (Sm.period.pre stage).comp toSm.route

theorem period_bijective : period.Bijective :=
  (Sm.period_bijective.pre stage).comp fun D =>
    (toSm.eval_qi D (fun _ => toSm_qi _)).bijective

theorem period_linear : period.Linear ℂ :=
  (Sm.period_linear.pre stage).comp toSm_linear.route

theorem period_cup :
    cup.Transport ((Sing.tCup ℂ).pre onPt) period period period :=
  (Sm.period_cup.pre stage).comp cup_toSm.route

end HolLog

namespace Dia

variable (D E : Dia (SNC ℂ)) {k : ℤ}

/-- The period on a diagram. -/
@[instance_reducible] def holLogPer :
    (D.ev HolLog).Hom ((D.inside.pt r).B ℂ) :=
  HolLog.period.ev D

theorem holLogPer_bijective : Bijective D.holLogPer :=
  HolLog.period_bijective D

theorem holLogPer_linear : D.holLogPer.Linear ℂ :=
  HolLog.period_linear D

variable {D E} in
theorem holLogPer_natural (u : D.Hom E k) (x) :
    D.holLogPer (u.ev HolLog x) = (u.inside.pt r).B ℂ (E.holLogPer x) :=
  HolLog.period.natural u x

theorem holLogPer_cup (x y) :
    (D.tensor E).holLogPer (HolLog.cup.ev D E x y) =
      D.inside.ptCup E.inside r ℂ (D.holLogPer x) (E.holLogPer y) :=
  HolLog.period_cup D E x y

/-- Filtered complex printing the mixed Hodge structure. -/
@[instance_reducible]
def compactPrint : (D.eval HolLog).Print ((D.inside.pt r).B ℂ) where
  W := HolLog.W.eval D
  F p := (HolLog.F p).eval D
  route := D.holLogPer
  linear := D.holLogPer_linear
  bar := (D.inside.pt r).extB (starRingEnd ℂ)
  anti := extB_semilinear _ _
  invol x := by
    rw [extB_extB]
    rw [show (starRingEnd ℂ).comp (starRingEnd ℂ) = r from RingHom.ext (star_star)]
    rw [extB_id]
    rfl

variable {D E} in
theorem compactPrint_pull (u : D.Hom E k) :
    E.compactPrint.ink.Into D.compactPrint.ink ((u.inside.pt r).B ℂ) :=
  E.compactPrint.into D.compactPrint (u.eval HolLog)
    (fun _ _ => HolLog.W.eval_mem u)
    (fun i _ => (HolLog.F i).eval_mem u)
    (holLogPer_natural u)
    (extB_B (u.inside.pt r) _)

theorem compactPrint_product :
    D.compactPrint.ink.Product E.compactPrint.ink (D.tensor E).compactPrint.ink
      (D.inside.ptCup E.inside r ℂ) :=
  D.compactPrint.product E.compactPrint (D.tensor E).compactPrint
    (HolLog.cup.eval D E)
    (HolLog.cup.eval_weight HolLog.cup_W D E)
    (fun i j => (HolLog.cup_F i j).eval D E)
    (holLogPer_cup D E)
    (extB_ptCup D.inside E.inside r _)

end Dia

namespace MHS

/-- Sealed copy: the compact interface will use this without the print internals. -/
public noncomputable opaque blueprint : {M : Album // M = fun D => D.compactPrint.ink} :=
  ⟨_,rfl⟩

end MHS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
