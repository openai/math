module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Rig
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.Defs

/-!
# Permanent trials – tasks
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Trials.Rig

open MeasureTheory

variable {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] (r : Rig T W P)

/-- Finite realization of permanent cells. -/
structure Built : Prop where
  cell {j} {A : HMat ℕ} : A.DP (r.y j) → ∀ B w,
    r.o.Built (Armed r.K) (r.cell j A B w) (r.arena j A B w).slot w
  extra {A t} : r.Extra A t → ∀ B w,
    r.o.Built (Armed r.K) (r.extra A B w t) ((r.arena 0 A B w).slot * r.o.x t) w

/-- Global readout films with mask compatibility. -/
structure Reads (f : ℕ → Film) : Prop where
  agrees {j} {A : HMat ℕ} : A.DP (r.y j) → ∀ B w, (f j).Agrees (r.cell j A B w)
  masks (j i) : (r.phase j (f j) i).Masks (r.y j)
  agrees_extra {A t} : r.Extra A t → ∀ B w, (f 0).Agrees (r.extra A B w t)
  proj_extra {A t} : r.Extra A t → ∀ B w ⦃M⦄, MeasurableSet M →
    (r.extra A B w t).proj M = (r.cell 0 A B w).proj M * (r.o.gx t).id

/-- Decoded norm and quaternionic calibration. -/
structure Calibrated (f : Film) : Prop where
  unit (B) : ∀ᵐ x ∂(f.view B), ‖x.1.2‖ = 1
  calibration : (r.phase 0 f .clamp).Calibration r.Y (r.y 0) 1

class SupplyThm : Prop where
  supply {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] [W.Dense] [W.Trimmed] [W.Monster]
      {Y : Tests T W.N} {K : ℝ}
      (h : C07.Input P Y K) {y} (hy : PhaseV.Axes y) :
    ∃ r : Rig T W P, r.Y = Y ∧ r.K = K ∧ r.y 0 = y

class BuiltThm : Prop where
  built {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] (r : Rig T W P) : r.Built

class ReadThm : Prop where
  read {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] {r : Rig T W P}
      (hb : r.Built) :
    ∃ f, r.Reads f

class CalibrationThm : Prop where
  calibrated {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] {r : Rig T W P}
      (hb : r.Built) {f} (hr : r.Reads f) :
    r.Calibrated (f 0)

class LoopThm : Prop where
  commutes {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
      {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
      {P : GoodSet} [W.RRegular P] {r : Rig T W P}
      (hb : r.Built) {f} (hr : r.Reads f)
      {j} {A : HMat ℕ} (ha : A.DP (r.y j)) (i) :
    ((r.phase j (f j) i).phase A).Commutes

end OAI.NumberTheory.BSD.RADCOM.Trials.Rig
