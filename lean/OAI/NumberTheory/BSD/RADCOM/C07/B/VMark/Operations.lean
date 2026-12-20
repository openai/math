module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Ops
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Calibration
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.N

/-!
# Neutral operation and pushforward
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

class PhaseV.OperationTheory : Prop where
  valid_right
    {T : Tower} [T.Laws] {h : Color} {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] {v : VMark T h W P}
    {y c K} (hv : v.Valid y c K) (N : W.N.Ob) :
    (v.right N).Valid y (c * N.rk) K
  masks_right
    {T : Tower} [T.Laws] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] {G} {v : PhaseV T W P G}
    {y c K} (hm : v.Masks y) (hv : v.toVMark.Valid y c K) {N : W.N.Ob} (hN : 0 < N.rk) :
    (v.right N).Masks y
  valid_push [RFTransport]
    {T : Tower} [T.Laws] {h : Color} {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] {v : VMark T h W P}
    {U : Coh} [U.Coords] [U.RRegular P]
    {y c K} (hv : v.Valid y c K) (f : W.Strong U) [f.Coords] :
    (v.push f).Valid y c K
  masks_push [RFTransport]
    {T : Tower} [T.Laws] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P] {G} {v : PhaseV T W P G}
    {U : Coh} [U.Coords] [U.RRegular P]
    {y c K} (hm : v.Masks y) (hv : v.toVMark.Valid y c K) (f : W.Strong U) [f.Coords] :
    (v.push f).Masks y
  calibration_right
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [W.RRegular P] {G} {v : PhaseV T W P G} {Y : Tests T W.N}
    {y c K} (hc : v.Calibration Y y c) (hv : v.toVMark.Valid y c K) (hm : v.Masks y)
    (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good) {N : W.N.Ob} (hN : 0 < N.rk) :
    (v.right N).Calibration Y y (c * N.rk)
  calibration_push [RFTransport]
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {P : GoodSet} [W.RRegular P] {G} {v : PhaseV T W P G} {Y : Tests T W.N}
    {U : Coh} [U.Coords] [U.RRegular P] [U.Scaled] [U.TorComplete]
    {y c K} (hc : v.Calibration Y y c) (hv : v.toVMark.Valid y c K) (hm : v.Masks y)
    (good : ∀ p ∈ P, T.E.Good p) (hy : Y.Good) (f : W.Strong U) [f.Coords] :
    (v.push f).Calibration (Y.push f.n) y c

alias VMark.Valid.right := PhaseV.OperationTheory.valid_right
alias VMark.Valid.push := PhaseV.OperationTheory.valid_push
alias PhaseV.Masks.right := PhaseV.OperationTheory.masks_right
alias PhaseV.Masks.push := PhaseV.OperationTheory.masks_push
alias PhaseV.Calibration.right := PhaseV.OperationTheory.calibration_right
alias PhaseV.Calibration.push := PhaseV.OperationTheory.calibration_push

end OAI.NumberTheory.BSD.RADCOM
