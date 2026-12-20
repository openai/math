module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Phase
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Ops

/-!
# Tensoring on right by a neutral object; push along a strong extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

variable {T : Tower} {h : Color} {P : GoodSet} {G : QGroup}
  {W : Coh} [W.Here] [W.RRegular P]
  {U : Coh} [U.Here] [U.RRegular P]


namespace VMark

variable (v : VMark T h W P)

def right (Y : W.N.Ob) : VMark T h W P where
  q := v.q.right Y
  V := v.V.push ((W.ract P).right Y)

lemma rf_right (Y : W.N.Ob) (A) :
    (v.right Y).q.rf A = (v.q.rf A).right Y.widen :=
  W.rf_star P (v.q.X A) Y

variable [RFTransport]

def push (f : W.Strong U) [f.Here] : VMark T h U P where
  q := v.q.map f
  V := v.V.push (f.rf P)

lemma rf_push (f : W.Strong U) [f.Here] (A) :
    (v.push f).q.rf A = f.c.table (v.q.rf A) :=
  f.rf_rf P (v.q.X A)

end VMark

namespace PhaseV

variable (v : PhaseV T W P G)

def right (Y : W.N.Ob) : PhaseV T W P G where
  toVMark := v.toVMark.right Y
  proj A B w m := v.proj A B w m * (W.νη.ob Y).id
  intensity := v.intensity
  proj_on A B w m := by
    simp only [PacketRF.gS, PacketRF.S, VMark.rf_right]
    exact ((v.phase A).right Y.widen).proj_on B w m

lemma right_phase (Y : W.N.Ob) (A) :
    (v.right Y).phase A = (v.phase A).right Y.widen :=
  PhaseRF.ext (v.rf_right Y A) rfl rfl

variable [RFTransport]

def push (f : W.Strong U) [f.Here] : PhaseV T U P G where
  toVMark := v.toVMark.push f
  proj A B w m := f.g.arr (v.proj A B w m)
  intensity := v.intensity
  proj_on A B w m := by
    simp only [PacketRF.gS, PacketRF.S, VMark.rf_push]
    exact ((v.phase A).push f).proj_on B w m

lemma push_phase (f : W.Strong U) [f.Here] (A) :
    (v.push f).phase A = (v.phase A).push f :=
  PhaseRF.ext (v.rf_push f A) rfl rfl

end PhaseV

end OAI.NumberTheory.BSD.RADCOM
