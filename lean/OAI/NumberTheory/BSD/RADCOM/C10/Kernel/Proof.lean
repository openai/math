module
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Tray
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Plate
import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.Critical

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet OAI.NumberTheory.HeckeWeil.AR Function

theorem Kernel.service [Sweep.Service] : KernelService where
  rankLaw := Kernel.rankLaw
  kernelLaw s := {
    unit_tray := Kernel.unit_tray s
    eventually_len_tray := Kernel.eventually_len_tray s
    eventually_ker_tray := Kernel.eventually_ker_tray s
    eventually_ker_pin := Kernel.eventually_ker_pin s
  }

end OAI.NumberTheory.BSD.RADCOM.C10
