module

public import OAI.NumberTheory.BSD.C16.Reduction
public import OAI.NumberTheory.BSD.C04.Advance
public import OAI.NumberTheory.BSD.C07.Advance
public import OAI.NumberTheory.BSD.C12.Advance
public import OAI.NumberTheory.BSD.C13.Advance
public import OAI.NumberTheory.BSD.C14.Advance
public import OAI.NumberTheory.BSD.C15.Advance

public section

namespace OAI.NumberTheory.BSD.C16

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C04.Advance]
  [_root_.OAI.NumberTheory.BSD.C07.Advance] [_root_.OAI.NumberTheory.BSD.C12.Advance]
  [_root_.OAI.NumberTheory.BSD.C13.Advance] [_root_.OAI.NumberTheory.BSD.C14.Advance]
  [_root_.OAI.NumberTheory.BSD.C15.Advance]

theorem march : Extraction where
  points X analytic := by
    have h4 := C04.Advance.step X
    have h7 := C07.Advance.step X analytic h4
    have h12 := C12.Advance.step X analytic h7
    have h13 := C13.Advance.step X h12
    have h14 := C14.Advance.step X h13
    exact C15.Advance.step X h14

end OAI.NumberTheory.BSD.C16
