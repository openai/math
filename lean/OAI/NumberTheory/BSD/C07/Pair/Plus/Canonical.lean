module

public import OAI.NumberTheory.BSD.AG.Widths.Axis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

def vAxis (c : Color) : Axis := ⟨c,true,0⟩

def hAxis (c : Color) : Axis := ⟨c,true,1⟩

variable {c d : Color}

@[simp] theorem vAxis_color : (vAxis c).color = c := rfl
@[simp] theorem vAxis_div : (vAxis c).div = true := rfl
@[simp] theorem vAxis_tag : (vAxis c).tag = 0 := rfl

@[simp] theorem hAxis_color : (hAxis c).color = c := rfl
@[simp] theorem hAxis_div : (hAxis c).div = true := rfl
@[simp] theorem hAxis_tag : (hAxis c).tag = 1 := rfl

@[simp] theorem vAxis_ne_hAxis : vAxis c ≠ hAxis d := by simp [vAxis, hAxis]
@[simp] theorem hAxis_ne_vAxis : hAxis c ≠ vAxis d := vAxis_ne_hAxis.symm

theorem uniform_vAxis : Uniform {vAxis c} c := by simp [Uniform, AllDiv]
theorem uniform_hAxis : Uniform {hAxis c} c := by simp [Uniform, AllDiv]

end OAI.NumberTheory.BSD.C07
