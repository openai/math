module

public import OAI.NumberTheory.Langlands.BlochKato.TP.DuetDef
public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.Realify

/-! The complex structure at one realified mode. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Fanfare

open Matrix

/-- The complex structure on the realification. -/
def modeI (D : Type) [DecidableEq D] :
    Matrix (D × Fin 2) (D × Fin 2) ℝ :=
  Pack.mat reIm (fun _ => Complex.I • 1)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem modeI_vec (x : D → ℂ) :
    modeI D *ᵥ vec x = vec (Complex.I • x) := by
  change Pack.mat reIm _ *ᵥ Pack.vec reIm (fun _ => x) = Pack.vec reIm (fun _ => _)
  rw [Pack.mulVec]
  simp [smul_mulVec]

theorem modeI_sq : modeI D * modeI D = -1 := by
  unfold modeI
  rw [← Pack.mat_mul, ← Pack.mat_one reIm, ← map_neg]
  congr 1
  funext _
  simp [smul_smul]

theorem commute_modeI (A : Unit → Matrix D D ℂ) :
    Pack.mat reIm A * modeI D = modeI D * Pack.mat reIm A := by
  simp only [modeI, ← Pack.mat_mul]
  congr 1
  funext _
  simp

end Fanfare

end OAI.NumberTheory.Langlands.BlochKato.TP
