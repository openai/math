module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Probe

/-! Axis syntax. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

abbrev dir (i : Fin 2) : BVec := Pi.single i 1
def anchor (i : Fin 2) (t : Γ) : Tor2 := fun j => if i = j then 0 else t

lemma dir_prim (i : Fin 2) : IsCoprime (dir i 0) (dir i 1) := by
  refine ⟨1,1,?_⟩
  fin_cases i <;> simp [dir]

lemma hor (t r : Γ) : pathT (anchor 0 t) (dir 0) r = ![r,t] := by
  funext i; fin_cases i <;> simp [dir,pathT,anchor]

lemma vert (t r : Γ) : pathT (anchor 1 t) (dir 1) r = ![t,r] := by
  funext i; fin_cases i <;> simp [dir,pathT,anchor]

lemma along (i : Fin 2) (t : Γ) :
    path (anchor i t) (dir i) ≫ axis i = 𝟙 _ := by
  rw [path_axis]
  simp [anchor,dir,stepM]

lemma across {i j : Fin 2} (h : j ≠ i) (t : Γ) :
    path (anchor i t) (dir i) ≫ axis j = tor t := by
  rw [path_axis]
  simp [anchor,dir,h,h.symm,stepM]

end OAI.NumberTheory.BSD.RADCOM.C11.XY
