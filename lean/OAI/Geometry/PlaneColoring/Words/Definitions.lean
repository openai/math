module

public import OAI.Geometry.PlaneColoring.LocalPalettes

/-!
# Word types

A word assigns a palette to each of the six vertices of a hexagon.
-/

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Words

abbrev Hex := ZMod 6
abbrev Word := Hex → Palette

def rho (k : Hex) : Equiv.Perm Word where
  toFun w i := w (i + k)
  invFun w i := w (i + -k)
  left_inv w := by ext; simp
  right_inv w := by ext; simp

def mirror : Equiv.Perm Word where
  toFun w i := w (-i)
  invFun w i := w (-i)
  left_inv w := by ext; simp
  right_inv w := by ext; simp

def rename (σ : Equiv.Perm Color) : Equiv.Perm Word where
  toFun w i := (w i).image σ
  invFun w i := (w i).image σ.symm
  left_inv w := by ext; simp
  right_inv w := by ext; simp

@[simp] lemma rho_apply (k w i) : rho k w i = w (i + k) := rfl
@[simp] lemma mirror_apply (w i) : mirror w i = w (-i) := rfl
@[simp] lemma rename_apply (σ w i) : rename σ w i = (w i).image σ := rfl

@[simp] lemma rho_symm (k) : (rho k).symm = rho (-k) := by ext; rfl
@[simp] lemma mirror_symm : mirror.symm = mirror := by ext; rfl
@[simp] lemma rename_symm (σ) : (rename σ).symm = rename σ.symm := by ext; rfl

end OAI.Geometry.PlaneColoring.Words
