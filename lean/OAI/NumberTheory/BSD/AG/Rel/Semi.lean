module
public import OAI.NumberTheory.BSD.AG.Rel.Forms
public import OAI.NumberTheory.BSD.AG.Pos.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Semihomogeneous-type bundles on the auxiliary surface

`Semi` requires explicit splitting as copies of one line bundle after
a multiplication pullback. `SemiAPI` (gap) provides global generation
with explicit buffer, and closure properties.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg
local notation "𝕜" => LR.of k

variable {X Y : Shape}

open scoped Matrix

local notation "Mat" R:max => Matrix (Fin 2) (Fin 2) R

/-- Splitting condition, with specified normalized form. -/
structure Semi (E : VB surf.sp) (A : Mat ℝ) : Prop where
  symm : A.IsSymm
  split : ∃ n : ℕ, 0 < n ∧
    ∃ (L : Line surf.sp) (B : Mat ℤ), Form L B ∧
      B.map (↑) = (n : ℝ)^2 • A ∧
      ∃ r : ℕ, Nonempty (E.pull (n • Map.id : Map surf surf).hom ≃ᵥ
        VB.pi (fun _ : Fin r => L.vb))

class SemiAPI : Prop where
  gen {E A} (h : Semi E A) (pos : (A - (2:ℝ) • 1).PosDef) :
    E.Generated
  line {L : Line surf.sp} {B} (h : Form L B) : Semi L.vb (B.map (↑))
  dual {E A} (h : Semi E A) : Semi E.dual (-A)
  tensor {E F A B} (h : Semi E A) (h' : Semi F B) :
    Semi (E.tensor F) (A + B)
  twist {E A} {L : Line surf.sp} {B} (h : Semi E A) (h' : Form L B) :
    Semi (E.twist L) (A + B.map (↑))
  pull_lin {E A} (h : Semi E A) (B : Mat ℤ) :
    Semi (E.pull (Map.lin B).hom) ((B.map (↑))ᵀ * A * B.map (↑))

theorem Semi.iso {E A} (h : Semi E A) {F} (e : E ≃ᵥ F) : Semi F A := by
  obtain ⟨n,hn,L,B,hL,hB,r,⟨d⟩⟩ := h.split
  exact ⟨h.symm,n,hn,L,B,hL,hB,r,⟨(e.symm.pull _).trans d⟩⟩

end OAI.NumberTheory.BSD.C11.AuxGeom
