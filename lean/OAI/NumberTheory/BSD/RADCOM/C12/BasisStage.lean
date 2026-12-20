module
public import OAI.NumberTheory.BSD.RADCOM.C12.FrameSet
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Ren.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C12
open scoped Quaternion

structure BasisStage (T : Tower) (D : Coh) (a : ℕ) (I : Type) (Z : Type*) where
  v : I → QCol (Fin a)
  F : I → Setting Z → Pen T D.C

variable {T : Tower} {D : Coh} {a : ℕ} {I : Type} {Z : Type*}
variable (c : BasisStage T D a I Z)

namespace BasisStage

def read (s : Z → ℍ) (i : I) (ρ : Setting Z) : QCol (Fin a) :=
  c.v i * QMat.scalar (ρ.val s)

def pair (i j : I) (ρ τ : Setting Z) : Pen T D.C :=
  (c.F i ρ).prod ((c.F j τ).ren {3} (Equiv.swap 1 3))

structure Good [D.C.Linear KB] [Fintype I] (s : Z → ℍ) : Prop where
  basis : Function.Bijective fun x : I → ℝ => ∑ i, x i • c.v i
  family (i ρ) : (c.F i ρ).Family
  supp (i ρ) : (c.F i ρ).supp = {1}
  neutral (i ρ) : D.Neutral ((c.F i ρ).obj 0)
  rk (i ρ) : (c.F i ρ).rk = 1
  unary (i ρ) : D.d ((c.F i ρ).obj (.diagId {1})) = ‖c.read s i ρ‖ ^ 2
  sum (i j ρ τ) :
    D.d ((c.pair i j ρ τ).obj (QMat.unitRow 1 + QMat.unitRow 3).sq) =
      ‖c.read s i ρ + c.read s j τ‖ ^ 2

end BasisStage
end OAI.NumberTheory.BSD.RADCOM.C12
