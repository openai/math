module

public import OAI.NumberTheory.BSD.C09.Chart.WarpDefs

/-! # Formula for distributing a pair in the right argument -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Palette.Warp
open ShaFiniteness Stage Obj

variable {G : Stage} [G.Tensor] {P Q R : Palette G}
variable (W : P.Warp Q R) (x : P.Expr) (y y' : Q.Expr)

theorem distR_eq :
    W.distR x y y' =
      ((W.iso _ _).trans <|
      ((Iso.refl _).tens (Q.pairIso y y')).trans <|
      ((P.obj x).tensLeft.prodIso (Q.obj y) (Q.obj y')).trans <|
      ((W.iso x y).symm.prod (W.iso x y').symm).trans <|
      (R.pairIso _ _).symm) := by
  refine Iso.ext fun a => ?_
  rw [distR_apply]
  let b := ((P.obj x).id ⊗ₕ (Q.pairIso y y').hom) (W.iso _ _ a)
  change _ = R.pack _ _
    ((W.iso x y).symm (((P.obj x).id ⊗ₕ Obj.fst _ _) b))
    ((W.iso x y').symm (((P.obj x).id ⊗ₕ Obj.snd _ _) b))
  simp only [b, Hom.tens_tens_apply, Hom.id_comp]
  rfl

end OAI.NumberTheory.BSD.Palette.Warp
