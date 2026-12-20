module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Polar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CMPure

/-! # Cohen-Macaulay structure on a board -/

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

public section

lemma AlgebraicGeometry.Scheme.CMPure.of_smooth_dim {X : Scheme.{0}} {d : ℕ}
    [PreconnectedSpace X] {k : Type} [Field k] (f : X ⟶ Sp k) [Smooth f]
    (h : Order.krullDim X = d) :
    X.CMPure d := by
  refine .of_smooth f (fun x => ?_)
  have e := f.rdim_eq_dim x
  rw [Scheme.topologicalKrullDim_eq, h] at e
  exact_mod_cast e

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

lemma pure_X : B.X.CMPure 2 :=
  have := B.smooth_X
  .of_smooth_dim B.π (by simpa using B.surface.dim)

lemma pure_D : (B.D 1).CMPure 1 :=
  have := B.smooth_D
  have := B.integral_D
  .of_smooth_dim (B.ι 1 ≫ B.π) (by simpa using B.surface.dim_D)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
