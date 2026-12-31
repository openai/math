module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail.Shunting

/-!
# Zero shifts as a special case of shifts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open Tensor (Format)
open scoped Ac NNReal
open Clips

variable {C : Ac.{0}} [Tensor C] {good : C → Prop}
variable {N L I S : Type} {A B : Bank}
variable {X : A.Cells C} {Y : B.Cells C} {P : Piles A X} {Q : Piles B Y}
variable [Finite L] [Finite I] (p : Scene C (RayStar N) good)
variable {f : L → I → Mor P.obj Q.obj} {F : Format S I}
variable (g : S → Apt N)

theorem at_load_zero {z} (h : Ready good P Q f F z)
    (hP : P.Fitting p.toPrice good 0) (hQ : Q.Fitting p.toPrice good 0)
    (i : z.inp = 0) (o : z.out = 0) :
    Legal good (P.ports z.core.tin) (Q.ports z.core.tout)
      (z.core.format F g) z.core.score f ∧
    loaded P Q p f F g z =
      p.token (P.ports z.core.tin) (Q.ports z.core.tout) (z.core.format F g)
        z.core.score f := by
  have hf : Legal good (P.ports z.core.tin) (Q.ports z.core.tout)
      (z.core.format F g) z.core.score f :=
    { h with scores := h.scores.map _ }
  refine ⟨hf, ?_⟩
  rw [loaded, i, o]
  exact dictionary p (P.cipher P p.law hP hP _) (Q.cipher Q p.law hQ hQ _) hf

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Rail
