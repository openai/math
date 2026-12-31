module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.United
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Twin

/-!
# Stock of marker models

A marker model in the stock comes with a model of the acted-on grid satisfying
all the swap tests with it.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join

open ArithmeticGeometry.Langlands

noncomputable section

open Twist TP.Script ArithmeticGeometry.Langlands.Script Function

variable {P α μ : Type} [DecidableEq α] [AddCommGroup P] [Lattice P]
  {C : Ac.{0}} [Abel C] {A : Anch}

omit [AddCommGroup P] in
theorem mono_update (p : α → P) (i : α) :
    Monotone (update p i) := by
  intro x y h j
  by_cases hj : j = i
  · simpa [hj]
  · simp [hj]

@[instance_reducible] def line (W : Grid C (α → P)) (p : α → P) (i : α) : Grid C P :=
  W.reindex _ (mono_update p i)

structure Store (R : LAND.Region) (b : Piers P) (k : Beacon P A)
    (Y : Grid C (α → P)) (D : StageCat) (B : Grid D.cat (Context A μ)) where
  region : R D.cat
  W : Grid D.cat (α → P)
  meet : W.Meet
  length (p) : len D.cat (W.obj p) = Yvol b p
  word : Y.Actor →+* W.Actor
  sends {a p q} : Grid.Actor.Sends a p q → (word a).Sends p q
  twin (p i I) : Twin b k (line W p i) (window B I)

def Stock (R : LAND.Region) (b : Piers P) (k : Beacon P A)
    (Y : Grid C (α → P)) (D : StageCat) (B : Grid D.cat (Context A μ)) :=
  Nonempty (Store R b k Y D B)

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
