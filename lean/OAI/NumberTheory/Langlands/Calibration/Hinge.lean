module

public import OAI.NumberTheory.Langlands.Probe.Forecast
public import OAI.NumberTheory.Langlands.Probe.Shape

/-!
# Hinge at the gap between −1 and 0

A hinge takes upper bounds from a rightward box, lower bounds
from a leftward box, with the staggered tolls of Forecast.
Uniform mass control is convenient.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration

open DG Probe

variable {D : DGCat.{0}} [Stable D] {ι : Type} [Fintype ι]

def Cheap (P : Price D.triCat) {I : Type} (w : I → ℝ) (x : I → D.Obj) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i, P.mass (x i) ≤ K * w i

structure Hinge (P : Price D.triCat) (d : ι → ℕ) (v : (shape ℤ d).Obj) : Prop where
  ge (X : Diag (shape ℤ d) D) (p) :
    (∀ j ∈ box d 0, P.Ge (p - toll j) (X.ob (corner d (-1-j)))) →
    P.Ge p (X.ob v)
  low (X : Diag (shape ℤ d) D) (p) :
    (∀ j ∈ box d 0, P.Low (p + toll j) (X.ob (corner d j))) →
    P.Low p (X.ob v)
  cheap {I : Type} (X : I → Diag (shape ℤ d) D) (w : I → ℝ) :
    (∀ j, Cheap P w (fun i => (X i).ob (corner d j))) →
    Cheap P w (fun i => (X i).ob v)

def Hinged (P : Price D.triCat) (d : ι → ℕ) : Prop :=
  ∀ {I : Type} (X : I → Diag (shape ℤ d) D) (S : Submodule ℂ (I → ℂ)),
    (∀ v, Hinge P d v → (fun i => P.Z ((X i).ob v)) ∈ S) →
    ∀ j ∈ box d 0, (fun i => P.Z ((X i).ob (corner d j))) ∈ S

class HingeAPI : Prop where
  hinged {D : DGCat.{0}} [Stable D] (P : Price D.triCat)
    {ι : Type} [Fintype ι] (d : ι → ℕ) : Hinged P d

end OAI.NumberTheory.Langlands.Calibration
