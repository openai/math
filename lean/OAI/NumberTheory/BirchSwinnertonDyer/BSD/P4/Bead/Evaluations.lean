module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PaneSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Psi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchDefs


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Log _root_.CategoryTheory CategoryTheory P3.Vol

/-- Family of real arrows with exponentially decaying matrices. -/
def EDecays {R : P2.Realization} {X Y : ℕ → Raw (End R.W.arch)} (f : ∀ j, X j ⟶ Y j) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    MWeight (fun j : ℕ => Bound.ell j) (fun j => -(δ * j)) (fun j => (f j).matrix)

variable {C : Context}

structure Evaluation (B : Bead C) (τ : ℕ) (h : ℝ) where
  E (j : ℕ) : (B.paneObj h j).real ⟶ (B.S τ).real

structure Evaluation.Good {B : Bead C} {τ : ℕ} {h : ℝ} (v : B.Evaluation τ h) : Prop where
  tame : MWeight (fun j : ℕ => Bound.ell j) (fun _ => 0) (fun j => (v.E j).matrix)
  diff : EDecays fun j => v.E (j+1) - (B.paneCrop h (j+1) j).real ≫ v.E j
  scalar (P : Width) (hp : B.roofS ≤ P) (he : P infinity = h) :
    EDecays fun j => (B.restrictS P τ).toReal - (B.expandS P h j).real ≫ v.E j
  primary (V : Primary) (i : V.obj.ι) (P : Width) (hp : B.roof V ≤ P) (he : P infinity = h) :
    EDecays fun j =>
      (B.restrict V P τ).toReal ≫ (B.asc V τ).real ≫ B.psi V i τ -
      (B.expand V i P h j).real ≫ v.E j
  sector (φ : LocallyConstant ArchSector ℤ) :
    EDecays fun j => (B.paneSector h j φ).real ≫ v.E j - v.E j ≫ B.scope φ τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
