module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.Plot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmoothTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti

/-!
# F-witness on diagrams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open BSD.Common BSD.Plate BSDSpec.RegImage.Space
open CategoryTheory Sing
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] (X : QP R) (D : Dia (QP R)) (r : R →+* ℂ)

/-- Every component of a smooth cubical cochain has the reader witness.
`v` makes the choice of extension from smooth cubes irrelevant. -/
def VertexF (p : ℤ) (c : SmRaw ((X.bc r).scene (.id ℂ)).toStage ℂ) : Prop :=
  ∀ n (v : (Box n → X.space.pt r) → ℂ),
    (∀ g (hg : (boxRoom n).Smooth ((X.bc r).scene (.id ℂ)) g), v (cut g) = c (sCube hg)) →
    (space X.space).FWitness r p v

abbrev diaStage := D.map (QP.toSceneBase r ⋙ SceneCat.forget)

/-- A Betti class has a witness at F^p:
a degree d cochain in smooth cubical cochains satisfying `VertexF`. -/
def HasWitness (p d : ℤ) (x : (D.pt r).B ℂ) : Prop :=
  let E := diaStage D r
  let M := E.eval (SmRawTh ℂ)
  ∃ (z : M) (h : M.Cycle z), M.Deg d z ∧
    (SS.quotient ℂ).ev E (M.cl z h) = (SS.restrict ℂ).ev E x ∧
    ∀ i, VertexF (D.X i) r p (E.get (SmRawTh ℂ) z i)

theorem vertexF_of_bc (p : ℤ) (c : SmRaw ((X.bc r).scene (.id ℂ)).toStage ℂ)
    (h : VertexF (X.bc r) (.id ℂ) p c) :
    VertexF X r p c :=
  fun n v hv => witness_of_bc X.space r p v (h n v hv)

theorem hasWitness_of_bc (p d : ℤ) (x : (D.pt r).B ℂ)
    (w : HasWitness (D.bc r) (.id ℂ) p d x) :
    HasWitness D r p d x := by
  obtain ⟨z,c,g,e,v⟩ := w
  exact ⟨z,c,g,e,fun i => vertexF_of_bc (D.X i) r p _ (v i)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
