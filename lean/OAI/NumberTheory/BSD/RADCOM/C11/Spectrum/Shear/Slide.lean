module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Pure
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Bundle

/-!
# Shear expansion of vector bundles

In coordinates `y = z x₀ + w x₁`, slide `z` by `n D w`.
Suppose the bundle then differs by a line with a quadratic
expansion: `n F + n² θ`, where `θ` uses only `x₀`.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open CategoryTheory AG C11EC

variable {I : Type}

def BiDir.subst (B : BiDir) : mp (I × Fin 2) ⟶ mp (I × Fin 2) :=
  axes fun ij => B.z ij.2 • axis (ij.1, 0) + B.w ij.2 • axis (ij.1, 1)

theorem BiDir.subst_axis (B : BiDir) (i : I) (j) :
    B.subst ≫ axis (i,j) = B.z j • axis (i, 0) + B.w j • axis (i, 1) := rfl

lemma bundle_pull_comp {X Y Z : Space KB} {I : Type} [Fintype I] [DecidableEq I]
    (U : Bundle X I) (u : Z ⟶ Y) (v : Y ⟶ X) :
    U.pull (u ≫ v) = (U.pull v).pull u := rfl

variable [Fintype I]

def axisLine : MonoWord I →+ Line (mp (I × Fin 2)) :=
  (Line.pullAdd (rename (fun i => (i,0)))).comp monoLine

lemma axisLine_of (a : Channel I) :
    axisLine (FreeAbelianGroup.of a) = theta.pull (markG a (fun i => axis (i,0))) := by
  change (monoLine (FreeAbelianGroup.of a)).pull _ = _
  rw [monoLine_of, ← Line.pull_comp, comp_markG]
  rfl

def Slides {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : Bundle (mp (I × Fin 2)) κ)
    (B : BiDir) (D : ℤ) (T : MonoWord I) : Prop :=
  ∃ F, ∀ n : ℤ, ∃ g ∈
    (U.pull (B.slide (n * D)).subst).hom
      ((U.pull B.subst).twist (n • F + n^2 • axisLine T)),
    IsUnit g

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
