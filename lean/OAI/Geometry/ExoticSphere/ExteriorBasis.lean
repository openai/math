import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import OAI.AlgebraicTopology.GroupoidVanKampen.StarCover
import OAI.Geometry.ExoticSphere.WesternGroupImage

/-!
Crossing the bars in order gives four words in the free group on four generators. Explicit inverse
words show that the meridians give another free basis.
-/

/-! ## Exterior computation -- open-cover theorem -/

namespace OAI.Geometry.ExoticSphere.ExteriorBasis

open Set
open OAI.AlgebraicTopology.GroupoidVanKampen
open scoped PathOrder
variable {W : Type*} [TopologicalSpace W]

/-- Exactly two joins of each bar to O. -/
abbrev Cover (W : Type*) [TopologicalSpace W] := StarCover W (Fin 4) (fun _ => Bool)

noncomputable section
variable (S : Cover W)

structure Step where
  bar : Fin 4
  positive : Bool

variable {S}

def symbol (s : Step) : FreeGroup (Fin 4) :=
  if s.positive then FreeGroup.of s.bar else (FreeGroup.of s.bar)⁻¹

/-- Conditions on the meridians before calculating their image in the free group. -/
def meridianCrossings : Fin 4 → List Step :=
  ![[⟨3, true⟩, ⟨0, true⟩], [⟨1, false⟩], [⟨3, false⟩], [⟨2, false⟩]]

def graphWord (i : Fin 4) : FreeGroup (Fin 4) := ((meridianCrossings i).map symbol).prod

private abbrev G := FreeGroup (Fin 4)

private def wordForward : G →* G := FreeGroup.lift graphWord

private def inverseWord : Fin 4 → G :=

  ![(FreeGroup.of 2) * FreeGroup.of 0, (FreeGroup.of 1)⁻¹, (FreeGroup.of 3)⁻¹, (FreeGroup.of 2)⁻¹]

private def wordBackward : G →* G := FreeGroup.lift inverseWord

private theorem forward_comp_backward : wordForward.comp wordBackward = MonoidHom.id G := by
  ext i; fin_cases i <;> simp [wordForward, wordBackward, inverseWord, graphWord, meridianCrossings, symbol]

private theorem backward_comp_forward : wordBackward.comp wordForward = MonoidHom.id G := by
  ext i; fin_cases i <;> simp [wordForward, wordBackward, inverseWord, graphWord, meridianCrossings, symbol]

def changeBasis : FreeGroup (Fin 4) ≃* FreeGroup (Fin 4) where
  toFun := wordForward
  invFun := wordBackward
  left_inv x := DFunLike.congr_fun backward_comp_forward x
  right_inv x := DFunLike.congr_fun forward_comp_backward x
  map_mul' := map_mul _

@[simp] theorem changeBasis_apply (i : Fin 4) : changeBasis (FreeGroup.of i) = graphWord i :=
  FreeGroup.lift_apply_of ..

end

end OAI.Geometry.ExoticSphere.ExteriorBasis
