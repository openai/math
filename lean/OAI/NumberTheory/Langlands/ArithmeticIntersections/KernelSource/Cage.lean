module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor
import OAI.NumberTheory.Langlands.Sb.BoxPlusPull
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Slot evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith
open scoped Ac

variable {R : Arith} {G : Type} [TopologicalSpace G] [MeasurableSpace G]
  (k : KernelSource R G) (w : ℝ) (f : Profile G) {X Y : R.C}

/-- Similar to `residue`, but definitionally the quotient by saturation
and using the canonical generic frame. -/
abbrev slot : R.Bundle := (k.T w).drop (k.ker w f)

abbrev slotProj : Mor (k.T w).obj (k.slot w f).obj := (k.T w).dropProj (k.ker w f)

theorem slotProj_epic : (k.slotProj w f).Epic := Sb.proj_epic _

theorem cage_slotProj (S : Sb X) :
    k.cage w f S =
      (k.slotProj w f ▷ₐ X).pull ((tLeft (k.slot w f).obj).sub S) :=
  Sb.boxPlus_eq_pull _ _

theorem cage_mono {S S' : Sb X} (h : S ≤ S') : k.cage w f S ≤ k.cage w f S' :=
  sup_le_sup le_rfl ((tLeft _).sub_mono h)

theorem cage_inf (S S' : Sb X) :
    k.cage w f (S ⊓ S') = k.cage w f S ⊓ k.cage w f S' :=
  Sb.boxPlus_inf_right _ (R.exact_left (k.slot w f).obj).leftExact _ _

theorem cage_pull (g : Mor Y X) (S : Sb X) :
    k.cage w f (g.pull S) = ((k.T w).obj ◁ₐ g).pull (k.cage w f S) :=
  Sb.boxPlus_pull_right _ (R.exact_left (k.slot w f).obj).leftExact _ _

theorem push_cage_le (g : Mor X Y) (S : Sb X) :
    ((k.T w).obj ◁ₐ g).push (k.cage w f S) ≤ k.cage w f (g.push S) :=
  Sb.push_boxPlus_right_le _ _ _

theorem cage_tRight (S : Sb X) (Y : R.C) :
    k.cage w f ((tRight Y).sub S) =
      (tAssoc _ _ _).hom.push ((tRight Y).sub (k.cage w f S)) :=
  Sb.boxPlus_tRight ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
