module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.JointAPI.Joint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Ignition
import OAI.NumberTheory.Langlands.Ultraviolet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DendriteClosure

/-!
# Common issuer and joint solvency
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena

open Filter LatticeModifications Place Supply PIT Gyro Yard
open scoped Ac _root_.Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {m : Actual B p}
variable [QLinear B.N] {g : Foundry B S}

theorem jointAPI (x : Rise l y I) (t : Timbral m) (s : g.Shop) (U : UFrame I) :
    JointAPI x t s U := by
  let := dendrite
  refine ⟨hasCommonIssuer,?_,?_⟩
  · exact fun juicy mask good _ _ green => Date.permits mask good (juicy _ green).1
  intro f D ι D' ι' _ _ a β G P pale ab basic bank verified passage le
    sprinkles booster pollinates e station guard also
  have h : a.Prism β G P :=
    ⟨pale,ab,basic,bank,verified,passage,le,sprinkles,booster,pollinates⟩
  have extra : Crop.Palette a.hedge (a.rd.guard a.v G) P e.melon :=
    Crop.palette a.office.mask station guard also
  have c := h.cropper (Crop.Palette.and h.paint extra) (fun _ => And.left)
  exact ⟨_,fun peel => (c peel).strong,fun _ => And.right,Crop.eye _ _ _⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena
